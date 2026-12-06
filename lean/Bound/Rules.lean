import Bound.Moves
/-!
# Every rule in the certificate holds for real positions
-/
namespace Bound
open Chess

/-- Side conditions that make a rule meaningful (all certificate rules pass). -/
def Rule.wf : Rule → Bool
  | .needPiece s t => s < 64 && t < 64 && !(kindsFor s t).isEmpty
  | .needPawn s j => s < 64 && j < 4
  | .prefix s t => s < 64 && t < 64 && decide (2 ≤ dist s t) && (kindsFor s t).contains 1 &&
                   !(kindsFor s t).contains 4
  | .dirW t d => t < 64 && d < 8
  | .upper v => v < numVars
  | .nonneg v => v < numVars
  | _ => true

theorem kindsFor_lt {s t k : Nat} (h : k ∈ kindsFor s t) : k < 5 := by
  by_cases hst : s = t
  · subst hst; simp [kindsFor] at h
  · rw [kindsFor_ne hst] at h
    simp only [List.mem_append] at h
    rcases h with (h | h) | h
    all_goals (repeat' split at h)
    all_goals (simp at h; try omega)

theorem lsum_neg (L : List Nat) (g : Nat → Int) : lsum L (fun a => -1 * g a) = - lsum L g := by
  induction L with
  | nil => simp [lsum]
  | cons a L ih => simp only [lsum_cons, ih]; omega

theorem lsum_one_mul (L : List Nat) (g : Nat → Int) : lsum L (fun a => 1 * g a) = lsum L g := by
  apply lsum_congr; intro a _; simp

theorem pcVal_self {p : Position} {s : Nat} {pc : Piece} (h : p.at s = some pc) (hw : pc.color = .white) :
    pcVal p s (kidx pc.kind) = 1 := by
  simp [pcVal, h, hw]

theorem valid_oneKing (p : Position) (hA : Admissible p) :
    eval (xv p) Rule.oneKing.terms ≤ Rule.oneKing.rhs := by
  simp only [Rule.terms, Rule.rhs]
  rw [eval_map, lsum_one_mul]
  have : lsum squares (fun s => xv p (vPc s 0)) = nK p 0 :=
    lsum_congr fun s hs => xv_pc p (mem_squares.1 hs) (by omega)
  rw [this]; exact hA.oneKing

theorem eval_single (x : Nat → Int) (i : Nat) (a : Int) : eval x [(i, a)] = a * x i := by
  simp [eval]

theorem valid_mat (p : Position) :
    eval (xv p) Rule.matQ.terms ≤ Rule.matQ.rhs ∧ eval (xv p) Rule.matN.terms ≤ Rule.matN.rhs ∧
    eval (xv p) Rule.matBl.terms ≤ Rule.matBl.rhs ∧ eval (xv p) Rule.matBd.terms ≤ Rule.matBd.rhs := by
  simp only [Rule.terms, Rule.rhs]
  simp only [eval_append, eval_map, lsum_one_mul, eval_single]
  have hQ : lsum squares (fun s => xv p (vPc s 1)) = nK p 1 :=
    lsum_congr fun s hs => xv_pc p (mem_squares.1 hs) (by omega)
  have hN : lsum squares (fun s => xv p (vPc s 4)) = nK p 4 :=
    lsum_congr fun s hs => xv_pc p (mem_squares.1 hs) (by omega)
  have hL : lsum (squares.filter isLight) (fun s => xv p (vPc s 3)) = nBl p :=
    lsum_congr fun s hs => xv_pc p (mem_squares.1 (List.mem_filter.1 hs).1) (by omega)
  have hD : lsum (squares.filter (!isLight ·)) (fun s => xv p (vPc s 3)) = nBd p :=
    lsum_congr fun s hs => xv_pc p (mem_squares.1 (List.mem_filter.1 hs).1) (by omega)
  rw [hQ, hN, hL, hD, xv_promo p (by omega), xv_promo p (by omega), xv_promo p (by omega),
    xv_promo p (by omega)]
  simp only [promoVal]
  have := Int.le_max_left (nK p 1 - 1) 0
  have := Int.le_max_left (nK p 4 - 2) 0
  have := Int.le_max_left (nBl p - 1) 0
  have := Int.le_max_left (nBd p - 1) 0
  omega

theorem lsum_range5 (g : Nat → Int) : lsum (List.range 5) g = g 0 + (g 1 + (g 2 + (g 3 + (g 4 + 0)))) := rfl

theorem valid_matSum (p : Position) (hA : Admissible p) :
    eval (xv p) Rule.matSum.terms ≤ Rule.matSum.rhs := by
  simp only [Rule.terms, Rule.rhs]
  rw [eval_append, eval_map, eval_map, lsum_one_mul, lsum_one_mul]
  have h5 : lsum squares (fun s => xv p (vPc s 5)) = nK p 5 :=
    lsum_congr fun s hs => xv_pc p (mem_squares.1 hs) (by omega)
  rw [h5, lsum_range5, xv_promo p (by omega), xv_promo p (by omega), xv_promo p (by omega),
    xv_promo p (by omega), xv_promo p (by omega)]
  have := hA.material; omega

theorem valid_units (p : Position) (hA : Admissible p) :
    eval (xv p) Rule.units.terms ≤ Rule.units.rhs := by
  simp only [Rule.terms, Rule.rhs]
  rw [eval_flatMap]
  have : lsum squares (fun s => eval (xv p) ((List.range 6).map fun k => (vPc s k, 1))) =
      lsum squares (fun s => lsum (List.range 6) (pcVal p s)) := by
    apply lsum_congr; intro s hs
    rw [eval_map, lsum_one_mul]
    exact lsum_congr fun k hk => xv_pc p (mem_squares.1 hs) (List.mem_range.1 hk)
  rw [this]; exact hA.units

theorem valid_needPiece (p : Position) {s t : Nat} (hs : s < 64) (ht : t < 64) :
    eval (xv p) (Rule.needPiece s t).terms ≤ (Rule.needPiece s t).rhs := by
  simp only [Rule.terms, Rule.rhs, eval, eval_map, lsum_neg]
  rw [xv_mv p hs ht]
  have e : lsum (kindsFor s t) (fun k => xv p (vPc s k)) = lsum (kindsFor s t) (pcVal p s) :=
    lsum_congr fun k hk => xv_pc p hs (by have := kindsFor_lt hk; omega)
  rw [e]
  unfold mvVal
  split
  · rename_i h
    obtain ⟨pc, hpc, hw, -, htg, -⟩ := mvOk_spec h
    have hk := (tgts_kind p s pc t htg).1
    have := lsum_ge_mem hk (fun b _ => pcVal_nonneg p s b)
    rw [pcVal_self hpc hw] at this
    omega
  · have := lsum_nonneg (L := kindsFor s t) (g := pcVal p s) (fun b _ => pcVal_nonneg p s b)
    omega

theorem valid_needPawn (p : Position) {s j : Nat} (hs : s < 64) (hj : j < 4) :
    eval (xv p) (Rule.needPawn s j).terms ≤ (Rule.needPawn s j).rhs := by
  simp only [Rule.terms, Rule.rhs, eval]
  rw [xv_pm p hs hj, xv_pc p hs (by omega)]
  omega

theorem valid_upper (p : Position) (hA : Admissible p) {v : Nat} (hv : v < numVars) :
    eval (xv p) (Rule.upper v).terms ≤ (Rule.upper v).rhs := by
  simp only [Rule.terms, Rule.rhs, eval]
  unfold numVars at hv
  by_cases h : v ≥ 4736
  · simp only [h, if_true]
    have hm := hA.material
    have h0 := promoVal_nonneg p 0; have h1 := promoVal_nonneg p 1; have h2 := promoVal_nonneg p 2
    have h3 := promoVal_nonneg p 3; have h4 := promoVal_nonneg p 4
    have h5 : 0 ≤ nK p 5 := lsum_nonneg fun s _ => pcVal_nonneg p s 5
    have e : v = vPromo (v - 4736) := by unfold vPromo; omega
    rw [e, xv_promo p (by omega)]
    have : v - 4736 = 0 ∨ v - 4736 = 1 ∨ v - 4736 = 2 ∨ v - 4736 = 3 ∨ v - 4736 = 4 := by omega
    rcases this with h' | h' | h' | h' | h' <;> rw [h'] <;> omega
  · simp only [h, if_false]
    unfold xv
    have h1 : ¬ (v ≥ 4736) := h
    split
    · have := pcVal_le_one p (v / 6) (v % 6); omega
    split
    · have := mvVal_le_one p ((v - 384) / 64) ((v - 384) % 64); omega
    split
    · have := pcVal_le_one p ((v - 4480) / 4) 5; omega
    · omega

theorem valid_nonneg (p : Position) (v : Nat) :
    eval (xv p) (Rule.nonneg v).terms ≤ (Rule.nonneg v).rhs := by
  simp only [Rule.terms, Rule.rhs, eval]
  have := xv_nonneg p v; omega

end Bound
