import Bound.KingSafe
/-!
# Every rule of the 240 model holds for real positions

For a position `p` with the Black king on `K`, not attacked by White, the values
`xv2 p K` (the 250 model's values, plus "Black piece other than the king on `s`")
satisfy every rule in `rulesL K`.
-/
namespace Bound
open Chess

def bVal (p : Position) (K s : Nat) : Int :=
  match p.at s with
  | some pc => if pc.color = .black ∧ s ≠ K then 1 else 0
  | none => 0

def c1Val (p : Position) : Int :=
  if p.at 4 = some ⟨.white, .king⟩ ∧ p.at 7 = some ⟨.white, .rook⟩ then 1 else 0
def c2Val (p : Position) : Int :=
  if p.at 4 = some ⟨.white, .king⟩ ∧ p.at 0 = some ⟨.white, .rook⟩ then 1 else 0

def xv2 (p : Position) (K : Nat) (i : Nat) : Int :=
  if 4741 ≤ i ∧ i < 4805 then bVal p K (i - 4741)
  else if i = 4805 then c1Val p else if i = 4806 then c2Val p else xv p i

/-- The assumptions for the case "Black king on `K`". -/
structure CaseK (p : Position) (K : Nat) : Prop where
  adm : Admissible p
  lt : K < 64
  king : p.at K = some ⟨.black, .king⟩
  safe : attacked p K .white = false

def Rule2.wf2 (K : Nat) : Rule2 → Bool
  | .base r => r.wf && r.terms.all (fun q => decide (q.1 < 4741))
  | .onePerSq s => decide (s < 64)
  | .kingSafe s k => decide (s < 64) && decide (s ≠ K) && (kindsFor s K).contains k
  | .kingSafeP s => decide (s < 64) && pawnAtt s K
  | .pathClear s t z => decide (s < 64) && decide (t < 64) && (betw s t).contains z
  | .castle i => decide (i < 4)
  | .matR => true
  | .ownT s t => decide (s < 64) && decide (t < 64)
  | .triv => true

theorem xv2_low (p : Position) (K : Nat) {i : Nat} (h : i < 4741) : xv2 p K i = xv p i := by
  unfold xv2; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem xv2_b (p : Position) (K : Nat) {s : Nat} (h : s < 64) : xv2 p K (vB s) = bVal p K s := by
  unfold xv2 vB; rw [if_pos (by omega)]; have e : 4741 + s - 4741 = s := by omega
  rw [e]

theorem bVal_nonneg (p : Position) (K s : Nat) : 0 ≤ bVal p K s := by
  unfold bVal; split
  · split <;> omega
  · omega

theorem bVal_le_one (p : Position) (K s : Nat) : bVal p K s ≤ 1 := by
  unfold bVal; split
  · split <;> omega
  · omega

theorem eval_congr_low (p : Position) (K : Nat) : ∀ (F : List (Nat × Int)), (∀ q ∈ F, q.1 < 4741) →
    eval (xv2 p K) F = eval (xv p) F
  | [], _ => rfl
  | (i, a) :: F, h => by
    simp only [eval]
    rw [xv2_low p K (h (i, a) (by simp)), eval_congr_low p K F (fun q hq => h q (by simp [hq]))]

/-- Occupancy value of a square in the 240 model. -/
theorem eval_occ (p : Position) (K : Nat) {z : Nat} (hz : z < 64) :
    eval (xv2 p K) (occT z) = (if isWhite p z then 1 else 0) + bVal p K z := by
  unfold occT
  rw [eval_append, eval_map]
  have e : lsum (List.range 6) (fun k => 1 * xv2 p K (vPc z k)) = lsum (List.range 6) (pcVal p z) := by
    apply lsum_congr; intro k hk
    have hk6 := List.mem_range.1 hk
    rw [xv2_low p K (by unfold vPc; omega), xv_pc p hz hk6]; omega
  rw [e, pc_sum]
  simp only [eval, xv2_b p K hz]; omega

theorem occ_nonneg (p : Position) (K : Nat) {z : Nat} (hz : z < 64) : 0 ≤ eval (xv2 p K) (occT z) := by
  rw [eval_occ p K hz]; have := bVal_nonneg p K z; split <;> omega

theorem occ_pos (p : Position) (K : Nat) {z : Nat} (hz : z < 64) (hzK : z ≠ K) (h : p.at z ≠ none) :
    1 ≤ eval (xv2 p K) (occT z) := by
  rw [eval_occ p K hz]
  unfold isWhite bVal
  rcases hq : p.at z with _ | ⟨c, k⟩
  · exact absurd hq h
  · cases c <;> simp [hzK]

theorem eval_neg (x : Nat → Int) : ∀ (F : List (Nat × Int)), eval x (F.map fun q => (q.1, -q.2)) = - eval x F
  | [] => by simp [eval]
  | (i, a) :: F => by simp only [List.map_cons, eval, eval_neg x F, Int.neg_mul]; omega

set_option maxRecDepth 100000 in
theorem betw_facts : ∀ K < 64, ∀ s < 64, ∀ z ∈ betw K s, z < 64 ∧ z ≠ K := by decide +kernel

theorem pcVal_one {p : Position} {s k : Nat} (h : pcVal p s k ≠ 0) :
    ∃ pc, p.at s = some pc ∧ pc.color = .white ∧ kidx pc.kind = k := by
  unfold pcVal at h
  split at h
  · rename_i pc hpc
    split at h
    · rename_i hc; exact ⟨pc, hpc, hc.1, hc.2⟩
    · exact absurd rfl h
  · exact absurd rfl h

theorem valid_onePerSq (p : Position) (K : Nat) (hc : CaseK p K) {s : Nat} (hs : s < 64) :
    eval (xv2 p K) ((Rule2.onePerSq s).terms K) ≤ (Rule2.onePerSq s).rhs K := by
  simp only [Rule2.terms, Rule2.rhs]
  rw [eval_occ p K hs]
  unfold isWhite bVal
  by_cases hsK : s = K
  · subst hsK; simp [hc.king]
  · rw [if_neg hsK]
    rcases p.at s with _ | ⟨c, k⟩
    · simp
    · cases c <;> simp [hsK]

theorem valid_kingSafe (p : Position) (K : Nat) (hc : CaseK p K) {s k : Nat} (hs : s < 64) (hsK : s ≠ K)
    (hk : k ∈ kindsFor s K) :
    eval (xv2 p K) ((Rule2.kingSafe s k).terms K) ≤ (Rule2.kingSafe s k).rhs K := by
  simp only [Rule2.terms, Rule2.rhs, eval]
  rw [eval_flatMap]
  have hz := betw_facts K hc.lt s hs
  have e : lsum (betw K s) (fun z => eval (xv2 p K) ((occT z).map fun q => (q.1, -q.2))) =
      - lsum (betw K s) (fun z => eval (xv2 p K) (occT z)) := by
    rw [← lsum_neg]; apply lsum_congr; intro z _; rw [eval_neg]; omega
  rw [e]
  have hk5 : k < 6 := by have := kindsFor_lt hk; omega
  rw [xv2_low p K (by unfold vPc; omega), xv_pc p hs hk5]
  have hnn : 0 ≤ lsum (betw K s) (fun z => eval (xv2 p K) (occT z)) :=
    lsum_nonneg (fun z hzm => occ_nonneg p K (hz z hzm).1)
  by_cases h0 : pcVal p s k = 0
  · omega
  · have h1 := pcVal_le_one p s k
    by_cases hex : ∃ z ∈ betw K s, p.at z ≠ none
    · obtain ⟨z, hzm, hzo⟩ := hex
      have := lsum_ge_mem hzm (fun z' hz' => occ_nonneg p K (hz z' hz').1)
      have := occ_pos p K (hz z hzm).1 (hz z hzm).2 hzo
      omega
    · exfalso
      obtain ⟨pc, hpc, hw, hkk⟩ := pcVal_one h0
      have hcl : ∀ z ∈ betw K s, p.at z = none := fun z hzm =>
        Classical.byContradiction fun hne => hex ⟨z, hzm, hne⟩
      have := att_of_clear hc.lt hs hsK hk hpc hw hkk hcl
      rw [hc.safe] at this; exact Bool.noConfusion this

theorem valid_kingSafeP (p : Position) (K : Nat) (hc : CaseK p K) {s : Nat} (hs : s < 64)
    (hpa : pawnAtt s K = true) :
    eval (xv2 p K) ((Rule2.kingSafeP s).terms K) ≤ (Rule2.kingSafeP s).rhs K := by
  simp only [Rule2.terms, Rule2.rhs, eval]
  rw [xv2_low p K (by unfold vPc; omega), xv_pc p hs (by omega)]
  by_cases h0 : pcVal p s 5 = 0
  · omega
  · exfalso
    obtain ⟨⟨c, kd⟩, hpc, hw, hkk⟩ := pcVal_one h0
    simp only at hw hkk; subst hw
    cases kd <;> simp [kidx] at hkk
    have hK := hc.lt
    unfold pawnAtt at hpa
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hpa
    have key : ∃ df : Int, (df = -1 ∨ df = 1) ∧
        sqAt (Chess.fileOf K + df) (Chess.rankOf K - 1) = some s := by
      rcases hpa with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨1, Or.inr rfl, ?_⟩
        rw [sqAt_of (by unfold Chess.fileOf; omega) (by unfold Chess.fileOf; omega)
          (by unfold Chess.rankOf; omega) (by unfold Chess.rankOf; omega)]
        congr 1; unfold Chess.fileOf Chess.rankOf; omega
      · refine ⟨-1, Or.inl rfl, ?_⟩
        rw [sqAt_of (by unfold Chess.fileOf; omega) (by unfold Chess.fileOf; omega)
          (by unfold Chess.rankOf; omega) (by unfold Chess.rankOf; omega)]
        congr 1; unfold Chess.fileOf Chess.rankOf; omega
    obtain ⟨df, hdf, hq⟩ := key
    have := attacked_of_pawn hdf hq hpc
    rw [hc.safe] at this; exact Bool.noConfusion this


theorem mem_betw {s t z : Nat} (h : z ∈ betw s t) :
    ∃ i : Nat, i + 1 < max (Bound.fileOf t - Bound.fileOf s).natAbs (Bound.rankOf t - Bound.rankOf s).natAbs ∧
      z = ((Bound.rankOf s + (Bound.rankOf t - Bound.rankOf s).sign * ((i : Int) + 1)) * 8 +
        (Bound.fileOf s + (Bound.fileOf t - Bound.fileOf s).sign * ((i : Int) + 1))).toNat := by
  unfold betw at h
  dsimp only at h
  split at h
  · simp at h
  · simp only [List.mem_map, List.mem_range] at h
    obtain ⟨i, hi, rfl⟩ := h
    exact ⟨i, by omega, rfl⟩

/-- The squares between a generated move's start and end are empty. -/
theorem path_empty {p : Position} {s t : Nat} (hs : s < 64) (h : mvOk p s t = true) :
    ∀ z ∈ betw s t, p.at z = none := by
  obtain ⟨⟨c, kd⟩, hpc, hw, hkp, htg, -⟩ := mvOk_spec h
  intro z hz
  have ht64 : t < 64 := (tgts_kind p s _ t htg).2
  have hz64 := (betw_facts s hs t ht64 z hz).1
  obtain ⟨i, hi, hzeq⟩ := mem_betw hz
  have hdx : Bound.fileOf t - Bound.fileOf s = Chess.fileOf t - Chess.fileOf s := rfl
  have hdy : Bound.rankOf t - Bound.rankOf s = Chess.rankOf t - Chess.rankOf s := rfl
  have hfs : Bound.fileOf s = Chess.fileOf s := rfl
  have hrs : Bound.rankOf s = Chess.rankOf s := rfl
  rw [hdx, hdy] at hi hzeq
  rw [hfs, hrs] at hzeq
  simp only [tgts] at htg
  cases kd with
  | pawn => exact absurd rfl hkp
  | king =>
    obtain ⟨o, ho, hsq⟩ := (mem_jumps _ _ _).1 htg
    obtain ⟨hx, hy, -⟩ := jump_geo hsq
    rw [hx, hy] at hi
    simp only [kingOffs, List.mem_cons, List.mem_nil_iff, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hi <;> omega
  | knight =>
    exfalso
    obtain ⟨o, ho, hsq⟩ := (mem_jumps _ _ _).1 htg
    obtain ⟨hx, hy, -⟩ := jump_geo hsq
    have hl := (betw_facts s hs t ht64 z hz)
    unfold betw at hz
    dsimp only at hz
    rw [hdx, hdy, hx, hy] at hz
    simp only [knightOffs, List.mem_cons, List.mem_nil_iff, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hz
  | rook | bishop | queen =>
    obtain ⟨d, hd, hsl⟩ := (mem_slides _ _ _ _).1 htg
    obtain ⟨j, hj1, hj7, ht, hf, hr, hb⟩ := slide_step hsl
    have hdirs : d ∈ rookDirs ++ bishopDirs := by
      simp only [List.mem_append] at hd ⊢
      first | exact Or.inl hd | exact Or.inr hd | exact hd
    have hA : Chess.fileOf t - Chess.fileOf s = (j : Int) * d.1 := by omega
    have hB : Chess.rankOf t - Chess.rankOf s = (j : Int) * d.2 := by omega
    rw [hA, hB] at hi hzeq
    have hj : (0 : Int) < j := by omega
    simp only [rookDirs, bishopDirs, List.cons_append, List.nil_append, List.mem_cons,
      List.mem_nil_iff, or_false] at hdirs
    rcases hdirs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (obtain ⟨u, hu, he⟩ := hb (i + 1) (by omega) (by simp at hi; omega)
     obtain ⟨b1, b2, b3, b4, hfu, hru, hu64⟩ := sqAt_some hu
     simp only [Int.mul_one, Int.mul_zero, Int.mul_neg, Int.sign_neg, Int.sign_zero,
       Int.sign_eq_one_of_pos hj] at hzeq hi
     have : z = u := by
       rw [hzeq]
       unfold Chess.fileOf Chess.rankOf at *
       omega
     rw [this]; exact he)

theorem occ_le_one (p : Position) (K : Nat) {z : Nat} (hz : z < 64) : eval (xv2 p K) (occT z) ≤ 1 := by
  rw [eval_occ p K hz]
  unfold isWhite bVal
  rcases p.at z with _ | ⟨c, k⟩
  · simp
  · cases c <;> simp <;> split <;> omega

theorem valid_pathClear (p : Position) (K : Nat) (hc : CaseK p K) {s t z : Nat} (hs : s < 64) (ht : t < 64)
    (hz : z ∈ betw s t) :
    eval (xv2 p K) ((Rule2.pathClear s t z).terms K) ≤ (Rule2.pathClear s t z).rhs K := by
  simp only [Rule2.terms, Rule2.rhs, eval]
  rw [xv2_low p K (by unfold vMv; omega), xv_mv p hs ht]
  have hz64 := (betw_facts s hs t ht z hz).1
  unfold mvVal
  by_cases hm : mvOk p s t = true
  · have he := path_empty hs hm z hz
    by_cases hzK : z = K
    · subst hzK; rw [hc.king] at he; cases he
    · simp only [hm, if_true, if_neg hzK]
      rw [eval_occ p K hz64]; unfold isWhite bVal; rw [he]; simp
  · simp only [hm, if_false, Bool.false_eq_true]
    split
    · simp [eval]
    · have := occ_le_one p K hz64; omega

theorem c1_le4 (p : Position) : c1Val p ≤ pcVal p 4 0 := by
  unfold c1Val; split
  · rename_i h; unfold pcVal; rw [h.1]; simp [kidx]
  · exact pcVal_nonneg p 4 0
theorem c1_le7 (p : Position) : c1Val p ≤ pcVal p 7 2 := by
  unfold c1Val; split
  · rename_i h; unfold pcVal; rw [h.2]; simp [kidx]
  · exact pcVal_nonneg p 7 2
theorem c2_le4 (p : Position) : c2Val p ≤ pcVal p 4 0 := by
  unfold c2Val; split
  · rename_i h; unfold pcVal; rw [h.1]; simp [kidx]
  · exact pcVal_nonneg p 4 0
theorem c2_le0 (p : Position) : c2Val p ≤ pcVal p 0 2 := by
  unfold c2Val; split
  · rename_i h; unfold pcVal; rw [h.2]; simp [kidx]
  · exact pcVal_nonneg p 0 2

theorem valid_castle (p : Position) (K : Nat) (i : Nat) :
    eval (xv2 p K) ((Rule2.castle i).terms K) ≤ (Rule2.castle i).rhs K := by
  have h4 : xv2 p K (vPc 4 0) = pcVal p 4 0 := by rw [xv2_low p K (by decide), xv_pc p (by omega) (by omega)]
  have h7 : xv2 p K (vPc 7 2) = pcVal p 7 2 := by rw [xv2_low p K (by decide), xv_pc p (by omega) (by omega)]
  have h0 : xv2 p K (vPc 0 2) = pcVal p 0 2 := by rw [xv2_low p K (by decide), xv_pc p (by omega) (by omega)]
  have e1 : xv2 p K vC1 = c1Val p := by unfold xv2 vC1; simp
  have e2 : xv2 p K vC2 = c2Val p := by unfold xv2 vC2; simp
  have := c1_le4 p; have := c1_le7 p; have := c2_le4 p; have := c2_le0 p
  match i with
  | 0 => simp only [Rule2.terms, Rule2.rhs, eval, h4, e1]; omega
  | 1 => simp only [Rule2.terms, Rule2.rhs, eval, h7, e1]; omega
  | 2 => simp only [Rule2.terms, Rule2.rhs, eval, h4, e2]; omega
  | n + 3 => simp only [Rule2.terms, Rule2.rhs, eval, h0, e2]; omega

/-- At most 2 rooks plus rook promotions. -/
theorem valid_matR (p : Position) (K : Nat) :
    eval (xv2 p K) (Rule2.matR.terms K) ≤ Rule2.matR.rhs K := by
  simp only [Rule2.terms, Rule2.rhs]
  rw [eval_congr_low p K _ (by
    intro q hq
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at hq
    rcases hq with ⟨s, hs, rfl⟩ | rfl
    · have := mem_squares.1 hs; unfold vPc; omega
    · unfold vPromo; omega)]
  simp only [eval_append, eval_map, lsum_one_mul, eval_single]
  have hR : lsum squares (fun s => xv p (vPc s 2)) = nK p 2 :=
    lsum_congr fun s hs => xv_pc p (mem_squares.1 hs) (by omega)
  rw [hR, xv_promo p (by omega)]
  simp only [promoVal]
  have := Int.le_max_left (nK p 2 - 2) 0
  omega

/-- A piece never moves onto a square holding a White piece. -/
theorem valid_ownT (p : Position) (K : Nat) {s t : Nat} (hs : s < 64) (ht : t < 64) :
    eval (xv2 p K) ((Rule2.ownT s t).terms K) ≤ (Rule2.ownT s t).rhs K := by
  simp only [Rule2.terms, Rule2.rhs]
  rw [eval_congr_low p K _ (by
    intro q hq
    simp only [List.mem_cons, List.mem_map, List.mem_range] at hq
    rcases hq with rfl | ⟨k, hk, rfl⟩
    · unfold vMv; omega
    · unfold vPc; omega)]
  simp only [eval]
  rw [eval_map, lsum_one_mul, xv_mv p hs ht]
  have e : lsum (List.range 6) (fun k => xv p (vPc t k)) = lsum (List.range 6) (pcVal p t) :=
    lsum_congr fun k hk => xv_pc p ht (List.mem_range.1 hk)
  rw [e, pc_sum]
  unfold mvVal
  by_cases hm : mvOk p s t = true
  · obtain ⟨-, -, -, -, -, hw⟩ := mvOk_spec hm
    simp [hm, hw]
  · simp only [hm, Bool.false_eq_true, if_false]
    split <;> omega

theorem valid2 (p : Position) (K : Nat) (hc : CaseK p K) (R : Rule2) (hw : R.wf2 K = true) :
    eval (xv2 p K) (R.terms K) ≤ R.rhs K := by
  cases R with
  | base r =>
    simp only [Rule2.wf2, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hw
    simp only [Rule2.terms, Rule2.rhs]
    rw [eval_congr_low p K _ hw.2]
    exact valid_rule p hc.adm r hw.1
  | onePerSq s =>
    simp only [Rule2.wf2, decide_eq_true_eq] at hw
    exact valid_onePerSq p K hc hw
  | kingSafe s k =>
    simp only [Rule2.wf2, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hw
    exact valid_kingSafe p K hc hw.1.1 hw.1.2 hw.2
  | kingSafeP s =>
    simp only [Rule2.wf2, Bool.and_eq_true, decide_eq_true_eq] at hw
    exact valid_kingSafeP p K hc hw.1 hw.2
  | pathClear s t z =>
    simp only [Rule2.wf2, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hw
    exact valid_pathClear p K hc hw.1.1 hw.1.2 hw.2
  | castle i => exact valid_castle p K i
  | matR => exact valid_matR p K
  | ownT s t =>
    simp only [Rule2.wf2, Bool.and_eq_true, decide_eq_true_eq] at hw
    exact valid_ownT p K hw.1 hw.2
  | triv => simp [Rule2.terms, Rule2.rhs, eval]

end Bound
