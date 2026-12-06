import Bound.Nodup
/-!
# Counting White's legal moves against the model
-/
namespace Bound
open Chess

theorem promo_len (s t : Nat) :
    ((if (Chess.rankOf t == 7) = true then
        List.map (fun k => ({ src := s, dst := t, promo := some k } : Move)) [Kind.queen, Kind.rook, Kind.bishop, Kind.knight]
      else [{ src := s, dst := t }]).length : Int) = if Chess.rankOf t = 7 then 4 else 1 := by
  by_cases h : Chess.rankOf t = 7 <;> simp [h]

theorem pawn_len (p : Position) {s : Nat} (h8 : 8 ≤ s) (h64 : s < 64) :
    ((pawnMoves p s .white).length : Int) ≤ (pmW s 0 + pmW s 1) + (pmW s 2 + pmW s 3) := by
  have hf : Chess.fileOf s = ((s % 8 : Nat) : Int) := rfl
  have hr : Chess.rankOf s = ((s / 8 : Nat) : Int) := rfl
  simp only [pawnMoves, List.foldr_cons, List.foldr_nil, List.length_append, beq_self_eq_true,
    ite_true, Int.mul_one]
  push_cast
  refine Int.add_le_add ?_ ?_
  · split
    · rename_i t ht
      obtain ⟨-, -, -, hr8, -, hrt, -⟩ := sqAt_some ht
      split
      · simp only [List.length_append]; push_cast; rw [promo_len]
        rw [hrt]
        simp only [pmW]
        repeat' split
        all_goals simp only [beq_iff_eq, List.length_cons, List.length_nil] at *
        all_goals omega
      · simp [pmW]
        repeat' split
        all_goals omega
    · simp [pmW]
      repeat' split
      all_goals omega
  · simp only [pmW]
    rcases h1 : sqAt (Chess.fileOf s + -1) (Chess.rankOf s + 1) with _ | t1 <;>
      rcases h2 : sqAt (Chess.fileOf s + 1) (Chess.rankOf s + 1) with _ | t2 <;>
      simp only [List.length_append, List.length_nil, List.append_nil, List.nil_append] <;> push_cast
    · simp
      repeat' split
      all_goals omega
    · obtain ⟨hf2, hf2', -, hr2, -, hrt2, -⟩ := sqAt_some h2
      repeat' split
      all_goals simp only [beq_iff_eq, List.length_cons, List.length_nil, List.length_map,
        Bool.and_eq_true] at *
      all_goals omega
    · obtain ⟨hf1, hf1', -, hr1, -, hrt1, -⟩ := sqAt_some h1
      repeat' split
      all_goals simp only [beq_iff_eq, List.length_cons, List.length_nil, List.length_map,
        Bool.and_eq_true] at *
      all_goals omega
    · obtain ⟨hf1, hf1', -, hr1, -, hrt1, -⟩ := sqAt_some h1
      obtain ⟨hf2, hf2', -, -, -, hrt2, -⟩ := sqAt_some h2
      repeat' split
      all_goals simp only [beq_iff_eq, List.length_cons, List.length_nil, List.length_map,
        Bool.and_eq_true] at *
      all_goals omega

def geoT (s : Nat) : List Nat := squares.filter fun t => !(kindsFor s t).isEmpty
def pmJ (s : Nat) : List Nat := (List.range 4).filter fun j => pmW s j ≠ 0

theorem pmW_nonneg (s j : Nat) : 0 ≤ pmW s j := by
  unfold pmW; dsimp only
  repeat' split
  all_goals omega

theorem lsum_filter_zero (L : List Nat) (g : Nat → Int) (q : Nat → Bool)
    (hq : ∀ a, q a = false → g a = 0) : lsum (L.filter q) g = lsum L g := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.filter_cons]
    cases h : q a
    · simp only [Bool.false_eq_true, ite_false, lsum_cons, ih, hq a h]; omega
    · simp only [ite_true, lsum_cons, ih]

theorem lsum_filter_ne (L : List Nat) (g : Nat → Int) :
    lsum (L.filter fun j => g j ≠ 0) g = lsum L g :=
  lsum_filter_zero L g _ (fun a h => by simpa using h)

theorem lsum_add (L : List Nat) (g h : Nat → Int) :
    lsum L (fun a => g a + h a) = lsum L g + lsum L h := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [lsum_cons, ih]; omega

theorem objective_eval (p : Position) :
    eval (xv p) objective =
      lsum squares (fun s => lsum (geoT s) (mvVal p s) + lsum (pmJ s) (fun j => pmW s j * pcVal p s 5)) := by
  rw [lsum_add]
  unfold objective
  rw [eval_append, eval_flatMap, eval_flatMap]
  have e1 : lsum squares (fun s => eval (xv p) ((squares.filter fun t => !(kindsFor s t).isEmpty).map
      fun t => (vMv s t, 1))) = lsum squares (fun s => lsum (geoT s) (mvVal p s)) := by
    apply lsum_congr; intro s hs
    rw [eval_map, lsum_one_mul]
    apply lsum_congr; intro t ht
    exact xv_mv p (mem_squares.1 hs) (mem_squares.1 (List.mem_filter.1 ht).1)
  have e2 : lsum squares (fun s => eval (xv p) (((List.range 4).filter fun j => pmW s j ≠ 0).map
      fun j => (vPm s j, pmW s j))) =
      lsum squares (fun s => lsum (pmJ s) (fun j => pmW s j * pcVal p s 5)) := by
    apply lsum_congr; intro s hs
    rw [eval_map]
    apply lsum_congr; intro j hj
    rw [xv_pm p (mem_squares.1 hs) (List.mem_range.1 (List.mem_filter.1 hj).1)]
  rw [e1, e2]

theorem pieceMoves_eq (p : Position) (s : Nat) (pc : Piece) :
    pieceMoves p s pc = (tgts p s pc).filterMap fun t =>
      match p.at t with
      | some q => if q.color == pc.color then none else some ⟨s, t, none⟩
      | none => some ⟨s, t, none⟩ := by
  rcases pc with ⟨c, k⟩; cases k <;> rfl

theorem filterMap_len (p : Position) (s : Nat) (L : List Nat) :
    (L.filterMap fun t =>
      match p.at t with
      | some q => if q.color == Color.white then none else some (⟨s, t, none⟩ : Move)
      | none => some ⟨s, t, none⟩).length = (L.filter fun t => !isWhite p t).length := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.filterMap_cons, List.filter_cons]
    rcases h : p.at a with _ | ⟨c, k⟩
    · have hw : isWhite p a = false := by simp [isWhite, h]
      simp only [h, hw, Bool.not_false, ite_true, List.length_cons]
      rw [ih]
    · cases c
      · have hw : isWhite p a = true := by simp [isWhite, h]
        simp only [h, hw, Bool.not_true, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true]
        exact ih
      · have hw : isWhite p a = false := by simp [isWhite, h]
        have hb : (Color.black == Color.white) = false := rfl
        simp only [h, hw, hb, Bool.not_false, ite_true, Bool.false_eq_true, ite_false, List.length_cons]
        rw [ih]

theorem nonpawn_len (p : Position) {s : Nat} (hs : s < 64) {pc : Piece} (hpc : p.at s = some pc)
    (hw : pc.color = .white) (hk : pc.kind ≠ .pawn) :
    ((pieceMoves p s pc).length : Int) ≤ lsum (geoT s) (mvVal p s) := by
  rw [pieceMoves_eq, hw, filterMap_len]
  apply length_le_lsum
  · exact List.nodup_range.filter _
  · exact (tgts_nodup p hs pc).filter _
  · intro a ha
    obtain ⟨hat, han⟩ := List.mem_filter.1 ha
    obtain ⟨hk', ha64⟩ := tgts_kind p s pc a hat
    refine ⟨List.mem_filter.2 ⟨mem_squares.2 ha64, ?_⟩, ?_⟩
    · cases h : kindsFor s a with
      | nil => rw [h] at hk'; simp at hk'
      | cons _ _ => simp
    · unfold mvVal mvOk
      rw [hpc]
      simp at han
      simp [hw, hk, hat, han]
  · intro a _; exact mvVal_nonneg p s a

theorem perSq_nonneg (p : Position) (s : Nat) :
    0 ≤ lsum (geoT s) (mvVal p s) ∧ 0 ≤ lsum (pmJ s) (fun j => pmW s j * pcVal p s 5) := by
  constructor
  · exact lsum_nonneg fun a _ => mvVal_nonneg p s a
  · exact lsum_nonneg fun j _ => Int.mul_nonneg (pmW_nonneg s j) (pcVal_nonneg p s 5)

theorem lsum_range4 (g : Nat → Int) : lsum (List.range 4) g = g 0 + (g 1 + (g 2 + (g 3 + 0))) := rfl

theorem square_len (p : Position) (hA : Admissible p) {s : Nat} (hs : s < 64) (pc : Piece)
    (hpc : p.at s = some pc) (hw : pc.color = .white) :
    (((if pc.kind == .pawn then pawnMoves p s pc.color else pieceMoves p s pc).length : Nat) : Int) ≤
      lsum (geoT s) (mvVal p s) + lsum (pmJ s) (fun j => pmW s j * pcVal p s 5) := by
  have hnn := perSq_nonneg p s
  by_cases hk : pc.kind = .pawn
  · simp only [hk, beq_self_eq_true, ite_true, hw]
    have h8 : 8 ≤ s := by
      refine Decidable.byContradiction fun hlt => ?_
      apply hA.noBackPawn s (by omega)
      rw [hpc]; rcases pc with ⟨c, k⟩; simp only at hk hw; subst hk; subst hw; rfl
    have hl := pawn_len p h8 hs
    have hp5 : pcVal p s 5 = 1 := by
      rcases pc with ⟨c, k⟩; simp only at hk hw; subst hk; subst hw; simp [pcVal, hpc, kidx]
    have : lsum (pmJ s) (fun j => pmW s j * pcVal p s 5) = (pmW s 0 + pmW s 1) + (pmW s 2 + pmW s 3) := by
      rw [hp5]; unfold pmJ
      have e : (fun j => pmW s j * 1) = pmW s := by funext j; simp
      rw [e, lsum_filter_ne, lsum_range4]; omega
    omega
  · have hk' : (pc.kind == .pawn) = false := by
      rcases pc with ⟨c, k⟩; cases k <;> simp_all
    simp only [hk', Bool.false_eq_true, ite_false]
    have := nonpawn_len p hs hpc hw hk
    omega

theorem foldr_len (p : Position) (hA : Admissible p) (hw : p.turn = .white) :
    ∀ L : List Nat, (∀ s ∈ L, s < 64) →
    (((L.foldr (fun s acc =>
        match p.at s with
        | some pc =>
          if pc.color == p.turn then
            (if pc.kind == .pawn then pawnMoves p s pc.color else pieceMoves p s pc) ++ acc
          else acc
        | none => acc) []).length : Nat) : Int) ≤
      lsum L (fun s => lsum (geoT s) (mvVal p s) + lsum (pmJ s) (fun j => pmW s j * pcVal p s 5)) := by
  intro L
  induction L with
  | nil => intro _; simp [lsum]
  | cons a L ih =>
    intro hL
    have ha := hL a (by simp)
    have ihL := ih (fun s hs => hL s (by simp [hs]))
    simp only [List.foldr_cons, lsum_cons]
    have hnn := perSq_nonneg p a
    split
    · rename_i pc hpc
      split
      · rename_i hc
        have hwc : pc.color = .white := by rw [hw] at hc; simpa using hc
        rw [List.length_append]
        push_cast
        have := square_len p hA ha pc hpc hwc
        omega
      · omega
    · omega

theorem castle_len (p : Position) : (castleMoves p).length ≤ 2 := by
  unfold castleMoves
  dsimp only
  simp only [List.length_append]
  repeat' split
  all_goals simp

/-- White's legal moves are at most the model's count plus 2 (castling). -/
theorem legal_le_model (p : Position) (hA : Admissible p) (hw : p.turn = .white) :
    ((legalMoves p).length : Int) ≤ eval (xv p) objective + 2 := by
  have h1 : (legalMoves p).length ≤ (pseudoMoves p).length := List.length_filter_le _ _
  have h3 := castle_len p
  rw [objective_eval]
  have : squares = List.range 64 := rfl
  rw [this]
  suffices h : ((pseudoMoves p).length : Int) ≤ lsum (List.range 64)
      (fun s => lsum (geoT s) (mvVal p s) + lsum (pmJ s) (fun j => pmW s j * pcVal p s 5)) + 2 by
    omega
  unfold pseudoMoves
  rw [List.length_append]
  push_cast
  have hmem : ∀ s ∈ List.range 64, s < 64 := fun s hs => List.mem_range.1 hs
  generalize List.range 64 = L at hmem ⊢
  induction L with
  | nil => simp [lsum]; omega
  | cons a L ih =>
    have ha := hmem a (by simp)
    have ihL := ih (fun s hs => hmem s (by simp [hs]))
    simp only [List.foldr_cons, lsum_cons]
    have hnn := perSq_nonneg p a
    split
    · rename_i pc hpc
      split
      · rename_i hc
        have hwc : pc.color = .white := by rw [hw] at hc; simpa using hc
        rw [List.length_append]
        push_cast
        have := square_len p hA ha pc hpc hwc
        omega
      · omega
    · omega

/-- **Main theorem.** In every admissible position with White to move, White
    has at most 250 legal moves. -/
theorem white_moves_le_250 (p : Position) (hA : Admissible p) (hw : p.turn = .white) :
    (legalMoves p).length ≤ 250 := by
  have h1 := legal_le_model p hA hw
  have h2 := model_le_248 p hA
  omega

end Bound
