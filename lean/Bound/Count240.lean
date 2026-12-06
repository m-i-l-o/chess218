import Bound.Faithful240
import Bound.Count
/-!
# Counting with castling inside the model
-/
namespace Bound
open Chess

theorem castle_len2 (p : Position) (hw : p.turn = .white) :
    ((castleMoves p).length : Int) ≤ c1Val p + c2Val p := by
  unfold castleMoves c1Val c2Val
  have hww : (Color.white == Color.white) = true := rfl
  simp only [hw, hww, ite_true, Nat.zero_add, List.length_append]
  split <;> split <;> rename_i h1 h2 <;>
    simp only [Bool.and_eq_true, beq_iff_eq] at h1 h2 <;>
    simp only [List.length_cons, List.length_nil] <;>
    (try split) <;> (try split) <;> simp_all <;> omega

/-- White's legal moves are at most the model's count, castling included. -/
theorem legal_le_model2 (p : Position) (hA : Admissible p) (hw : p.turn = .white) :
    ((legalMoves p).length : Int) ≤ eval (xv p) objective + c1Val p + c2Val p := by
  have h1 : (legalMoves p).length ≤ (pseudoMoves p).length := List.length_filter_le _ _
  have h3 := castle_len2 p hw
  rw [objective_eval]
  have : squares = List.range 64 := rfl
  rw [this]
  suffices h : ((pseudoMoves p).length : Int) ≤ lsum (List.range 64)
      (fun s => lsum (geoT s) (mvVal p s) + lsum (pmJ s) (fun j => pmW s j * pcVal p s 5)) +
        (castleMoves p).length by
    omega
  unfold pseudoMoves
  rw [List.length_append]
  push_cast
  have hmem : ∀ s ∈ List.range 64, s < 64 := fun s hs => List.mem_range.1 hs
  generalize List.range 64 = L at hmem ⊢
  induction L with
  | nil => simp [lsum]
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

end Bound
