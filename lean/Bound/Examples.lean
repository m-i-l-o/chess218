import Bound.Count
/-! Sanity checks: the record positions satisfy the hypotheses. -/
namespace Bound
open Chess

def petrovic : Position := fen! "R6R/3Q4/1Q4Q1/4Q3/2Q4Q/Q4Q2/pp1Q4/kBNN1KB1 w - - 0 1"

theorem petrovic_admissible : Admissible petrovic :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The theorem applies to Petrović's position (which has exactly 218). -/
example : (legalMoves petrovic).length ≤ 250 := white_moves_le_250 _ petrovic_admissible rfl
example : (legalMoves petrovic).length = 218 := by decide +kernel

end Bound
