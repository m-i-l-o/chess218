import Bound.Final218
import Bound.Black218Of
/-!
# The 218 bound for both sides

In every position reachable in a real game, the side to move has at most 218 legal moves.
-/
namespace Bound.V218
open Bound Chess

/-- **Black has at most 218 legal moves in any reachable position with Black to move.** -/
theorem reachable_black_le_218 {g : Game} (h : Reachable g) (hb : g.pos.turn = .black) :
    (legalMoves g.pos).length ≤ 218 :=
  reachable_black_le_218_of sq218 h hb

/-- **Whoever is to move has at most 218 legal moves.** -/
theorem reachable_le_218 {g : Game} (h : Reachable g) : (legalMoves g.pos).length ≤ 218 := by
  cases hc : g.pos.turn
  · exact reachable_white_le_218 h hc
  · exact reachable_black_le_218 h hc

end Bound.V218
