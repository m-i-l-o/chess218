import Bound.Gen218
import Bound.MirrorPlay
/-!
# Black's side, from White's

Flip the board top to bottom and swap the colours: a reachable position with Black to move becomes a
White-to-move position the White proof covers, with the same number of legal moves (`Bound/MirrorPlay.lean`).
So the per-square results `Sq218 K` bound Black too.
-/
namespace Bound.V218
open Bound Chess

theorem reachable_black_le_218_of (hS : ∀ K, K < 64 → Sq218 K) {g : Game} (h : Reachable g)
    (hb : g.pos.turn = .black) : (legalMoves g.pos).length ≤ 218 := by
  obtain ⟨hw, ⟨K, hc⟩, hlen⟩ := reachable_black_case h hb
  have := legal_le_218_of (g := ⟨mirror g.pos, []⟩) hw K hc (hS K hc.lt)
  rw [← hlen]; exact this

end Bound.V218
