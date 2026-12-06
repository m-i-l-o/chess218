import Bound.Count240
import Bound.Reach
/-!
# Where generated moves land
-/
namespace Bound
open Chess

set_option maxHeartbeats 8000000 in
/-- A pawn never moves onto a piece of its own colour. -/
theorem pawn_not_own (p : Position) (s : Nat) (c : Color) : ∀ x ∈ pawnMoves p s c,
    p.at x.dst = none ∨ ∃ q, p.at x.dst = some q ∧ q.color ≠ c := by
  unfold pawnMoves
  simp only [List.foldr_cons, List.foldr_nil, List.forall_mem_append]
  generalize (if (c == Color.white) = true then (1 : Int) else -1) = dir
  rcases h1 : sqAt (Chess.fileOf s) (Chess.rankOf s + dir) with _ | t1 <;>
  rcases h3 : sqAt (Chess.fileOf s + -1) (Chess.rankOf s + dir) with _ | t3 <;>
  rcases h4 : sqAt (Chess.fileOf s + 1) (Chess.rankOf s + dir) with _ | t4 <;>
  dsimp only <;>
  repeat' (first | split | apply And.intro)
  all_goals simp_all

set_option maxHeartbeats 8000000 in
/-- A pawn move onto an empty square in another file is en passant: an enemy pawn
    stands just behind the target square. -/
theorem pawn_ep (p : Position) (s : Nat) (c : Color) : ∀ x ∈ pawnMoves p s c,
    p.at x.dst = none → Chess.fileOf s ≠ Chess.fileOf x.dst →
    p.at (if c == .white then x.dst - 8 else x.dst + 8) = some ⟨c.other, .pawn⟩ := by
  unfold pawnMoves
  simp only [List.foldr_cons, List.foldr_nil, List.forall_mem_append]
  generalize (if (c == Color.white) = true then (1 : Int) else -1) = dir
  rcases h1 : sqAt (Chess.fileOf s) (Chess.rankOf s + dir) with _ | t1 <;>
  rcases h2 : sqAt (Chess.fileOf s) (Chess.rankOf s + 2 * dir) with _ | t2 <;>
  rcases h3 : sqAt (Chess.fileOf s + -1) (Chess.rankOf s + dir) with _ | t3 <;>
  rcases h4 : sqAt (Chess.fileOf s + 1) (Chess.rankOf s + dir) with _ | t4 <;>
  dsimp only <;>
  (try have r1 := sqAt_some h1) <;> (try have r2 := sqAt_some h2) <;>
  repeat' (first | split | apply And.intro)
  all_goals simp_all

set_option maxHeartbeats 8000000 in
/-- A White pawn moving onto an occupied square moves one file over and one rank up. -/
theorem pawn_cap_white (p : Position) (s : Nat) : ∀ x ∈ pawnMoves p s .white,
    p.at x.dst ≠ none →
    sqAt (Chess.fileOf s + -1) (Chess.rankOf s + 1) = some x.dst ∨
    sqAt (Chess.fileOf s + 1) (Chess.rankOf s + 1) = some x.dst := by
  unfold pawnMoves
  have hww : (Color.white == Color.white) = true := rfl
  simp only [List.foldr_cons, List.foldr_nil, List.forall_mem_append, hww, ite_true]
  rcases h1 : sqAt (Chess.fileOf s) (Chess.rankOf s + 1) with _ | t1 <;>
  rcases h3 : sqAt (Chess.fileOf s + -1) (Chess.rankOf s + 1) with _ | t3 <;>
  rcases h4 : sqAt (Chess.fileOf s + 1) (Chess.rankOf s + 1) with _ | t4 <;>
  dsimp only <;>
  repeat' (first | split | apply And.intro)
  all_goals simp_all

/-- Other pieces never move onto a piece of their own colour either. -/
theorem piece_not_own {p : Position} {s : Nat} {pc : Piece} {m : Move} (h : m ∈ pieceMoves p s pc) :
    p.at m.dst = none ∨ ∃ q, p.at m.dst = some q ∧ q.color ≠ pc.color := by
  rw [pieceMoves_eq] at h
  obtain ⟨t, ht, hm⟩ := List.mem_filterMap.1 h
  split at hm
  · rename_i q hq
    split at hm
    · simp at hm
    · rename_i hc; simp only [Option.some.injEq] at hm; subst hm
      exact Or.inr ⟨q, hq, by simpa using hc⟩
  · rename_i hq; simp only [Option.some.injEq] at hm; subst hm; exact Or.inl hq

/-- Facts about castling moves: the king lands on an empty square, and the square the
    rook moves to is empty. -/
theorem castle_facts {p : Position} {m : Move} (h : m ∈ castleMoves p) :
    p.at m.dst = none ∧ (m.dst = m.src + 2 → p.at (m.src + 1) = none) ∧
      (m.src = m.dst + 2 → p.at (m.src - 1) = none) := by
  unfold castleMoves at h
  dsimp only at h
  have hww : (Color.white == Color.white) = true := rfl
  have hbw : (Color.black == Color.white) = false := rfl
  cases hturn : p.turn <;>
    simp only [hturn, hww, hbw, ite_true, ite_false, Bool.false_eq_true] at h <;>
    rcases List.mem_append.1 h with hq | hq <;>
    (split at hq
     · rename_i hcond
       simp only [List.mem_singleton] at hq; subst hq
       simp only [Bool.and_eq_true, beq_iff_eq] at hcond
       refine ⟨?_, ?_, ?_⟩ <;> (try intro) <;> simp_all <;> omega
     · simp at hq)

end Bound
