# White has at most 250 legal moves (Lean 4 proof)

Main theorem (`Bound/Reach.lean`):

```lean
theorem Bound.reachable_white_le_250 {g : Chess.Game} (h : Chess.Reachable g)
    (hw : g.pos.turn = .white) : (Chess.legalMoves g.pos).length ≤ 250
```

In every position reachable in a real game, White to move has at most 250
legal moves. It combines `white_moves_le_250` (`Bound/Count.lean`, for any
*admissible* position) with `reachable_admissible` (every reachable position
is admissible).

`Chess.legalMoves` is the full rules of chess from `Bound/Chess.lean` (the
same `ChessRules.lean` as before: castling, en passant, promotions, pins,
check). `Admissible` says White's material is possible in a real game: at most
one White king, promotions + pawns at most 8, at most 16 White pieces, no
White pawn on rank 1. The theorem also applies to Black by mirroring the board.

## How the proof works
1. A linear model of White's moves (`Bound/Model.lean`), with only five kinds
   of rules: one king; material limits; a move needs a piece that moves that
   way; a slider reaching a square also reaches the one before it; and at most
   one move onto a square per direction (none onto a White piece).
2. A weights certificate (`Bound/CertData.lean`, 2,025 weighted rules) whose
   weighted sum gives `10^6 · moves ≤ 248,856,206`, so at most 248.
3. Faithfulness (`Values`, `Moves`, `Rules`, `Prefix`, `DirW`): every rule
   holds for every admissible position, proved from `Chess.slide` and friends.
4. Counting (`Nodup`, `Count`): legal moves ≤ model count + 2 (castling); en
   passant and promotions are inside the pawn count.
5. Reachability (`PlayCount`, `Gen`, `Reach`): White's material only shrinks,
   promotes, or moves; bishops keep their colour; White pawns never return to
   rank 1; castling moves the player's own rook. So admissibility holds at the
   start and after every legal move.

## What is trusted
`#print axioms Bound.white_moves_le_250`: Lean's three standard axioms plus one
`native_decide` (the certificate arithmetic, run as compiled code; same trust
as `bv_decide`). Everything else is checked by the kernel.

## Not yet covered
* The 218 bound itself needs the case split described in the project notes.

## Build
Lean 4.37.0-rc2: `lake build` (about a minute).
