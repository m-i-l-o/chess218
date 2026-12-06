# White has at most 235 legal moves (Lean 4, core only)

Main theorem (`Bound/Final235.lean`):

    theorem reachable_white_le_235 {g : Game} (h : Reachable g) (hw : g.pos.turn = .white) :
        (legalMoves g.pos).length ≤ 235

Axioms: `propext`, `Classical.choice`, `Quot.sound`, plus three `native_decide` checks
(the objective-index check from the 250 proof, the rule side conditions, and the 64 trees).

## How it fits together
- `Tree.lean`      generic certificate-tree checker `chkA` and its soundness proof `chkA_sound`
- `Model240.lean`  the per-square model (Black king on K): the 250 rule families, plus
                   one-piece-per-square, Black-king-not-attacked, path-clear, castling variables,
                   and "at most 2 rooks + rook promotions" (`matR`)
- `KingSafe.lean`  a White piece with a clear line to K means K is attacked (`att_of_clear`)
- `Faithful240.lean` every rule of the model holds for real positions (`valid2`)
- `Count240.lean`  White's legal moves ≤ the model's count (castling inside the model)
- `PawnFacts.lean`, `BlackKing.lean` in every reachable position with White to move,
                   the Black king is on some square K that White does not attack
- `Trees235.lean`  the 64 certificate trees (data235/t<K>.tree, 15.7k certificates, ~200 MB) and their check
- `Final235.lean`  assembly

(The file names still say 240 for the model; the same model, plus `matR`, gives 235.)

## Regenerating the trees
`generator/`: `Export.lean` writes the rule lists from Lean; `SB=6 gen.py <K> 235 out rules_<K>.txt`
runs the certified search (needs `highspy`; `SB=6` tries 6 candidate splits per node and keeps
the best); `run235.sh` does all 64 squares and can be restarted where it stopped.
The trees need not be trusted: Lean rejects any tree whose arithmetic is wrong
(tested: zeroing one leaf's weights makes the check fail).

Build: `lake build` (about 15 minutes; the tree check itself is about 7 minutes).
