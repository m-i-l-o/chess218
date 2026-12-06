# chess218: a Lean proof that White has at most 218 legal moves

**Claim** (`Bound.V218.reachable_white_le_218` in `lean/Bound/Final218.lean`): in every position
reachable from the starting position in a real game, with White to move, White has at most
218 legal moves.

## How it works
- `lean/Bound/Chess.lean` defines the rules of chess. This is the part to read to trust the statement.
- A linear "counting model" over-estimates White's moves. Every rule of the model is proven
  to hold in real chess (`Faithful240.lean` and friends).
- For each of the 64 squares of the Black king, a certificate tree (`lean/Bound/data218/t<K>.ctree`)
  shows the model can't exceed 218. `chkA` (`Tree.lean`) checks a tree; `chkA_sound` proves that a
  passing tree really bounds the model. The trees are produced by an untrusted search program
  (`gen/gen4.py`). A wrong tree just fails the check.
- `Final218.lean` puts the 64 squares together.

## Trust
Lean's kernel, plus Lean's compiler (the checks use `native_decide`). Run
`#print axioms Bound.V218.reachable_white_le_218` to see exactly what is assumed.

## Reproduce
On Ubuntu: `bash run.sh` (builds any missing trees on all cores, then checks everything in Lean);
`bash run.sh status` for progress.

Ideas credited: the integer-programming approach to the 218 question follows Tobs40's work
(lichess.org/@/Tobs40). All code here is written from scratch.
