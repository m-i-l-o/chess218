# chess218: a Lean proof that the side to move has at most 218 legal moves

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24958724.svg)](https://doi.org/10.5281/zenodo.24958724) Certificate data on Zenodo

**Both sides:** `Bound.V218.reachable_le_218` (`lean/Bound/Black218.lean`): whoever is to move has at most 218 legal
moves. Flipping the board top to bottom and swapping colours turns a Black-to-move position into a White-to-move one
with the same number of legal moves (`Mirror.lean`, `MirrorPlay.lean`), so the same 64 square results apply.
`lake build Bound.Black218` succeeds (checked 7 December 2026); its axioms are the same as the White theorem's.

**Status: complete.** `lake build Bound.Final218` succeeds (10,280 modules, checked on 7 December 2026).

**Theorem** (`Bound.V218.reachable_white_le_218`, in `lean/Bound/Final218.lean`): in every position reachable
from the starting position in a legal game, with White to move, White has at most 218 legal moves.

218 is attained (Petrović's position), so this is the exact maximum. The result itself was first established by
Tobs40 (lichess.org/@/Tobs40) with an integer-programming solver; this project re-derives it with every step
checked by Lean, so no solver, model code or hand argument has to be trusted.

## What is proven, and how

1. **Chess** is defined in `lean/Bound/Chess.lean` (~450 lines): board, moves, legality, games from the start
   position. *This is the part a reader must check by eye to trust the statement.*
2. **A counting model.** For each position, a vector of 0/1 (and small integer) variables records which pieces stand
   where and which moves are available. A list of linear rules (`Model240.lean`, `rulesL`) holds for every real
   position — each rule is proven from the chess definitions (`Faithful240.lean` and friends) — and the model's
   objective is an upper bound on White's legal moves (`legal_le_model2`).
3. **Case split on the Black king's square** (64 cases). For each, a *certificate tree* shows the model's value is
   at most 218: every leaf carries weights whose combination of rules bounds the objective below 219, and every
   split covers both values of a variable. `chkA` (`Tree.lean`) checks a tree; `chkA_sound` proves that a passing
   tree really bounds the model. Big squares are cut into a *top* tree with numbered holes plus separately checked
   pieces (`Split.lean`: `chkT`, `chkT_sound`).
4. `Final218.lean` combines the 64 squares into the theorem above.

The certificate trees are produced by untrusted programs (`gen/gen4.py`, `gen/gen5.py`, using the HiGHS LP solver).
A wrong tree is simply rejected by the checker; it cannot make Lean accept a false statement.

**Why the solver's numbers have decimals.** To search quickly, the solver relaxes the model: variables may take
fractional values ("0.43 of a queen on e8"). That can only over-count, so its maximum is a safe upper bound. With the
Black king on g8, for example, it starts at 245.95. Each split fixes one variable to 0 or 1, and the bound drops; one
real branch on g8 reaches 215.37 after eight splits, below 219, so it becomes a leaf. Real positions have whole
numbers of moves, so a bound below 219 means at most 218. The leaf's weights (scaled to integers) are what Lean
checks, so the solver's arithmetic is never trusted.

## What has to be trusted

- Lean's kernel, and Lean's compiler: the tree checks use `native_decide`, which runs compiled code. In this Lean
  version each such check is recorded as its own axiom (`..._native.native_decide.ax_1_1`, 5,113 of them), stating
  that the compiled checker returned `true`. `#print axioms Bound.V218.reachable_white_le_218` lists exactly these plus
  Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) — and no `sorryAx`.
- That `Chess.lean` says what chess is.
Nothing else: there is no `sorry`, and no solver output is taken on trust.

## Re-checking it yourself

The trees (5,162 files, 19.7 GB; 8.6 GiB as `trees218.tar.gz`) are not stored in git. They are archived on Zenodo: [doi.org/10.5281/zenodo.24958724](https://doi.org/10.5281/zenodo.24958724). Checking needs about 70 GB of free disk.
```
git clone https://github.com/m-i-l-o/chess218 && cd chess218
tar -xzf /path/to/trees218.tar.gz          # fills lean/Bound/data218
curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
export PATH=$HOME/.elan/bin:$PATH
cd lean && python3 gen_lean218.py && lake build Bound.Final218
echo 'import Bound.Final218
#print axioms Bound.V218.reachable_white_le_218' > /tmp/ax.lean && lake env lean /tmp/ax.lean
```
The build checks every certificate. Expect roughly an hour or two on a 64-core machine, much longer on a laptop.

## Producing the trees from scratch (optional)
`bash run.sh` on an Ubuntu machine builds every tree on all cores (`bash run.sh status` for progress), and
`assist.sh` / `merger.sh` re-split long-running pieces. `bash lean.sh` then cuts oversized files, writes the Lean
modules and checks everything. `SAVING.md` covers copying the trees off a rented machine.

## Credits
The integer-programming approach to the 218 question follows Tobs40's work. All code here is written from scratch;
it uses only Lean's core library (no Mathlib) for the proof, and HiGHS (search only, untrusted) to find certificates.

SHA-256 checksums of the archives:
```
dd3a696142f53791ca4a2f13b37871140a6673b58f203221362f2ceb83167279  trees218.tar.gz
9ac8a225b1c1e9cb55cb18d0cb56bb61da42cfce7b7cb672bcaa3e2590892dc0  lean-build.tar.gz
```
