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

## Fractional pieces: the idea that makes it work

Checking every possible chess position one by one is hopeless. Instead, the solver is allowed to cheat in one
specific way: **pieces may come in fractions.** It can put "0.43 of a queen" on e8 and "0.29 of a queen" on c8, as
long as every rule of the model still holds on average (at most one piece per square, at most 16 White pieces in
total, paths must be clear, and so on). Each fraction of a piece earns that fraction of its moves.

This sounds like nonsense, but it is a standard trick (a *linear programming relaxation*), and it has one property
that matters: **cheating can only help the count.** Every real position is also a "fractional" position where every
piece happens to be 0 or 1, so the best fractional score is always at least the best real score. If even the
cheating version can't reach 219, no real position can.

![The solver's fractional positions for the Black king on g8](docs/fractional-pieces.png)

At the start the cheat is too generous. The best fractional score is between 236 and 248 depending on the Black
king's square (248.28 with the king on a8 or h8). So the solver **splits**: it picks a piece that is undecided (say a
queen on h6 at 0.5) and makes two cases, "queen on h6: yes" and "queen on h6: no". In each case that piece must be
whole, the solver re-optimises, and the score drops. It keeps splitting each case until every branch scores below
219. Real positions have a whole number of moves, so below 219 means at most 218.

One real branch, Black king on h8 (from the solver, following the "yes" side each time):

| After split | Piece forced on | Best fractional score |
|---|---|---|
| start | (none) | 248.28 |
| 1 | queen h6 | 243.91 |
| 2 | queen g3 | 240.98 |
| 3 | queen e2 | 238.31 |
| 4 | rook a1 | 237.61 |
| 5 | queen d4 | 233.44 |
| 6 | queen h1 | 232.65 |
| 7 | queen b3 | 229.94 |
| 8 | queen c6 | 225.87 |
| 9 | queen a5 | 223.05 |
| 10 | queen f5 | 219.32 |
| 11 | bishop f7 | **216.50**, below 219: done |

![The same branch, one board per split](docs/splits-animation.gif)

([all twelve boards in one image](docs/splits-step-by-step.png))

The "no" side of every split is handled the same way; the full set of branches for all 64 squares is the
certificate data (5,162 files). The generator picks what to split on by *strong branching*: it tries the 10 most
undecided pieces both ways and splits on the one that lowers both sides the most.

**Where Lean comes in.** The solver's decimals are never trusted. At each finished branch the solver also writes
down a set of weights: how much of each model rule to add up so that the total is forced below 219. Lean checks
those weights with exact whole-number arithmetic, and checks that every split covers both cases. A wrong weight or a
missing case makes the check fail.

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
