# chess218: a Lean proof that White has at most 218 legal moves

**Black too (new):** `Bound.V218.reachable_le_218` in `lean/Bound/Black218.lean` covers whoever is to move. Flipping
the board top to bottom and swapping colours turns a Black-to-move position into a White-to-move one with the same
number of legal moves (`Mirror.lean`, `MirrorPlay.lean`), so the same 64 square results apply. The flip argument is
checked (`lake build Bound.Black218Of`, no extra trees needed); the one-line combination with `Final218` still needs a
run on a machine that has the full build (`lake build Bound.Black218`).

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

## What has to be trusted

- Lean's kernel, and Lean's compiler: the tree checks use `native_decide`, which runs compiled code. In this Lean
  version each such check is recorded as its own axiom (`..._native.native_decide.ax_1_1`, 5,113 of them), stating
  that the compiled checker returned `true`. `#print axioms Bound.V218.reachable_white_le_218` lists exactly these plus
  Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) — and no `sorryAx`.
- That `Chess.lean` says what chess is.
Nothing else: there is no `sorry`, and no solver output is taken on trust.

## Re-checking it yourself

The trees are several GB and are not stored in git (archive: `trees218.tar.gz`).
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
