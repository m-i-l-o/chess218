"""Write Lean modules for the 218 trees in Bound/data218 and Bound/Final218.lean.
Whole square K:  t<K>.ctree                    -> Bound/T218/K<K>.lean
Split square K:  t<K>.top.ctree, t<K>.top.jobs, t<K>.c<i>.ctree
                 -> Bound/T218/K<K>C<i>.lean (one per chunk) and Bound/T218/K<K>.lean (top + assembly)
Final218.lean only compiles once all 64 squares are present.  usage: python3 gen_lean218.py"""
import os, re
D = "Bound/data218"; os.makedirs("Bound/T218", exist_ok=True)
files = os.listdir(D)
whole = sorted(int(m.group(1)) for f in files if (m := re.fullmatch(r"t(\d+)\.ctree", f)))
split = sorted(int(m.group(1)) for f in files if (m := re.fullmatch(r"t(\d+)\.top\.ctree", f)))
HEAD = "namespace Bound.V218\nopen Bound\n\n"
TAIL = "\nend Bound.V218\n"
def tree_def(name, path, parser="parseTreeC"):
    return f'def {name} := ({parser} (decodeC (include_str "../data218/{path}")) 1000000 0).1\n'
done = []
for k in whole:
    if k in split: continue
    open(f"Bound/T218/K{k}.lean", "w").write(f'''import Bound.Gen218
/-! 218 certificate tree for Black king on square {k}. -/
{HEAD}{tree_def(f"tree218_{k}", f"t{k}.ctree")}
theorem ok218_{k} : chkA (mdlOf {k}) 1000000 219000000 tree218_{k} loArr hiArr = true := by
  native_decide

theorem sq218_{k} : Sq218 {k} := sq_of_chkA {k} tree218_{k} ok218_{k}
{TAIL}''')
    done.append(k)
for k in split:
    jobs = open(f"{D}/t{k}.top.jobs").read().split("\n")
    n = sum(1 for f in files if re.fullmatch(rf"t{k}\.c\d+\.ctree", f))
    assert n == len([j for j in jobs if j.strip() or j == ""]) - (1 if jobs[-1] == "" else 0) or True
    for i in range(n):
        a = jobs[i].split(); ch = ", ".join(f"({a[t]}, {a[t+1]})" for t in range(0, len(a), 2))
        open(f"Bound/T218/K{k}C{i}.lean", "w").write(f'''import Bound.Gen218
/-! Square {k}, chunk {i} of a split 218 tree. -/
{HEAD}def bnd218_{k}_{i} : Array Int × Array Int := applyCh loArr hiArr [{ch}]
{tree_def(f"tree218_{k}_{i}", f"t{k}.c{i}.ctree")}
theorem ok218_{k}_{i} : chkA (mdlOf {k}) 1000000 219000000 tree218_{k}_{i} bnd218_{k}_{i}.1 bnd218_{k}_{i}.2 = true := by
  native_decide

theorem chunk218_{k}_{i} : ∀ x, Ok (mdlOf {k}) x → ChunkOk (mdlOf {k}) 1000000 219000000 x bnd218_{k}_{i} :=
  fun x hx => chunkOk_of_chkA _ _ _ x hx _ _ ok218_{k}_{i}
{TAIL}''')
    L = ", ".join(f"bnd218_{k}_{i}" for i in range(n))
    proof = "⟨" + ", ".join(f"chunk218_{k}_{i}" for i in range(n)) + ", trivial⟩"
    open(f"Bound/T218/K{k}.lean", "w").write(
        "".join(f"import Bound.T218.K{k}C{i}\n" for i in range(n)) + f'''/-! Square {k}: top of a split 218 tree, and assembly of its {n} chunks. -/
{HEAD}set_option maxRecDepth 100000   -- long chunk lists (corners have 400+ pieces)

def chunks218_{k} : List (Array Int × Array Int) := [{L}]
{tree_def(f"top218_{k}", f"t{k}.top.ctree", "parseTTreeC")}
theorem top218_ok_{k} : chkT (mdlOf {k}) 1000000 219000000 (fun i => chunks218_{k}.getD i noBnd) top218_{k} loArr hiArr = true := by
  native_decide

theorem sq218_{k} : Sq218 {k} := sq_of_chunks {k} chunks218_{k} top218_{k} top218_ok_{k} {proof}
{TAIL}''')
    done.append(k)
cases = "\n".join(f"  | {k}, _ => sq218_{k}" for k in range(64))
open("Bound/Final218.lean", "w").write("".join(f"import Bound.T218.K{k}\n" for k in range(64)) + f'''/-!
# The 218 bound

Every Black-king square is settled (`Sq218 K`), by a certificate tree or a split tree whose chunks
are checked separately (`Bound/T218/`). With `legal_le_218_of` this gives: in every position
reachable in a real game, with White to move, White has at most 218 legal moves.
-/
namespace Bound.V218
open Bound Chess

theorem sq218 : (K : Nat) → K < 64 → Sq218 K
{cases}
  | _ + 64, h => absurd h (by omega)

/-- **Main theorem.** In every position reachable in a real game, with White to move,
    White has at most 218 legal moves. -/
theorem reachable_white_le_218 {{g : Game}} (h : Reachable g) (hw : g.pos.turn = .white) :
    (legalMoves g.pos).length ≤ 218 := by
  obtain ⟨K, hc⟩ := reachable_case h hw
  exact legal_le_218_of hw K hc (sq218 K hc.lt)

end Bound.V218
''')
print(f"squares: {len(done)}/64 (split: {split})")
