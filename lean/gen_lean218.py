"""Write Bound/T218/K<k>.lean for each Bound/data218/t<k>.ctree, and Bound/Final218.lean
(which only compiles once all 64 exist). usage: python3 gen_lean218.py"""
import os
os.makedirs("Bound/T218", exist_ok=True)
have = sorted(int(f[1:-6]) for f in os.listdir("Bound/data218") if f.endswith(".ctree"))
for k in have:
    open(f"Bound/T218/K{k}.lean", "w").write(f'''import Bound.Gen218
/-! 218 certificate tree for Black king on square {k} (compact format, see Parse.lean). -/
namespace Bound.V218
open Bound

def tree218_{k} : Tree := (parseTreeC (decodeC (include_str "../data218/t{k}.ctree")) 1000000 0).1

theorem ok218_{k} : chkA (mdlOf {k}) 1000000 219000000 tree218_{k} loArr hiArr = true := by
  native_decide

end Bound.V218
''')
cases = "\n".join(f"  | {k}, _ => ⟨tree218_{k}, ok218_{k}⟩" for k in range(64))
open("Bound/Final218.lean", "w").write(f'''{chr(10).join(f"import Bound.T218.K{k}" for k in range(64))}
/-!
# The 218 bound

Every Black-king square has a certificate tree that passes the check with limit 219·S
(`Bound/T218/K<k>.lean`). With `legal_le_218_of` this gives: in every position reachable
in a real game, with White to move, White has at most 218 legal moves.
-/
namespace Bound.V218
open Bound Chess

def tree218 : (K : Nat) → K < 64 → {{ t : Tree // chkA (mdlOf K) 1000000 219000000 t loArr hiArr = true }}
{cases}
  | _ + 64, h => absurd h (by omega)

/-- **Main theorem.** In every position reachable in a real game, with White to move,
    White has at most 218 legal moves. -/
theorem reachable_white_le_218 {{g : Game}} (h : Reachable g) (hw : g.pos.turn = .white) :
    (legalMoves g.pos).length ≤ 218 := by
  obtain ⟨K, hc⟩ := reachable_case h hw
  obtain ⟨t, ht⟩ := tree218 K hc.lt
  exact legal_le_218_of hw K hc t ht

end Bound.V218
''')
print("modules for", have, f"({len(have)}/64)")
