import Bound.BlackKing
import Bound.Parse
open Bound

def mkMdlC (A : Array Rule2) (K : Nat) (objA : Array Int) : Mdl :=
  let T := A.map fun R => (R.terms K, R.rhs K)
  { n := numVars2, nr := A.size, rule := fun r => T.getD r ([], 0), obj := fun j => objA.getD j 0 }

def main (args : List String) : IO Unit := do
  let K := args[0]!.toNat!
  let mode := args[1]!
  let s ← IO.FS.readFile (args.getD 2 s!"Bound/data235/t{K}.tree")
  let lim := (args.getD 3 "236000000").toNat!
  let t0 ← IO.monoMsNow
  let tr := if (args.getD 2 "").endsWith ".ctree" then (parseTreeC (decodeC s) 1000000 0).1 else (parseTree (tokens s) 0).1
  let M := if mode == "c" then mkMdlC (rulesA K) K objArr else mkMdl (rulesA K) K objArr
  let t1 ← IO.monoMsNow
  let ok := chkA M 1000000 lim tr loArr hiArr
  let t2 ← IO.monoMsNow
  IO.println s!"{K} {mode} ok={ok} parse={t1-t0}ms check={t2-t1}ms"
