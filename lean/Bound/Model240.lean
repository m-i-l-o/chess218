import Bound.Tree
import Bound.Faithful
/-!
# The per-square model for the 240 bound

One model for each square `K` of the Black king. Variables are those of the 250 model
(numbers below 4741) plus

* `vB s = 4741 + s`: some Black piece other than the king on `K` stands on `s`.

Rules: the families of the 250 model, plus
* `onePerSq s`: at most one piece on `s` (none besides the king, if `s = K`);
* `kingSafe s k`: a White piece of kind `k` on `s` that would attack `K` along a clear
  line needs a piece in between (knights, kings and adjacent pieces cannot be blocked);
* `kingSafeP s`: no White pawn attacks `K`;
* `ownT s t`: no move from `s` onto a square holding a White piece (used for knight jumps,
  which the direction rule does not cover).
-/
namespace Bound

def vB (s : Nat) : Nat := 4741 + s
def numVars2 : Nat := 4807
/-- Castling variables: White king e1 + rook h1 (`4805`), White king e1 + rook a1 (`4806`). -/
def vC1 : Nat := 4805
def vC2 : Nat := 4806

/-- Squares strictly between `s` and `t` on a common line (empty list otherwise). -/
def betw (s t : Nat) : List Nat :=
  let dx := fileOf t - fileOf s
  let dy := rankOf t - rankOf s
  if s = t ∨ ¬(dx = 0 ∨ dy = 0 ∨ dx.natAbs = dy.natAbs) then [] else
  let n := max dx.natAbs dy.natAbs
  (List.range (n - 1)).map fun (i : Nat) =>
    ((rankOf s + dy.sign * ((i : Int) + 1)) * 8 + (fileOf s + dx.sign * ((i : Int) + 1))).toNat

/-- Occupancy of `z`: any White piece, or a (non-`K`) Black piece. -/
def occT (z : Nat) : List (Nat × Int) := ((List.range 6).map fun k => (vPc z k, 1)) ++ [(vB z, 1)]

/-- Does a White pawn on `s` attack `K`? -/
def pawnAtt (s K : Nat) : Bool := s + 7 = K && s % 8 ≠ 0 || s + 9 = K && s % 8 ≠ 7

inductive Rule2 where
  | base (r : Rule)
  | onePerSq (s : Nat)
  | kingSafe (s k : Nat)
  | kingSafeP (s : Nat)
  | pathClear (s t z : Nat)
  | castle (i : Nat)
  | matR
  | ownT (s t : Nat)
  | triv

def Rule2.terms (K : Nat) : Rule2 → List (Nat × Int)
  | .base r => r.terms
  | .onePerSq s => occT s
  | .kingSafe s k => (vPc s k, 1) :: (betw K s).flatMap fun z => (occT z).map fun p => (p.1, -p.2)
  | .kingSafeP s => [(vPc s 5, 1)]
  | .pathClear s t z => (vMv s t, 1) :: (if z = K then [] else occT z)
  | .castle i => match i with
    | 0 => [(vC1, 1), (vPc 4 0, -1)]
    | 1 => [(vC1, 1), (vPc 7 2, -1)]
    | 2 => [(vC2, 1), (vPc 4 0, -1)]
    | _ => [(vC2, 1), (vPc 0 2, -1)]
  | .matR => (squares.map fun s => (vPc s 2, 1)) ++ [(vPromo 1, -1)]
  | .ownT s t => (vMv s t, 1) :: (List.range 6).map fun k => (vPc t k, 1)
  | .triv => []

def Rule2.rhs (K : Nat) : Rule2 → Int
  | .base r => r.rhs
  | .onePerSq s => if s = K then 0 else 1
  | .kingSafe _ _ => 0
  | .kingSafeP _ => 0
  | .pathClear _ _ z => if z = K then 0 else 1
  | .castle _ => 0
  | .matR => 2
  | .ownT _ _ => 1
  | .triv => 0

/-- The rule list for Black king square `K` (the order the trees refer to). -/
def rulesL (K : Nat) : List Rule2 :=
  [.matR, .base .oneKing, .base .matQ, .base .matN, .base .matBl, .base .matBd, .base .matSum, .base .units] ++
  (squares.flatMap fun s => (squares.filter fun t => !(kindsFor s t).isEmpty).map fun t => Rule2.base (.needPiece s t)) ++
  (squares.flatMap fun s => (squares.filter fun t => decide (2 ≤ dist s t) && (kindsFor s t).contains 1 &&
      !(kindsFor s t).contains 4).map fun t => Rule2.base (.prefix s t)) ++
  (squares.flatMap fun s => ((List.range 4).filter fun j => pmW s j ≠ 0).map fun j => Rule2.base (.needPawn s j)) ++
  (squares.flatMap fun t => ((List.range 8).filter fun d => !(ray t (dirs.getD d (0,0))).isEmpty).map fun d =>
      Rule2.base (.dirW t d)) ++
  (squares.map Rule2.onePerSq) ++
  (squares.flatMap fun s => ((kindsFor s K).filter fun _ => s != K).map fun k => Rule2.kingSafe s k) ++
  ((squares.filter fun s => pawnAtt s K).map Rule2.kingSafeP) ++
  (squares.flatMap fun s => (squares.filter fun t => !(kindsFor s t).isEmpty).flatMap fun t =>
      (betw s t).map fun z => Rule2.pathClear s t z) ++
  [.castle 0, .castle 1, .castle 2, .castle 3] ++
  (squares.flatMap fun s => (squares.filter fun t => kindsFor s t == [4]).map fun t => Rule2.ownT s t)

def rulesA (K : Nat) : Array Rule2 := (rulesL K).toArray

def mkMdl (A : Array Rule2) (K : Nat) (objA : Array Int) : Mdl :=
  { n := numVars2, nr := A.size,
    rule := fun r => let R := A.getD r .triv; (R.terms K, R.rhs K),
    obj := fun j => objA.getD j 0 }

/-- Objective: White's moves (the 250 model's count) plus the two castling variables. -/
def objective2 : List (Nat × Int) := objective ++ [(vC1, 1), (vC2, 1)]

def objArr : Array Int := addTerms 1 objective2 (Array.replicate numVars2 0)
def loArr : Array Int := Array.replicate numVars2 0
def hiArr : Array Int := Array.ofFn (n := numVars2) fun j => if 4736 ≤ j.1 ∧ j.1 < 4741 then 8 else 1

/-! ## Export (used to drive the search in Python) -/

def ruleLine (K : Nat) (R : Rule2) : String :=
  let T := R.terms K
  " ".intercalate ((toString T.length) :: (T.flatMap fun p => [toString p.1, toString p.2]) ++ [toString (R.rhs K)])

def exportRules (dir : String) : IO Unit := do
  for K in List.range 64 do
    let ls := (rulesL K).map (ruleLine K)
    IO.FS.writeFile s!"{dir}/rules_{K}.txt" ("\n".intercalate ls ++ "\n")

end Bound
