import Bound.Split
/-! Reading token files (not part of what needs trusting: the soundness theorem holds for any tree). -/
namespace Bound

def tokens (s : String) : Array Int :=
  ((s.replace "\n" " ").splitOn " ").foldl (fun a t =>
    if t.isEmpty then a else a.push (if t == "L" then -1 else if t == "F" then -2 else if t == "S" then -3 else t.toInt!)) #[]

instance : Inhabited Tree := ⟨.leaf []⟩

partial def parseTree (a : Array Int) (pos : Nat) : Tree × Nat :=
  let tag := a.getD pos 0
  let readW (p : Nat) : Cert × Nat :=
    let k := (a.getD p 0).toNat
    ((List.range k).map fun i => ((a.getD (p + 1 + 2 * i) 0).toNat, (a.getD (p + 2 + 2 * i) 0).toNat), p + 1 + 2 * k)
  if tag == -1 then let (w, p) := readW (pos + 1); (.leaf w, p)
  else if tag == -2 then
    let (w, p) := readW (pos + 1)
    let k := (a.getD p 0).toNat
    let fx := (List.range k).map fun i => ((a.getD (p + 1 + 2 * i) 0).toNat, a.getD (p + 2 + 2 * i) 0)
    let (t, p') := parseTree a (p + 1 + 2 * k)
    (.fix w fx t, p')
  else if tag == -3 then
    let j := (a.getD (pos + 1) 0).toNat
    let (t0, p) := parseTree a (pos + 2)
    let (t1, p') := parseTree a p
    (.split j t0 t1, p')
  else (.leaf [], pos + 1)

/-! Compact format (see bound240/ctree.py): 5-bit little-endian varints over chars '0'..'o'. -/
def decodeC (s : String) : Array Nat := Id.run do
  let mut a : Array Nat := Array.mkEmpty (s.length / 2)
  let mut acc := 0
  let mut sh := 0
  for c in s.toList do
    let n := c.toNat
    if 48 ≤ n && n < 112 then
      let v := n - 48
      if v < 32 then
        a := a.push (acc + v * 2 ^ sh); acc := 0; sh := 0
      else
        acc := acc + (v - 32) * 2 ^ sh; sh := sh + 5
  return a

partial def readWC (a : Array Nat) (S : Nat) (p prev k : Nat) (acc : Array (Nat × Nat)) : Array (Nat × Nat) × Nat :=
  if k = 0 then (acc, p) else
  let x := a.getD p 0
  let r := prev + x / 2
  if x % 2 = 1 then readWC a S (p + 1) (r + 1) (k - 1) (acc.push (r, S))
  else readWC a S (p + 2) (r + 1) (k - 1) (acc.push (r, a.getD (p + 1) 0))

partial def parseTreeC (a : Array Nat) (S : Nat) (pos : Nat) : Tree × Nat :=
  let tag := a.getD pos 0
  let readW (p : Nat) : Cert × Nat :=
    let (w, p') := readWC a S (p + 1) 0 (a.getD p 0) #[]
    (w.toList, p')
  if tag == 0 then let (w, p) := readW (pos + 1); (.leaf w, p)
  else if tag == 1 then
    let (w, p) := readW (pos + 1)
    let k := a.getD p 0
    let fx := (List.range k).map fun i => (a.getD (p + 1 + 2 * i) 0, (a.getD (p + 2 + 2 * i) 0 : Int))
    let (t, p') := parseTreeC a S (p + 1 + 2 * k)
    (.fix w fx t, p')
  else if tag == 2 then
    let j := a.getD (pos + 1) 0
    let (t0, p) := parseTreeC a S (pos + 2)
    let (t1, p') := parseTreeC a S p
    (.split j t0 t1, p')
  else (.leaf [], pos + 1)

instance : Inhabited TTree := ⟨.leaf []⟩

partial def parseTTreeC (a : Array Nat) (S : Nat) (pos : Nat) : TTree × Nat :=
  let tag := a.getD pos 0
  let readW (p : Nat) : Cert × Nat :=
    let (w, p') := readWC a S (p + 1) 0 (a.getD p 0) #[]
    (w.toList, p')
  if tag == 0 then let (w, p) := readW (pos + 1); (.leaf w, p)
  else if tag == 1 then
    let (w, p) := readW (pos + 1)
    let k := a.getD p 0
    let fx := (List.range k).map fun i => (a.getD (p + 1 + 2 * i) 0, (a.getD (p + 2 + 2 * i) 0 : Int))
    let (t, p') := parseTTreeC a S (p + 1 + 2 * k)
    (.fix w fx t, p')
  else if tag == 2 then
    let j := a.getD (pos + 1) 0
    let (t0, p) := parseTTreeC a S (pos + 2)
    let (t1, p') := parseTTreeC a S p
    (.split j t0 t1, p')
  else if tag == 3 then (.hole (a.getD (pos + 1) 0), pos + 2)
  else (.leaf [], pos + 1)

/-- Bound arrays of a chunk: the root bounds with listed variables fixed. -/
def applyCh (lo hi : Array Int) (ch : List (Nat × Int)) : Array Int × Array Int :=
  ch.foldl (fun (p : Array Int × Array Int) (jv : Nat × Int) => (p.1.setIfInBounds jv.1 jv.2, p.2.setIfInBounds jv.1 jv.2)) (lo, hi)

end Bound
