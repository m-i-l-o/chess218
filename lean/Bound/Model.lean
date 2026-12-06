/-!
# The bound model: variables, rules and the weighted-sum argument

Variables are numbered (matching `minimal.py`):
* `pc s k  = s*6 + k`        a White piece of kind `k` stands on square `s`
                              (k: 0 king, 1 queen, 2 rook, 3 bishop, 4 knight, 5 pawn)
* `mv s t  = 384 + s*64 + t` a White king/queen/rook/bishop/knight move from `s` to `t`
* `pm s j  = 4480 + s*4 + j` pawn-move slot `j` of a pawn on `s`
                              (0 push, 1 double push, 2 capture left, 3 capture right)
* `promo i = 4736 + i`       promotions used for queens, rooks, knights,
                              light-square bishops, dark-square bishops

A rule is a linear inequality `Σ a·x ≤ rhs`. The objective counts White's
moves: one per `mv` variable, and per pawn slot its number of moves (4 on the
7th rank, because of the four promotion choices).
-/

namespace Bound

/-- Squares are 0..63 (a1 = 0, b1 = 1, …, h8 = 63). -/
def fileOf (s : Nat) : Int := (s % 8 : Nat)
def rankOf (s : Nat) : Int := (s / 8 : Nat)

def vPc (s k : Nat) : Nat := s * 6 + k
def vMv (s t : Nat) : Nat := 384 + s * 64 + t
def vPm (s j : Nat) : Nat := 4480 + s * 4 + j
def vPromo (i : Nat) : Nat := 4736 + i
def numVars : Nat := 4741

/-- Kinds that move from `s` to `t` on an empty board
    (0 king, 1 queen, 2 rook, 3 bishop, 4 knight). -/
def kindsFor (s t : Nat) : List Nat :=
  let dx := fileOf t - fileOf s
  let dy := rankOf t - rankOf s
  if s = t then [] else
  (if max dx.natAbs dy.natAbs = 1 then [0] else []) ++
  (if dx = 0 ∨ dy = 0 then [1, 2] else if dx.natAbs = dy.natAbs then [1, 3] else []) ++
  (if (dx.natAbs = 1 ∧ dy.natAbs = 2) ∨ (dx.natAbs = 2 ∧ dy.natAbs = 1) then [4] else [])

def dist (s t : Nat) : Nat := max (fileOf t - fileOf s).natAbs (rankOf t - rankOf s).natAbs

/-- The square one step back from `t` towards `s` (for squares on a common line). -/
def prevSq (s t : Nat) : Nat :=
  let dx := (fileOf t - fileOf s).sign
  let dy := (rankOf t - rankOf s).sign
  (t : Int) - (dy * 8 + dx) |>.toNat

def dirs : List (Int × Int) :=
  [(1,0), (-1,0), (0,1), (0,-1), (1,1), (1,-1), (-1,1), (-1,-1)]

/-- The squares from `t` outward in direction `d` (nearest first). -/
def ray (t : Nat) (d : Int × Int) : List Nat :=
  (List.range 7).filterMap fun (k : Nat) =>
    let x := fileOf t + d.1 * ((k : Int) + 1)
    let y := rankOf t + d.2 * ((k : Int) + 1)
    if 0 ≤ x ∧ x < 8 ∧ 0 ≤ y ∧ y < 8 then some (y * 8 + x).toNat else none

def isLight (s : Nat) : Bool := (s % 8 + s / 8) % 2 == 1

/-- Number of moves pawn slot `j` stands for on square `s` (0 = no such slot). -/
def pmW (s j : Nat) : Int :=
  let y := s / 8
  let x := s % 8
  if y < 1 ∨ y > 6 then 0 else
  let w : Int := if y = 6 then 4 else 1
  match j with
  | 0 => w
  | 1 => if y = 1 then 1 else 0
  | 2 => if x > 0 then w else 0
  | 3 => if x < 7 then w else 0
  | _ => 0

def squares : List Nat := List.range 64

/-- The rule families the certificate uses. -/
inductive Rule where
  | oneKing | matQ | matN | matBl | matBd | matSum | units
  | needPiece (s t : Nat)
  | needPawn (s j : Nat)
  | prefix (s t : Nat)
  | dirW (t d : Nat)
  | upper (v : Nat)
  | nonneg (v : Nat)
  deriving Repr

/-- Each rule as `(terms, rhs)`, meaning `Σ a·x ≤ rhs`. -/
def Rule.terms : Rule → List (Nat × Int)
  | .oneKing => squares.map fun s => (vPc s 0, 1)
  | .matQ => (squares.map fun s => (vPc s 1, 1)) ++ [(vPromo 0, -1)]
  | .matN => (squares.map fun s => (vPc s 4, 1)) ++ [(vPromo 2, -1)]
  | .matBl => ((squares.filter isLight).map fun s => (vPc s 3, 1)) ++ [(vPromo 3, -1)]
  | .matBd => ((squares.filter (!isLight ·)).map fun s => (vPc s 3, 1)) ++ [(vPromo 4, -1)]
  | .matSum => ((List.range 5).map fun i => (vPromo i, 1)) ++ (squares.map fun s => (vPc s 5, 1))
  | .units => squares.flatMap fun s => (List.range 6).map fun k => (vPc s k, 1)
  | .needPiece s t => (vMv s t, 1) :: (kindsFor s t).map fun k => (vPc s k, -1)
  | .needPawn s j => [(vPm s j, 1), (vPc s 5, -1)]
  | .prefix s t => [(vMv s t, 1), (vMv s (prevSq s t), -1)]
  | .dirW t d => ((ray t (dirs.getD d (0,0))).map fun s => (vMv s t, 1)) ++
                 (List.range 6).map fun k => (vPc t k, 1)
  | .upper v => [(v, 1)]
  | .nonneg v => [(v, -1)]

def Rule.rhs : Rule → Int
  | .oneKing => 1 | .matQ => 1 | .matN => 2 | .matBl => 1 | .matBd => 1
  | .matSum => 8 | .units => 16
  | .needPiece _ _ => 0 | .needPawn _ _ => 0 | .prefix _ _ => 0 | .dirW _ _ => 1
  | .upper v => if v ≥ 4736 then 8 else 1
  | .nonneg _ => 0

/-- The objective: White's move count in terms of the variables. -/
def objective : List (Nat × Int) :=
  (squares.flatMap fun s => (squares.filter fun t => !(kindsFor s t).isEmpty).map fun t => (vMv s t, 1)) ++
  (squares.flatMap fun s => ((List.range 4).filter fun j => pmW s j ≠ 0).map fun j => (vPm s j, pmW s j))

/-! ## Linear forms -/

def eval (x : Nat → Int) : List (Nat × Int) → Int
  | [] => 0
  | (i, a) :: F => a * x i + eval x F

def coef : List (Nat × Int) → Nat → Int
  | [], _ => 0
  | (j, a) :: F, i => (if j = i then a else 0) + coef F i

def sumTo (g : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumTo g n + g n

theorem sumTo_add (g h : Nat → Int) (n : Nat) :
    sumTo (fun i => g i + h i) n = sumTo g n + sumTo h n := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => simp only [sumTo, ih]; omega

theorem sumTo_single (j : Nat) (c : Int) (n : Nat) (hj : j < n) :
    sumTo (fun i => (if j = i then c else 0)) n = c := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sumTo]
    by_cases h : j = n
    · subst h
      have : sumTo (fun i => if j = i then c else 0) j = 0 := by
        clear ih hj
        have key : ∀ m, m ≤ j → sumTo (fun i => if j = i then c else 0) m = 0 := by
          intro m hm
          induction m with
          | zero => rfl
          | succ m ih2 =>
            simp only [sumTo]
            rw [ih2 (by omega)]
            have : j ≠ m := by omega
            simp [this]
        exact key j (Nat.le_refl j)
      simp [this]
    · rw [ih (by omega)]; simp [h]

theorem eval_eq_sum (x : Nat → Int) (F : List (Nat × Int)) (n : Nat)
    (h : ∀ p ∈ F, p.1 < n) :
    eval x F = sumTo (fun i => coef F i * x i) n := by
  induction F with
  | nil =>
    simp only [eval, coef]
    induction n with
    | zero => rfl
    | succ n ih => simp only [sumTo]; rw [← ih (fun p hp => by simp at hp)]; simp
  | cons p F ih =>
    obtain ⟨j, a⟩ := p
    have hj : j < n := h (j, a) (by simp)
    have hF : ∀ q ∈ F, q.1 < n := fun q hq => h q (by simp [hq])
    simp only [eval, coef]
    rw [ih hF]
    have e : (fun i => ((if j = i then a else 0) + coef F i) * x i) =
        (fun i => (if j = i then a * x j else 0) + coef F i * x i) := by
      funext i; by_cases hji : j = i
      · subst hji; simp [Int.add_mul]
      · simp [hji]
    rw [e, sumTo_add, sumTo_single j _ n hj]

/-! ## Weighted sums of rules -/

def combo (C : List (Rule × Nat)) : List (Nat × Int) :=
  C.flatMap fun rw => rw.1.terms.map fun p => (p.1, (rw.2 : Int) * p.2)

def wRhs (C : List (Rule × Nat)) : Int :=
  C.foldr (fun rw acc => (rw.2 : Int) * rw.1.rhs + acc) 0

theorem eval_append (x : Nat → Int) (F G : List (Nat × Int)) :
    eval x (F ++ G) = eval x F + eval x G := by
  induction F with
  | nil => simp [eval]
  | cons p F ih => obtain ⟨i, a⟩ := p; simp only [List.cons_append, eval, ih]; omega

theorem eval_scale (x : Nat → Int) (w : Int) (F : List (Nat × Int)) :
    eval x (F.map fun p => (p.1, w * p.2)) = w * eval x F := by
  induction F with
  | nil => simp [eval]
  | cons p F ih =>
    obtain ⟨i, a⟩ := p
    simp only [List.map_cons, eval, ih, Int.mul_add, Int.mul_assoc]

/-- If every rule holds for `x`, the weighted sum of left sides is at most the
    weighted sum of right sides (weights are nonnegative). -/
theorem combo_le (x : Nat → Int) (C : List (Rule × Nat))
    (h : ∀ rw ∈ C, eval x rw.1.terms ≤ rw.1.rhs) :
    eval x (combo C) ≤ wRhs C := by
  induction C with
  | nil => simp [combo, wRhs, eval]
  | cons rw C ih =>
    have h1 := h rw (by simp)
    have hC : ∀ q ∈ C, eval x q.1.terms ≤ q.1.rhs := fun q hq => h q (by simp [hq])
    simp only [combo, List.flatMap_cons, wRhs, List.foldr_cons] at ih ⊢
    rw [eval_append, eval_scale]
    have := ih hC
    have hw : (0 : Int) ≤ rw.2 := Int.natCast_nonneg _
    have := Int.mul_le_mul_of_nonneg_left h1 hw
    omega

/-- The certificate check, as a single computation. -/
def certOk (C : List (Rule × Nat)) (k : Nat) (B : Int) : Bool :=
  (combo C).all (fun p => decide (p.1 < numVars)) &&
  objective.all (fun p => decide (p.1 < numVars)) &&
  (List.range numVars).all (fun i => coef (combo C) i == (k : Int) * coef objective i) &&
  wRhs C == B

theorem sumTo_congr (g h : Nat → Int) (n : Nat) (e : ∀ i < n, g i = h i) :
    sumTo g n = sumTo h n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumTo]; rw [ih (fun i hi => e i (by omega)), e n (by omega)]

theorem sumTo_mul (k : Int) (g : Nat → Int) (n : Nat) :
    sumTo (fun i => k * g i) n = k * sumTo g n := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => simp only [sumTo, ih, Int.mul_add]

/-- **The weighted-sum argument.** If the check passes and every rule in the
    certificate holds for `x`, then `k · objective(x) ≤ B`. -/
theorem bound_of_certOk (C : List (Rule × Nat)) (k : Nat) (B : Int)
    (hok : certOk C k B = true) (x : Nat → Int)
    (h : ∀ rw ∈ C, eval x rw.1.terms ≤ rw.1.rhs) :
    (k : Int) * eval x objective ≤ B := by
  simp only [certOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    beq_iff_eq, List.mem_range] at hok
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hok
  have e1 := eval_eq_sum x (combo C) numVars h1
  have e2 := eval_eq_sum x objective numVars h2
  have e3 : sumTo (fun i => coef (combo C) i * x i) numVars =
      sumTo (fun i => (k : Int) * (coef objective i * x i)) numVars :=
    sumTo_congr _ _ _ (fun i hi => by rw [h3 i hi, Int.mul_assoc])
  rw [sumTo_mul] at e3
  have := combo_le x C h
  rw [e2, ← e3, ← e1, ← h4]
  exact this

end Bound
