import Bound.Geometry
/-!
# Reading the model's variables off a real position

For a position `p` (White to move), each variable gets its real value:
`pc s k` is 1 when a White piece of kind `k` stands on `s`, `mv s t` is 1 when
the White king/queen/rook/bishop/knight on `s` can move to `t`, every pawn slot
of a square holding a White pawn is 1, and the promotion counters are the
smallest numbers of promotions that explain White's material.
-/
namespace Bound
open Chess

def kidx : Kind → Nat
  | .king => 0 | .queen => 1 | .rook => 2 | .bishop => 3 | .knight => 4 | .pawn => 5

def isWhite (p : Position) (t : Nat) : Bool :=
  match p.at t with
  | some q => q.color == .white
  | none => false

/-- The squares a (non-pawn) piece reaches, exactly as `pieceMoves` computes them. -/
def tgts (p : Position) (s : Nat) (pc : Piece) : List Nat :=
  match pc.kind with
  | .knight => jumps s knightOffs
  | .king => jumps s kingOffs
  | .bishop => slides p s bishopDirs
  | .rook => slides p s rookDirs
  | .queen => slides p s (rookDirs ++ bishopDirs)
  | .pawn => []

def mvOk (p : Position) (s t : Nat) : Bool :=
  match p.at s with
  | some pc => pc.color == .white && pc.kind != .pawn && (tgts p s pc).contains t && !isWhite p t
  | none => false

def pcVal (p : Position) (s k : Nat) : Int :=
  match p.at s with
  | some pc => if pc.color = .white ∧ kidx pc.kind = k then 1 else 0
  | none => 0

def mvVal (p : Position) (s t : Nat) : Int := if mvOk p s t then 1 else 0

def lsum (L : List Nat) (g : Nat → Int) : Int := L.foldr (fun a acc => g a + acc) 0

/-- Number of White pieces of kind `k` (0 king … 5 pawn). -/
def nK (p : Position) (k : Nat) : Int := lsum squares fun s => pcVal p s k
def nBl (p : Position) : Int := lsum (squares.filter isLight) fun s => pcVal p s 3
def nBd (p : Position) : Int := lsum (squares.filter (!isLight ·)) fun s => pcVal p s 3

def promoVal (p : Position) : Nat → Int
  | 0 => max (nK p 1 - 1) 0
  | 1 => max (nK p 2 - 2) 0
  | 2 => max (nK p 4 - 2) 0
  | 3 => max (nBl p - 1) 0
  | 4 => max (nBd p - 1) 0
  | _ => 0

def xv (p : Position) (i : Nat) : Int :=
  if i < 384 then pcVal p (i / 6) (i % 6)
  else if i < 4480 then mvVal p ((i - 384) / 64) ((i - 384) % 64)
  else if i < 4736 then pcVal p ((i - 4480) / 4) 5
  else if i < 4741 then promoVal p (i - 4736)
  else 0

/-- **Admissible positions**: White's material is consistent with the rules
    of chess (every reachable position satisfies this):
    at most one White king, promotions + pawns at most 8, at most 16 White
    pieces, and no White pawn on the first rank. -/
structure Admissible (p : Position) : Prop where
  oneKing : nK p 0 ≤ 1
  material : promoVal p 0 + promoVal p 1 + promoVal p 2 + promoVal p 3 + promoVal p 4 + nK p 5 ≤ 8
  units : lsum squares (fun s => lsum (List.range 6) (pcVal p s)) ≤ 16
  noBackPawn : ∀ s, s < 8 → p.at s ≠ some ⟨.white, .pawn⟩

/-! ## Basic facts -/

theorem pcVal_nonneg (p : Position) (s k : Nat) : 0 ≤ pcVal p s k := by
  unfold pcVal; split
  · split <;> omega
  · omega

theorem pcVal_le_one (p : Position) (s k : Nat) : pcVal p s k ≤ 1 := by
  unfold pcVal; split
  · split <;> omega
  · omega

theorem mvVal_nonneg (p : Position) (s t : Nat) : 0 ≤ mvVal p s t := by
  unfold mvVal; split <;> omega

theorem mvVal_le_one (p : Position) (s t : Nat) : mvVal p s t ≤ 1 := by
  unfold mvVal; split <;> omega

theorem promoVal_nonneg (p : Position) (i : Nat) : 0 ≤ promoVal p i := by
  unfold promoVal; split <;> omega

theorem xv_nonneg (p : Position) (i : Nat) : 0 ≤ xv p i := by
  unfold xv
  split
  · exact pcVal_nonneg _ _ _
  split
  · exact mvVal_nonneg _ _ _
  split
  · exact pcVal_nonneg _ _ _
  split
  · exact promoVal_nonneg _ _
  · omega

theorem xv_pc (p : Position) {s k : Nat} (hs : s < 64) (hk : k < 6) :
    xv p (vPc s k) = pcVal p s k := by
  unfold xv vPc
  have h1 : s * 6 + k < 384 := by omega
  have h2 : (s * 6 + k) / 6 = s := by omega
  have h3 : (s * 6 + k) % 6 = k := by omega
  simp [h1, h2, h3]

theorem xv_mv (p : Position) {s t : Nat} (hs : s < 64) (ht : t < 64) :
    xv p (vMv s t) = mvVal p s t := by
  unfold xv vMv
  have h0 : ¬ (384 + s * 64 + t < 384) := by omega
  have h1 : 384 + s * 64 + t < 4480 := by omega
  have h2 : (384 + s * 64 + t - 384) / 64 = s := by omega
  have h3 : (384 + s * 64 + t - 384) % 64 = t := by omega
  simp [h0, h1, h2, h3]

theorem xv_pm (p : Position) {s j : Nat} (hs : s < 64) (hj : j < 4) :
    xv p (vPm s j) = pcVal p s 5 := by
  unfold xv vPm
  have h0 : ¬ (4480 + s * 4 + j < 384) := by omega
  have h1 : ¬ (4480 + s * 4 + j < 4480) := by omega
  have h2 : 4480 + s * 4 + j < 4736 := by omega
  have h3 : (4480 + s * 4 + j - 4480) / 4 = s := by omega
  simp [h0, h1, h2, h3]

theorem xv_promo (p : Position) {i : Nat} (hi : i < 5) :
    xv p (vPromo i) = promoVal p i := by
  unfold xv vPromo
  have h0 : ¬ (4736 + i < 384) := by omega
  have h1 : ¬ (4736 + i < 4480) := by omega
  have h2 : ¬ (4736 + i < 4736) := by omega
  have h3 : 4736 + i < 4741 := by omega
  have h4 : 4736 + i - 4736 = i := by omega
  simp [h0, h1, h2, h3, h4]

/-! ## Sums -/

theorem lsum_cons (a : Nat) (L : List Nat) (g : Nat → Int) : lsum (a :: L) g = g a + lsum L g := rfl

theorem lsum_append (L M : List Nat) (g : Nat → Int) : lsum (L ++ M) g = lsum L g + lsum M g := by
  induction L with
  | nil => simp [lsum]
  | cons a L ih => simp only [List.cons_append, lsum_cons, ih]; omega

theorem lsum_congr {L : List Nat} {g h : Nat → Int} (e : ∀ a ∈ L, g a = h a) : lsum L g = lsum L h := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [lsum_cons]
    rw [e a (by simp), ih (fun b hb => e b (by simp [hb]))]

theorem lsum_nonneg {L : List Nat} {g : Nat → Int} (h : ∀ a ∈ L, 0 ≤ g a) : 0 ≤ lsum L g := by
  induction L with
  | nil => simp [lsum]
  | cons a L ih =>
    simp only [lsum_cons]
    have := h a (by simp); have := ih (fun b hb => h b (by simp [hb])); omega

theorem lsum_ge_mem {L : List Nat} {g : Nat → Int} {a : Nat} (ha : a ∈ L) (h : ∀ b ∈ L, 0 ≤ g b) :
    g a ≤ lsum L g := by
  induction L with
  | nil => simp at ha
  | cons b L ih =>
    simp only [lsum_cons]
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · have := lsum_nonneg (L := L) (g := g) (fun c hc => h c (by simp [hc])); omega
    · have := ih ha (fun c hc => h c (by simp [hc])); have := h b (by simp); omega

theorem eval_map (x : Nat → Int) (L : List Nat) (g : Nat → Nat) (c : Nat → Int) :
    eval x (L.map fun a => (g a, c a)) = lsum L fun a => c a * x (g a) := by
  induction L with
  | nil => simp [eval, lsum]
  | cons a L ih => simp only [List.map_cons, eval, ih, lsum_cons]

theorem eval_flatMap (x : Nat → Int) (L : List Nat) (F : Nat → List (Nat × Int)) :
    eval x (L.flatMap F) = lsum L fun a => eval x (F a) := by
  induction L with
  | nil => simp [eval, lsum]
  | cons a L ih => simp only [List.flatMap_cons, eval_append, ih, lsum_cons]

theorem mem_squares {s : Nat} : s ∈ squares ↔ s < 64 := by simp [squares]

end Bound
