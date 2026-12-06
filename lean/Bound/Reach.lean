import Bound.Gen
import Bound.Examples
/-!
# Every reachable position is admissible

White's material can only shrink (captures), turn a pawn into another piece
(promotion), or move around; bishops keep their square colour and White pawns
never step back to the first rank. So the four admissibility conditions hold
at the start and survive every legal move.
-/
namespace Bound
open Chess

def wKind (k : Nat) : Wt := fun _ o =>
  match o with
  | some pc => if pc.color = .white ∧ kidx pc.kind = k then 1 else 0
  | none => 0
def wLight (b : Bool) : Wt := fun s o => if isLight s = b then wKind 3 s o else 0
def wTot : Wt := fun _ o =>
  match o with
  | some pc => if pc.color = .white then 1 else 0
  | none => 0
def wR1 : Wt := fun s o => if s < 8 ∧ o = some ⟨.white, .pawn⟩ then 1 else 0

theorem wKind_ok (k : Nat) : WtOk (wKind k) :=
  ⟨fun s o => by unfold wKind; split <;> (try split) <;> omega, fun s => rfl⟩
theorem wLight_ok (b : Bool) : WtOk (wLight b) :=
  ⟨fun s o => by unfold wLight; split; exact (wKind_ok 3).nonneg s o; omega, fun s => by simp [wLight, wKind]⟩
theorem wTot_ok : WtOk wTot :=
  ⟨fun s o => by unfold wTot; split <;> (try split) <;> omega, fun s => rfl⟩
theorem wR1_ok : WtOk wR1 :=
  ⟨fun s o => by unfold wR1; split <;> omega, fun s => by simp [wR1]⟩

/-- A weight that gives a rook the same value on every square. -/
def RookUniform (w : Wt) : Prop := ∀ s s' c, w s (some ⟨c, .rook⟩) = w s' (some ⟨c, .rook⟩)

theorem castleT_zero {p : Position} {m : Move} {pc : Piece} (G : GenFacts p m pc) (w : Wt)
    (hu : RookUniform w) : castleT p m pc w = 0 := by
  unfold castleT
  split
  · rename_i hc
    obtain ⟨h3, hr⟩ := G.castle1 hc
    rw [hr, if_pos (by omega), if_pos h3, hu (m.src + 1) (m.src + 3)]; omega
  · split
    · rename_i _ hc
      obtain ⟨h4, hr⟩ := G.castle2 hc
      have := G.src_lt
      rw [hr, if_pos (by omega), if_pos (by omega), hu (m.src - 1) (m.src - 4)]; omega
    · rfl

theorem play_le {p : Position} {m : Move} {pc : Piece} (G : GenFacts p m pc) (w : Wt) (hw : WtOk w)
    (hu : RookUniform w) :
    cntB (p.play m).board w ≤ cntB p.board w - w m.src (some pc) +
      (if m.dst < 64 then w m.dst (some (placedOf pc m)) else 0) := by
  have := play_cnt p m pc G.at_src G.src_lt (fun hc => (G.castle2 hc).1) w hw
  rw [castleT_zero G w hu] at this
  omega

def matPot (b : List (Option Piece)) : Int :=
  max (cntB b (wKind 1) - 1) 0 + max (cntB b (wKind 2) - 2) 0 + max (cntB b (wKind 4) - 2) 0 +
  max (cntB b (wLight true) - 1) 0 + max (cntB b (wLight false) - 1) 0 + cntB b (wKind 5)

structure Inv (b : List (Option Piece)) : Prop where
  king : cntB b (wKind 0) ≤ 1
  mat : matPot b ≤ 8
  tot : cntB b wTot ≤ 16
  r1 : cntB b wR1 ≤ 0

theorem isLight_eq {a b : Nat} (h : (a % 8 + a / 8) % 2 = (b % 8 + b / 8) % 2) : isLight a = isLight b := by
  unfold isLight; rw [h]

theorem nonincr {x y a b : Int} {c : Prop} [Decidable c] (h : x ≤ y - a + (if c then b else 0))
    (hb : b ≤ a) (hb0 : 0 ≤ b) : x ≤ y := by
  split at h <;> omega

theorem wLight_same {p : Position} {m : Move} {pc : Piece} (G : GenFacts p m pc) (b : Bool) :
    wLight b m.dst (some pc) = wLight b m.src (some pc) := by
  unfold wLight
  by_cases hb : pc.kind = .bishop
  · rw [isLight_eq (G.bishop hb)]; rfl
  · have : wKind 3 m.dst (some pc) = 0 := by
      rcases pc with ⟨c, k⟩; simp only at hb; cases k <;> simp_all [wKind, kidx]
    have h2 : wKind 3 m.src (some pc) = 0 := this
    simp [this, h2]

theorem wR1_dst {p : Position} {m : Move} {pc : Piece} (G : GenFacts p m pc) :
    wR1 m.dst (some pc) = 0 := by
  unfold wR1
  rw [if_neg]
  rintro ⟨h8, hpc⟩
  simp only [Option.some.injEq] at hpc
  subst hpc
  have := G.pawn_up rfl rfl
  omega

theorem black_zero (k : Kind) (s : Nat) :
    (∀ j, wKind j s (some ⟨.black, k⟩) = 0) ∧ (∀ b, wLight b s (some ⟨.black, k⟩) = 0) ∧
    wTot s (some ⟨.black, k⟩) = 0 ∧ wR1 s (some ⟨.black, k⟩) = 0 := by
  refine ⟨fun j => by simp [wKind], fun b => by simp [wLight, wKind], by simp [wTot], by simp [wR1]⟩

set_option maxHeartbeats 2000000 in
/-- One legal (indeed pseudo-legal) move keeps the invariant. -/
theorem inv_step (p : Position) (m : Move) (h : m ∈ pseudoMoves p) (hI : Inv p.board) :
    Inv (p.play m).board := by
  obtain ⟨pc, G⟩ := gen_facts h
  have hK := play_le G (wKind 0) (wKind_ok 0) (fun _ _ _ => rfl)
  have hQ := play_le G (wKind 1) (wKind_ok 1) (fun _ _ _ => rfl)
  have hR := play_le G (wKind 2) (wKind_ok 2) (fun _ _ _ => rfl)
  have hN := play_le G (wKind 4) (wKind_ok 4) (fun _ _ _ => rfl)
  have hP := play_le G (wKind 5) (wKind_ok 5) (fun _ _ _ => rfl)
  have hL := play_le G (wLight true) (wLight_ok true) (fun _ _ _ => by simp [wLight, wKind, kidx])
  have hD := play_le G (wLight false) (wLight_ok false) (fun _ _ _ => by simp [wLight, wKind, kidx])
  have hT := play_le G wTot wTot_ok (fun _ _ _ => rfl)
  have h1 := play_le G wR1 wR1_ok (fun _ _ _ => by simp [wR1])
  obtain ⟨iK, iM, iT, iR⟩ := hI
  unfold matPot at iM
  rcases hpro : m.promo with _ | k
  · -- no promotion: every count stays the same or drops
    have hpl : placedOf pc m = pc := by simp [placedOf, hpro]
    rw [hpl] at hK hQ hR hN hP hL hD hT h1
    have cK := nonincr hK (Int.le_refl _) ((wKind_ok 0).nonneg _ _)
    have cQ := nonincr hQ (Int.le_refl _) ((wKind_ok 1).nonneg _ _)
    have cR := nonincr hR (Int.le_refl _) ((wKind_ok 2).nonneg _ _)
    have cN := nonincr hN (Int.le_refl _) ((wKind_ok 4).nonneg _ _)
    have cP := nonincr hP (Int.le_refl _) ((wKind_ok 5).nonneg _ _)
    have cL := nonincr hL (Int.le_of_eq (wLight_same G true)) ((wLight_ok true).nonneg _ _)
    have cD := nonincr hD (Int.le_of_eq (wLight_same G false)) ((wLight_ok false).nonneg _ _)
    have cT := nonincr hT (Int.le_refl _) (wTot_ok.nonneg _ _)
    have c1 := nonincr h1 (by rw [wR1_dst G]; exact wR1_ok.nonneg _ _) (by rw [wR1_dst G]; omega)
    exact ⟨by omega, by unfold matPot; omega, by omega, by omega⟩
  · -- promotion: the mover is a pawn
    have hpawn : pc.kind = .pawn := by
      refine Decidable.byContradiction fun hn => ?_
      have := G.promo_np hn; rw [hpro] at this; cases this
    rcases pc with ⟨c, kk⟩
    simp only at hpawn; subst hpawn
    have hpl : placedOf ⟨c, .pawn⟩ m = ⟨c, k⟩ := by simp [placedOf, hpro]
    rw [hpl] at hK hQ hR hN hP hL hD hT h1
    cases c with
    | black =>
      obtain ⟨z1, z2, z3, z4⟩ := black_zero k m.dst
      obtain ⟨y1, y2, y3, y4⟩ := black_zero .pawn m.src
      rw [z1, y1] at hK hQ hR hN hP
      rw [z2, y2] at hL hD
      rw [z3, y3] at hT
      rw [z4, y4] at h1
      simp only [ite_self] at hK hQ hR hN hP hL hD hT h1
      exact ⟨by omega, by unfold matPot; omega, by omega, by omega⟩
    | white =>
      have hd := G.pawn_dst rfl rfl
      have hok := G.promo_ok rfl
      rw [hpro] at hok
      simp only [reduceCtorEq, Option.some.injEq, false_or] at hok
      have hr1 : wR1 m.dst (some ⟨.white, k⟩) = 0 := by
        rcases hok with rfl | rfl | rfl | rfl <;> simp [wR1]
      have hr0 := wR1_ok.nonneg m.src (some ⟨.white, .pawn⟩)
      rw [hr1] at h1
      simp only [hd, ite_true] at hK hQ hR hN hP hL hD hT h1
      have hT' : cntB (p.play m).board wTot ≤ cntB p.board wTot := by simp [wTot] at hT; omega
      have h1' : cntB (p.play m).board wR1 ≤ cntB p.board wR1 := by omega
      rcases hok with rfl | rfl | rfl | rfl <;>
        simp [wKind, wLight, kidx] at hK hQ hR hN hP hL hD <;>
        exact ⟨by omega, by
          unfold matPot
          first
          | omega
          | (cases hl : isLight m.dst <;> simp [hl] at hL hD <;> omega), by omega, by omega⟩

/-! ## From the invariant to admissibility -/

theorem lsum_filter_if (L : List Nat) (q : Nat → Bool) (g : Nat → Int) :
    lsum (L.filter q) g = lsum L (fun s => if q s then g s else 0) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.filter_cons]
    cases h : q a <;> simp [h, lsum_cons, ih]

theorem lsum_zero_of {L : List Nat} {g : Nat → Int} (h0 : ∀ a ∈ L, 0 ≤ g a) (hs : lsum L g ≤ 0) :
    ∀ a ∈ L, g a = 0 := by
  induction L with
  | nil => simp
  | cons b L ih =>
    simp only [lsum_cons] at hs
    have hb := h0 b (by simp)
    have hL := lsum_nonneg (L := L) (g := g) (fun c hc => h0 c (by simp [hc]))
    intro a ha
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · omega
    · exact ih (fun c hc => h0 c (by simp [hc])) (by omega) a ha

theorem admissible_of_inv (p : Position) (hI : Inv p.board) : Admissible p := by
  obtain ⟨iK, iM, iT, iR⟩ := hI
  have eK : ∀ k, nK p k = cntB p.board (wKind k) := fun k => rfl
  have eL : nBl p = cntB p.board (wLight true) := by
    unfold nBl cntB; rw [lsum_filter_if]
    apply lsum_congr; intro s _
    simp only [wLight]; rfl
  have eD : nBd p = cntB p.board (wLight false) := by
    unfold nBd cntB; rw [lsum_filter_if]
    apply lsum_congr; intro s _
    simp only [wLight]
    cases isLight s <;> rfl
  have eT : lsum squares (fun s => lsum (List.range 6) (pcVal p s)) = cntB p.board wTot := by
    unfold cntB
    apply lsum_congr; intro s _
    rw [pc_sum]
    have h' : p.board.getD s none = p.at s := rfl
    rw [h']
    rcases hq : p.at s with _ | ⟨c, k⟩
    · simp [isWhite, wTot, hq]
    · cases c <;> simp [isWhite, wTot, hq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [eK]; exact iK
  · unfold matPot at iM
    simp only [promoVal]
    rw [eK, eK, eK, eK, eL, eD]; exact iM
  · rw [eT]; exact iT
  · intro s hs hpw
    have hz := lsum_zero_of (fun a _ => wR1_ok.nonneg a _) iR s (mem_squares.2 (by omega))
    have : p.board.getD s none = some ⟨.white, .pawn⟩ := hpw
    simp [wR1, hs] at hz
    rw [List.getD_eq_getElem?_getD] at this
    exact hz this

/-- **Every reachable position is admissible.** -/
theorem reachable_admissible {g : Game} (h : Reachable g) : Admissible g.pos := by
  apply admissible_of_inv
  induction h with
  | start =>
    constructor <;> decide +kernel
  | step _ _ hm ih =>
    exact inv_step _ _ (List.mem_filter.1 hm).1 ih

/-- **Main theorem, unconditional.** In every position reachable in a real game,
    with White to move, White has at most 250 legal moves. -/
theorem reachable_white_le_250 {g : Game} (h : Reachable g) (hw : g.pos.turn = .white) :
    (legalMoves g.pos).length ≤ 250 :=
  white_moves_le_250 g.pos (reachable_admissible h) hw

end Bound
