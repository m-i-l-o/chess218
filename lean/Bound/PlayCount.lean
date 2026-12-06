import Bound.Count
/-!
# How counts of pieces change when a move is played

A *weight* gives each square-and-contents a nonnegative number (zero for an
empty square). Its count over the board can only change where `play` writes:
the moving piece leaves its square, the placed piece arrives, en passant
empties a square, and castling moves the rook.
-/
namespace Bound
open Chess

abbrev Wt := Nat → Option Piece → Int

def cntB (b : List (Option Piece)) (w : Wt) : Int := lsum squares fun s => w s (b.getD s none)

structure WtOk (w : Wt) : Prop where
  nonneg : ∀ s o, 0 ≤ w s o
  none0 : ∀ s, w s none = 0

theorem getD_set' {α} (b : List (Option α)) (i s : Nat) (v : Option α) :
    (b.set i v).getD s none = if s = i ∧ i < b.length then v else b.getD s none := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h1 : i = s
  · subst h1
    by_cases h2 : i < b.length
    · simp [h2]
    · simp [h2]
  · have : ¬ (s = i ∧ i < b.length) := fun h => h1 h.1.symm
    simp [h1, this]

theorem lt_of_getD_some {α} {b : List (Option α)} {s : Nat} {x : α}
    (h : b.getD s none = some x) : s < b.length := by
  rw [List.getD_eq_getElem?_getD] at h
  by_cases hs : s < b.length
  · exact hs
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hs)] at h; simp at h

theorem lsum_point (L : List Nat) (hL : L.Nodup) (f : Nat → Int) (i : Nat) (c : Int) :
    lsum L (fun s => f s + if s = i then c else 0) = lsum L f + if i ∈ L then c else 0 := by
  induction L with
  | nil => simp [lsum]
  | cons a L ih =>
    have hL' := List.nodup_cons.1 hL
    simp only [lsum_cons, ih hL'.2, List.mem_cons]
    by_cases ha : a = i
    · subst ha; simp [hL'.1]; omega
    · have : (i = a) = False := propext ⟨fun h => ha h.symm, False.elim⟩
      simp [ha, this]; omega

theorem cnt_set (b : List (Option Piece)) (i : Nat) (v : Option Piece) (w : Wt) :
    cntB (b.set i v) w =
      cntB b w + (if i < 64 ∧ i < b.length then w i v - w i (b.getD i none) else 0) := by
  unfold cntB
  have e : ∀ s, w s ((b.set i v).getD s none) = w s (b.getD s none) +
      (if s = i then (if i < b.length then w i v - w i (b.getD i none) else 0) else 0) := by
    intro s
    rw [getD_set']
    by_cases h : s = i
    · subst h; by_cases hl : s < b.length <;> simp [hl] <;> omega
    · simp [h]
  rw [lsum_congr (fun s _ => e s),
    lsum_point squares List.nodup_range (fun s => w s (b.getD s none)) i _]
  by_cases h1 : i < 64 <;> by_cases h2 : i < b.length <;> simp [squares, h1, h2]

theorem cnt_remove (b : List (Option Piece)) (i : Nat) (w : Wt) (hw : WtOk w) :
    cntB (b.set i none) w ≤ cntB b w := by
  rw [cnt_set, hw.none0]
  have := hw.nonneg i (b.getD i none)
  split <;> omega

theorem cnt_add (b : List (Option Piece)) (i : Nat) (v : Option Piece) (w : Wt) (hw : WtOk w) :
    cntB (b.set i v) w ≤ cntB b w + (if i < 64 then w i v else 0) := by
  rw [cnt_set]
  have h0 := hw.nonneg i (b.getD i none)
  have h1 := hw.nonneg i v
  by_cases a : i < 64
  · rw [if_pos a]; split <;> omega
  · have : ¬ (i < 64 ∧ i < b.length) := fun h => a h.1
    rw [if_neg a, if_neg this]; omega

/-- What castling does to a count: the rook's old square loses its contents and
    the square next to the king gains them. -/
def castleT (p : Position) (m : Move) (pc : Piece) (w : Wt) : Int :=
  if (pc.kind == .king && m.dst == m.src + 2) = true then
    (if m.src + 1 < 64 then w (m.src + 1) (p.at (m.src + 3)) else 0) -
      (if m.src + 3 < 64 then w (m.src + 3) (p.at (m.src + 3)) else 0)
  else if (pc.kind == .king && m.src == m.dst + 2) = true then
    (if m.src - 1 < 64 then w (m.src - 1) (p.at (m.src - 4)) else 0) -
      (if m.src - 4 < 64 then w (m.src - 4) (p.at (m.src - 4)) else 0)
  else 0

def placedOf (pc : Piece) (m : Move) : Piece :=
  match m.promo with
  | some k => ⟨pc.color, k⟩
  | none => pc

/-- The board after a move, written with `placedOf`. -/
theorem play_board_eq (p : Position) (m : Move) (pc : Piece) (hpc : p.at m.src = some pc) :
    (p.play m).board =
      (if (pc.kind == Kind.king && m.dst == m.src + 2) = true then
        ((if (pc.kind == Kind.pawn && p.ep == some m.dst && p.at m.dst == none &&
                Chess.fileOf m.src != Chess.fileOf m.dst) = true then
            ((p.board.set m.src none).set m.dst (some (placedOf pc m))).set
              (if (pc.color == Color.white) = true then m.dst - 8 else m.dst + 8) none
          else (p.board.set m.src none).set m.dst (some (placedOf pc m))).set (m.src + 3) none).set
          (m.src + 1) (p.at (m.src + 3))
      else if (pc.kind == Kind.king && m.src == m.dst + 2) = true then
        ((if (pc.kind == Kind.pawn && p.ep == some m.dst && p.at m.dst == none &&
                Chess.fileOf m.src != Chess.fileOf m.dst) = true then
            ((p.board.set m.src none).set m.dst (some (placedOf pc m))).set
              (if (pc.color == Color.white) = true then m.dst - 8 else m.dst + 8) none
          else (p.board.set m.src none).set m.dst (some (placedOf pc m))).set (m.src - 4) none).set
          (m.src - 1) (p.at (m.src - 4))
      else
        if (pc.kind == Kind.pawn && p.ep == some m.dst && p.at m.dst == none &&
            Chess.fileOf m.src != Chess.fileOf m.dst) = true then
          ((p.board.set m.src none).set m.dst (some (placedOf pc m))).set
            (if (pc.color == Color.white) = true then m.dst - 8 else m.dst + 8) none
        else (p.board.set m.src none).set m.dst (some (placedOf pc m))) := by
  unfold Position.play
  rw [hpc]
  dsimp only
  rcases hpro : m.promo with _ | k <;> simp only [placedOf, hpro]

/-- **Counts after a move.** -/
theorem play_cnt (p : Position) (m : Move) (pc : Piece) (hpc : p.at m.src = some pc)
    (hsrc : m.src < 64) (h4 : (pc.kind == .king && m.src == m.dst + 2) = true → 4 ≤ m.src)
    (w : Wt) (hw : WtOk w) :
    cntB (p.play m).board w ≤ cntB p.board w - w m.src (some pc) +
      (if m.dst < 64 then w m.dst (some (placedOf pc m)) else 0) + castleT p m pc w := by
  have hlen : m.src < p.board.length := lt_of_getD_some hpc
  -- the board after lifting the piece and putting it down
  have hb1 : cntB ((p.board.set m.src none).set m.dst (some (placedOf pc m))) w ≤
      cntB p.board w - w m.src (some pc) + (if m.dst < 64 then w m.dst (some (placedOf pc m)) else 0) := by
    have a1 := cnt_add (p.board.set m.src none) m.dst (some (placedOf pc m)) w hw
    have a2 := cnt_set p.board m.src none w
    have hp : p.board.getD m.src none = some pc := hpc
    rw [hw.none0, hp] at a2
    simp only [hsrc, hlen, and_self, ite_true] at a2
    omega
  rw [play_board_eq p m pc hpc]
  unfold castleT
  by_cases hc1 : (pc.kind == .king && m.dst == m.src + 2) = true
  · -- king-side castling: no en passant (the mover is a king)
    have hk : pc.kind = .king := by simp at hc1; exact hc1.1
    have hd : m.dst = m.src + 2 := by simp at hc1; exact hc1.2
    have hep : (pc.kind == Kind.pawn && p.ep == some m.dst && p.at m.dst == none &&
        Chess.fileOf m.src != Chess.fileOf m.dst) = false := by simp [hk]
    simp only [hc1, ite_true, hep, Bool.false_eq_true, ite_false]
    generalize hb1def : (p.board.set m.src none).set m.dst (some (placedOf pc m)) = b1 at hb1 ⊢
    have hr : b1.getD (m.src + 3) none = p.at (m.src + 3) := by
      rw [← hb1def, getD_set', getD_set']
      have hn1 : ¬ (m.src + 3 = m.dst ∧ m.dst < (p.board.set m.src none).length) := by omega
      have hn2 : ¬ (m.src + 3 = m.src ∧ m.src < p.board.length) := by omega
      rw [if_neg hn1, if_neg hn2]; rfl
    have c1 := cnt_add (b1.set (m.src + 3) none) (m.src + 1) (p.at (m.src + 3)) w hw
    have c2 := cnt_set b1 (m.src + 3) none w
    rw [hw.none0, hr] at c2
    have hz : ∀ s, (s < b1.length → False) → w s (b1.getD s none) = 0 := by
      intro s hs
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hs)]; exact hw.none0 s
    have : (if m.src + 3 < 64 ∧ m.src + 3 < b1.length then 0 - w (m.src + 3) (p.at (m.src + 3)) else 0) =
        -(if m.src + 3 < 64 then w (m.src + 3) (p.at (m.src + 3)) else 0) := by
      by_cases h1 : m.src + 3 < 64
      · by_cases h2 : m.src + 3 < b1.length
        · simp [h1, h2]
        · have := hz (m.src + 3) h2; rw [hr] at this; simp [h1, h2, this]
      · simp [h1]
    rw [this] at c2
    omega
  · simp only [hc1, Bool.false_eq_true, ite_false]
    have hrm : ∀ b : List (Option Piece), cntB (if (pc.kind == Kind.pawn && p.ep == some m.dst &&
          p.at m.dst == none && Chess.fileOf m.src != Chess.fileOf m.dst) = true then
          b.set (if (pc.color == Color.white) = true then m.dst - 8 else m.dst + 8) none else b) w ≤ cntB b w := by
      intro b; split
      · exact cnt_remove _ _ _ hw
      · exact Int.le_refl _
    by_cases hc2 : (pc.kind == .king && m.src == m.dst + 2) = true
    · have hk : pc.kind = .king := by simp at hc2; exact hc2.1
      have hd : m.src = m.dst + 2 := by simp at hc2; exact hc2.2
      have h4' := h4 hc2
      have hep : (pc.kind == Kind.pawn && p.ep == some m.dst && p.at m.dst == none &&
          Chess.fileOf m.src != Chess.fileOf m.dst) = false := by simp [hk]
      simp only [hc2, ite_true, hep, Bool.false_eq_true, ite_false]
      generalize hb1def : (p.board.set m.src none).set m.dst (some (placedOf pc m)) = b1 at hb1 ⊢
      have hr : b1.getD (m.src - 4) none = p.at (m.src - 4) := by
        rw [← hb1def, getD_set', getD_set']
        have hn1 : ¬ (m.src - 4 = m.dst ∧ m.dst < (p.board.set m.src none).length) := by omega
        have hn2 : ¬ (m.src - 4 = m.src ∧ m.src < p.board.length) := by omega
        rw [if_neg hn1, if_neg hn2]; rfl
      have c1 := cnt_add (b1.set (m.src - 4) none) (m.src - 1) (p.at (m.src - 4)) w hw
      have c2 := cnt_set b1 (m.src - 4) none w
      rw [hw.none0, hr] at c2
      have hz : ∀ s, (s < b1.length → False) → w s (b1.getD s none) = 0 := by
        intro s hs
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hs)]; exact hw.none0 s
      have : (if m.src - 4 < 64 ∧ m.src - 4 < b1.length then 0 - w (m.src - 4) (p.at (m.src - 4)) else 0) =
          -(if m.src - 4 < 64 then w (m.src - 4) (p.at (m.src - 4)) else 0) := by
        by_cases h1 : m.src - 4 < 64
        · by_cases h2 : m.src - 4 < b1.length
          · simp [h1, h2]
          · have := hz (m.src - 4) h2; rw [hr] at this; simp [h1, h2, this]
        · simp [h1]
      rw [this] at c2
      omega
    · simp only [hc2, Bool.false_eq_true, ite_false]
      have := hrm ((p.board.set m.src none).set m.dst (some (placedOf pc m)))
      omega

end Bound
