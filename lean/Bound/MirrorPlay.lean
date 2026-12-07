import Bound.BlackKing
import Bound.Mirror
/-! # Playing a move commutes with flipping the board

`mb` flips a whole board. Playing `mm m` on `mirror p` gives the flipped board of `p.play m`. -/
namespace Bound
open Chess

def mb (b : List (Option Piece)) : List (Option Piece) :=
  (List.range 64).map fun s => (b.getD (msq s) none).map mp

theorem mirror_board (p : Position) : (mirror p).board = mb p.board := rfl

theorem mb_len (b : List (Option Piece)) : (mb b).length = 64 := by simp [mb]

theorem getD_mb (b : List (Option Piece)) {s : Nat} (hs : s < 64) :
    (mb b).getD s none = (b.getD (msq s) none).map mp := by
  simp [mb, List.getD_eq_getElem?_getD, List.getElem?_range hs]

theorem ext_getD64 {l1 l2 : List (Option Piece)} (h1 : l1.length = 64) (h2 : l2.length = 64)
    (h : ∀ s, s < 64 → l1.getD s none = l2.getD s none) : l1 = l2 := by
  apply List.ext_getElem?
  intro s
  by_cases hs : s < 64
  · have := h s hs
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at this
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
    simpa using this
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

theorem mb_set {b : List (Option Piece)} (hb : b.length = 64) {i : Nat} (hi : i < 64) (v : Option Piece) :
    mb (b.set i v) = (mb b).set (msq i) (v.map mp) := by
  apply ext_getD64 (mb_len _) (by simp [mb_len])
  intro s hs
  rw [getD_mb _ hs, getD_set', getD_set', getD_mb _ hs, mb_len, hb]
  by_cases h : s = msq i
  · subst h; simp [msq_msq hi, msq_lt, hi]
  · have : ¬ (msq s = i) := fun e => h (by rw [← e, msq_msq hs])
    simp [h, this]

/-- The four castling moves. -/
theorem castle_cases {p : Position} {m : Move} (h : m ∈ castleMoves p) :
    m = ⟨4, 6, none⟩ ∨ m = ⟨4, 2, none⟩ ∨ m = ⟨60, 62, none⟩ ∨ m = ⟨60, 58, none⟩ := by
  unfold castleMoves at h
  dsimp only at h
  have hww : (Color.white == Color.white) = true := rfl
  have hbw : (Color.black == Color.white) = false := rfl
  cases hturn : p.turn <;>
    simp only [hturn, hww, hbw, ite_true, ite_false, Bool.false_eq_true] at h <;>
    rcases List.mem_append.1 h with hq | hq <;>
    (split at hq
     · simp only [List.mem_singleton] at hq; subst hq; simp
     · simp at hq)

theorem pawn_black_facts (p : Position) {s : Nat} (hs : s < 64) (hep : ∀ e, p.ep = some e → e < 64)
    {x : Move} (hx : x ∈ pawnMoves p s .black) : x.src = s ∧ x.dst < 56 := by
  have h1 : mm x ∈ pawnMoves (mirror p) (msq s) .white := by
    rw [pawn_mirror_white p (msq_lt s) hep, msq_msq hs]; exact List.mem_map_of_mem hx
  obtain ⟨-, hr, -, hlt⟩ := pawn_white _ _ _ h1
  have hsrc := pawn_black_src p s x hx
  refine ⟨hsrc, ?_⟩
  simp only [mm, Chess.rankOf, msq] at hr hlt
  subst hsrc
  omega

theorem pawn_src_dst (p : Position) {s : Nat} (hs : s < 64) (hep : ∀ e, p.ep = some e → e < 64) (c : Color)
    {x : Move} (hx : x ∈ pawnMoves p s c) : x.src = s ∧ x.dst < 64 := by
  cases c
  · obtain ⟨-, -, h1, h2⟩ := pawn_white p s x hx; exact ⟨h1, h2⟩
  · obtain ⟨h1, h2⟩ := pawn_black_facts p hs hep hx; exact ⟨h1, by omega⟩

theorem pseudo_lt {p : Position} (hep : ∀ e, p.ep = some e → e < 64) {m : Move} (hm : m ∈ pseudoMoves p) :
    m.src < 64 ∧ m.dst < 64 := by
  rcases pseudo_cases hm with ⟨s, pc, hs, -, -, (⟨-, hmv⟩ | ⟨-, hmv⟩)⟩ | hmv
  · obtain ⟨h1, h2⟩ := pawn_src_dst p hs hep _ hmv; exact ⟨h1 ▸ hs, h2⟩
  · obtain ⟨h1, -, h2⟩ := mem_pieceMoves hmv; exact ⟨h1 ▸ hs, (tgts_kind p s pc _ h2).2⟩
  · rcases castle_cases hmv with rfl | rfl | rfl | rfl <;> decide

/-- A king two squares sideways is castling. -/
theorem pseudo_king_two {p : Position} (hep : ∀ e, p.ep = some e → e < 64) {m : Move} (hm : m ∈ pseudoMoves p)
    {pc : Piece} (hpc : p.at m.src = some pc) (hk : pc.kind = .king) (h2 : m.dst = m.src + 2 ∨ m.src = m.dst + 2) :
    m = ⟨4, 6, none⟩ ∨ m = ⟨4, 2, none⟩ ∨ m = ⟨60, 62, none⟩ ∨ m = ⟨60, 58, none⟩ := by
  rcases pseudo_cases hm with ⟨s, pc', hs, hpc', -, (⟨hk', hmv⟩ | ⟨-, hmv⟩)⟩ | hmv
  · have := (pawn_src_dst p hs hep _ hmv).1; subst this
    rw [hpc] at hpc'; cases hpc'; rw [hk] at hk'; cases hk'
  · obtain ⟨h1, -, htg⟩ := mem_pieceMoves hmv; subst h1
    rw [hpc] at hpc'; cases hpc'
    rcases pc with ⟨c, kd⟩; simp only at hk; subst hk
    simp only [tgts] at htg
    have := king_not_two htg; omega
  · exact castle_cases hmv

theorem pawn_black_dst {p : Position} (hep : ∀ e, p.ep = some e → e < 64) {m : Move} (hm : m ∈ pseudoMoves p)
    {pc : Piece} (hpc : p.at m.src = some pc) (hk : pc.kind = .pawn) (hc : pc.color = .black) : m.dst < 56 := by
  rcases pseudo_cases hm with ⟨s, pc', hs, hpc', -, (⟨-, hmv⟩ | ⟨hk', hmv⟩)⟩ | hmv
  · have := (pawn_src_dst p hs hep _ hmv).1; subst this
    rw [hpc] at hpc'; cases hpc'; rw [hc] at hmv
    exact (pawn_black_facts p hs hep hmv).2
  · have := (mem_pieceMoves hmv).1; subst this
    rw [hpc] at hpc'; cases hpc'; exact absurd hk hk'
  · have := castle_src_king hmv; rw [hpc] at this; cases this; cases hk

theorem placed_mirror (pc : Piece) (m : Move) : placedOf (mp pc) (mm m) = mp (placedOf pc m) := by
  unfold placedOf mm; cases m.promo <;> rfl

theorem set_len {b : List (Option Piece)} {i : Nat} {v : Option Piece} (h : b.length = 64) :
    (b.set i v).length = 64 := by rw [List.length_set, h]

/-- **Playing the flipped move on the flipped position gives the flipped board.** -/
theorem play_mirror_board {p : Position} (hlen : p.board.length = 64) (hep : ∀ e, p.ep = some e → e < 64)
    {m : Move} (hm : m ∈ pseudoMoves p) :
    ((mirror p).play (mm m)).board = mb (p.play m).board := by
  obtain ⟨pc, G⟩ := gen_facts hm
  have hpc := G.at_src
  obtain ⟨hsrc, hdst⟩ := pseudo_lt hep hm
  have hm' : mm m ∈ pseudoMoves (mirror p) := (pseudo_mirror p hep).mem_iff.2 (List.mem_map_of_mem hm)
  have hpc' : (mirror p).at (mm m).src = some (mp pc) := by
    simp only [mm]; rw [mirror_at (msq_lt _), msq_msq hsrc, hpc]; rfl
  rw [play_board_eq _ _ _ hpc', play_board_eq _ _ _ hpc, placed_mirror, mirror_board]
  simp only [mm]
  have ek : (mp pc).kind = pc.kind := rfl
  rw [ek]
  -- castling either way
  by_cases hk : pc.kind = .king ∧ (m.dst = m.src + 2 ∨ m.src = m.dst + 2)
  · have hc := pseudo_king_two hep hm hpc hk.1 hk.2
    rcases m with ⟨src, dst, pro⟩
    simp only [Move.mk.injEq] at hc
    rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    simp only [hk.1, msq, Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceSub, Nat.reduceMul,
      beq_self_eq_true, Bool.true_and, Bool.false_and, Bool.and_false, show (Kind.king == Kind.pawn) = false from rfl] <;>
    simp (config := {decide := true}) only [↓reduceIte, Bool.false_eq_true] <;>
    rw [mb_set, mb_set, mb_set, mb_set, mirror_at (by decide)] <;>
    (try simp only [msq, Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceSub, Nat.reduceMul]) <;>
    first | rfl | decide | simp [hlen]
  · have nk : ∀ x y : Nat, (pc.kind == Kind.king && x == y + 2) = true →
        (pc.kind = .king ∧ x = y + 2) := by
      intro x y h; simpa [Bool.and_eq_true, beq_iff_eq] using h
    have c4 : (pc.kind == Kind.king && m.dst == m.src + 2) = false := by
      rw [Bool.eq_false_iff]; intro h; obtain ⟨a, b⟩ := nk _ _ h; exact hk ⟨a, Or.inl b⟩
    have c5 : (pc.kind == Kind.king && m.src == m.dst + 2) = false := by
      rw [Bool.eq_false_iff]; intro h; obtain ⟨a, b⟩ := nk _ _ h; exact hk ⟨a, Or.inr b⟩
    have hmir : ∀ x y : Nat, (x = msq m.dst ∧ y = msq m.src) ∨ (x = msq m.src ∧ y = msq m.dst) →
        (pc.kind == Kind.king && x == y + 2) = false := by
      intro x y hxy
      rw [Bool.eq_false_iff]; intro h; obtain ⟨a, b⟩ := nk _ _ h
      have h2 : (mm m).dst = (mm m).src + 2 ∨ (mm m).src = (mm m).dst + 2 := by
        simp only [mm]; rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      have hc := pseudo_king_two (p := mirror p) (fun e he => by
        simp only [mirror, Option.map_eq_some_iff] at he; obtain ⟨e', -, rfl⟩ := he; exact msq_lt _) hm' hpc' a h2
      apply hk; refine ⟨a, ?_⟩
      rcases m with ⟨src, dst, pro⟩
      simp only [mm, Move.mk.injEq] at hc hsrc hdst ⊢
      rcases hc with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ <;>
      · have := congrArg msq h1; have := congrArg msq h2
        simp only [msq_msq hsrc, msq_msq hdst] at *
        subst_vars; simp [msq]
    simp only [c4, c5, hmir _ _ (Or.inl ⟨rfl, rfl⟩), hmir _ _ (Or.inr ⟨rfl, rfl⟩), Bool.false_eq_true, ↓reduceIte]
    simp only [ep_b hep (msq_lt _), atnone_b (msq_lt _), msq_msq hdst, fileOf_msq hsrc, fileOf_msq hdst]
    have l1 : (p.board.set m.src none).length = 64 := set_len hlen
    have l2 : ((p.board.set m.src none).set m.dst (some (placedOf pc m))).length = 64 := set_len l1
    split
    · rename_i hc3
      have hpk : pc.kind = .pawn := by simp only [Bool.and_eq_true, beq_iff_eq] at hc3; exact hc3.1.1.1
      rcases pc with ⟨c, k⟩
      simp only at hpk; subst hpk
      cases c
      · have h8 := G.pawn_up rfl rfl
        have e : msq m.dst + 8 = msq (m.dst - 8) := by unfold msq; omega
        simp only [mp, Color.other, show (Color.black == Color.white) = false from rfl,
          show (Color.white == Color.white) = true from rfl, Bool.false_eq_true, ↓reduceIte]
        rw [mb_set l2 (by omega), mb_set l1 hdst, mb_set hlen hsrc, e]; rfl
      · have h56 := pawn_black_dst hep hm hpc rfl rfl
        have e : msq m.dst - 8 = msq (m.dst + 8) := by unfold msq; omega
        simp only [mp, Color.other, show (Color.black == Color.white) = false from rfl,
          show (Color.white == Color.white) = true from rfl, Bool.false_eq_true, ↓reduceIte]
        rw [mb_set l2 (by omega), mb_set l1 hdst, mb_set hlen hsrc, e]; rfl
    · rw [mb_set l1 hdst, mb_set hlen hsrc]; rfl

/-! ## Check is the same on the flipped board -/

theorem lsum_ge_two {L : List Nat} (hL : L.Nodup) {g : Nat → Int} (h0 : ∀ b ∈ L, 0 ≤ g b) {a c : Nat}
    (ha : a ∈ L) (hc : c ∈ L) (hne : a ≠ c) : g a + g c ≤ lsum L g := by
  induction L with
  | nil => simp at ha
  | cons b L ih =>
    rw [lsum_cons]
    have hL' := List.nodup_cons.1 hL
    have h0' : ∀ x ∈ L, 0 ≤ g x := fun x hx => h0 x (List.mem_cons_of_mem _ hx)
    rcases List.mem_cons.1 ha with rfl | ha'
    · rcases List.mem_cons.1 hc with rfl | hc'
      · exact absurd rfl hne
      · have := lsum_ge_mem hc' h0'; omega
    · rcases List.mem_cons.1 hc with rfl | hc'
      · have := lsum_ge_mem ha' h0'; omega
      · have := ih hL'.2 h0' ha' hc'; have := h0 b (List.mem_cons_self ..); omega

/-- At most one White king on a board that `Inv` allows. -/
theorem wking_unique {b : List (Option Piece)} (hI : cntB b (wKind 0) ≤ 1) {a c : Nat} (ha : a < 64) (hc : c < 64)
    (hka : b.getD a none = some ⟨.white, .king⟩) (hkc : b.getD c none = some ⟨.white, .king⟩) : a = c := by
  refine Classical.byContradiction fun hne => ?_
  have := lsum_ge_two (L := squares) List.nodup_range (g := fun s => wKind 0 s (b.getD s none))
    (fun x _ => (wKind_ok 0).nonneg _ _) (mem_squares.2 ha) (mem_squares.2 hc) hne
  have e2 : wKind 0 a (b.getD a none) + wKind 0 c (b.getD c none) = 2 := by rw [hka, hkc]; rfl
  unfold cntB at hI
  omega

theorem inCheck_board {q q' : Position} (h : q.board = q'.board) (c : Color) : inCheck q c = inCheck q' c := by
  have e : ∀ r : Position, inCheck r c = inCheck ⟨r.board, .white, ⟨false, false, false, false⟩, none, 0, 0⟩ c :=
    fun _ => rfl
  rw [e q, e q', h]

theorem mp_king (c : Color) : mp ⟨c, .king⟩ = ⟨c.other, .king⟩ := rfl

theorem mp_inj {a b : Piece} (h : mp a = mp b) : a = b := by
  rcases a with ⟨c, k⟩; rcases b with ⟨c', k'⟩
  simp only [mp, Piece.mk.injEq] at h ⊢
  refine ⟨?_, h.2⟩
  cases c <;> cases c' <;> simp_all [Color.other]

/-- With at most one king of colour `c`, being in check survives flipping the board. -/
theorem inCheck_mirror (q : Position) (c : Color)
    (huniq : ∀ a b, a < 64 → b < 64 → q.at a = some ⟨c, .king⟩ → q.at b = some ⟨c, .king⟩ → a = b) :
    inCheck (mirror q) c.other = inCheck q c := by
  unfold inCheck kingSq
  rcases hf : (List.range 64).find? (fun s => q.at s == some ⟨c, .king⟩) with _ | K
  · rw [List.find?_eq_none] at hf
    have : (List.range 64).find? (fun s => (mirror q).at s == some ⟨c.other, .king⟩) = none := by
      rw [List.find?_eq_none]
      intro s hs
      have hs' := List.mem_range.1 hs
      rw [mirror_at hs', ← mp_king]
      have := hf (msq s) (List.mem_range.2 (msq_lt s))
      intro h; apply this
      simp only [beq_iff_eq] at h ⊢
      rcases hq : q.at (msq s) with _ | pc
      · rw [hq] at h; cases h
      · rw [hq] at h; simp only [Option.map_some, Option.some.injEq] at h; rw [mp_inj h]
    rw [this]
  · have hK := List.find?_some hf
    have hK64 := List.mem_range.1 (List.mem_of_find?_eq_some hf)
    simp only [beq_iff_eq] at hK
    rcases hf' : (List.range 64).find? (fun s => (mirror q).at s == some ⟨c.other, .king⟩) with _ | K'
    · exfalso
      rw [List.find?_eq_none] at hf'
      have := hf' (msq K) (List.mem_range.2 (msq_lt K))
      rw [mirror_at (msq_lt K), msq_msq hK64, hK] at this
      simp [mp_king] at this
    · have hK' := List.find?_some hf'
      have hK'64 := List.mem_range.1 (List.mem_of_find?_eq_some hf')
      simp only [beq_iff_eq] at hK'
      rw [mirror_at hK'64, ← mp_king] at hK'
      have hq : q.at (msq K') = some ⟨c, .king⟩ := by
        rcases h : q.at (msq K') with _ | pc
        · rw [h] at hK'; cases hK'
        · rw [h] at hK'; simp only [Option.map_some, Option.some.injEq] at hK'; rw [mp_inj hK']
      have e := huniq _ _ (msq_lt K') hK64 hq hK
      have e' : K' = msq K := by rw [← e, msq_msq hK'64]
      subst e'
      dsimp only
      rw [attacked_mirror q (msq_lt K), msq_msq hK64]
      cases c <;> rfl

/-! ## Legal moves correspond -/

/-- What the correspondence needs: a full board, an en passant square on the board, and at most one king of
each colour (`Inv` on the board and on its flip). -/
structure BInv (p : Position) : Prop where
  len : p.board.length = 64
  ep : ∀ e, p.ep = some e → e < 64
  inv : Inv p.board
  minv : Inv (mb p.board)

theorem king_unique_of {b : List (Option Piece)} (hb : b.length = 64) (h1 : Inv b) (h2 : Inv (mb b)) (c : Color) :
    ∀ a a', a < 64 → a' < 64 → b.getD a none = some ⟨c, .king⟩ → b.getD a' none = some ⟨c, .king⟩ → a = a' := by
  intro a a' ha ha' hk hk'
  cases c
  · exact wking_unique h1.king ha ha' hk hk'
  · have e1 : (mb b).getD (msq a) none = some ⟨.white, .king⟩ := by
      rw [getD_mb _ (msq_lt a), msq_msq ha, hk]; rfl
    have e2 : (mb b).getD (msq a') none = some ⟨.white, .king⟩ := by
      rw [getD_mb _ (msq_lt a'), msq_msq ha', hk']; rfl
    have := wking_unique h2.king (msq_lt a) (msq_lt a') e1 e2
    rw [← msq_msq ha, ← msq_msq ha', this]

theorem check_mirror {p : Position} (hI : BInv p) {m : Move} (hm : m ∈ pseudoMoves p) :
    inCheck ((mirror p).play (mm m)) (mirror p).turn = inCheck (p.play m) p.turn := by
  have hb := play_mirror_board hI.len hI.ep hm
  have hlen' : (p.play m).board.length = 64 := by rw [play_len]; exact hI.len
  have i1 := inv_step p m hm hI.inv
  have i2 : Inv (mb (p.play m).board) := by
    rw [← hb]
    exact inv_step (mirror p) (mm m) ((pseudo_mirror p hI.ep).mem_iff.2 (List.mem_map_of_mem hm)) hI.minv
  rw [inCheck_board (q' := mirror (p.play m)) hb]
  exact inCheck_mirror _ _ (king_unique_of hlen' i1 i2 p.turn)

/-- **The two sides of a flipped position have the same number of legal moves.** -/
theorem legal_len_mirror {p : Position} (hI : BInv p) :
    (legalMoves (mirror p)).length = (legalMoves p).length := by
  unfold legalMoves
  rw [((pseudo_mirror p hI.ep).filter _).length_eq, List.filter_map, List.length_map]
  congr 1
  apply List.filter_congr
  intro m hm
  simp only [Function.comp, check_mirror hI hm]

theorem play_ep_lt {p : Position} (hep : ∀ e, p.ep = some e → e < 64) {m : Move} (hs : m.src < 64)
    (hd : m.dst < 64) :
    ∀ e, (p.play m).ep = some e → e < 64 := by
  intro e he
  unfold Position.play at he
  split at he
  · exact hep e he
  · simp only at he
    split at he
    · simp only [Option.some.injEq] at he; omega
    · cases he

theorem bkinv_congr {q q' : Position} (hb : q.board = q'.board) (ht : q.turn = q'.turn) (h : BKInv q) : BKInv q' := by
  obtain ⟨hl, ⟨s, hs⟩, hsafe⟩ := h
  refine ⟨hb ▸ hl, ⟨s, ?_⟩, fun hw => ?_⟩
  · show q'.board.getD s none = _; rw [← hb]; exact hs
  · rw [← inCheck_board hb]; exact hsafe (ht ▸ hw)

/-- The invariant carried through a game. -/
structure MInv (p : Position) : Prop where
  base : BInv p
  bk : BKInv (mirror p)

theorem minv_step {p : Position} (hI : MInv p) {m : Move} (hm : m ∈ legalMoves p) : MInv (p.play m) := by
  have hps := (List.mem_filter.1 hm).1
  have hleg := (List.mem_filter.1 hm).2
  have B := hI.base
  obtain ⟨hs, hd⟩ := pseudo_lt B.ep hps
  obtain ⟨pc, G⟩ := gen_facts hps
  have hb := play_mirror_board B.len B.ep hps
  have hm' : mm m ∈ pseudoMoves (mirror p) := (pseudo_mirror p B.ep).mem_iff.2 (List.mem_map_of_mem hps)
  have hlegm : mm m ∈ legalMoves (mirror p) := by
    refine List.mem_filter.2 ⟨hm', ?_⟩
    rw [check_mirror B hps]; exact hleg
  have hpc' : (mirror p).at (mm m).src = some (mp pc) := by
    simp only [mm]; rw [mirror_at (msq_lt _), msq_msq hs, G.at_src]; rfl
  refine ⟨⟨by rw [play_len]; exact B.len, play_ep_lt B.ep hs hd, inv_step p m hps B.inv, ?_⟩, ?_⟩
  · rw [← hb]; exact inv_step (mirror p) (mm m) hm' B.minv
  · refine bkinv_congr hb ?_ (bkinv_step hI.bk hlegm)
    rw [play_turn hpc']
    show (mp pc).color.other = ((p.play m).turn).other
    rw [play_turn G.at_src]; rfl

theorem reachable_minv {g : Game} (h : Reachable g) : MInv g.pos := by
  induction h with
  | start =>
    refine ⟨⟨by decide +kernel, (fun e he => by cases he), (by constructor <;> decide +kernel),
      (by constructor <;> decide +kernel)⟩, ⟨by decide +kernel, ⟨60, by decide +kernel⟩, fun _ => by decide +kernel⟩⟩
  | step _ _ hm ih => exact minv_step ih hm

/-- **With Black to move, the flipped position is a White-to-move case of the White proof, with the same number
of legal moves.** -/
theorem reachable_black_case {g : Game} (h : Reachable g) (hb : g.pos.turn = .black) :
    (mirror g.pos).turn = .white ∧ (∃ K, CaseK (mirror g.pos) K) ∧
      (legalMoves (mirror g.pos)).length = (legalMoves g.pos).length := by
  have hI := reachable_minv h
  have hw : (mirror g.pos).turn = .white := by show g.pos.turn.other = _; rw [hb]; rfl
  refine ⟨hw, ?_, legal_len_mirror hI.base⟩
  have hB := hI.bk
  obtain ⟨s0, hs0⟩ := hB.king
  have hs64 : s0 < 64 := by have := lt_of_getD_some hs0; rw [hB.len] at this; exact this
  obtain ⟨K, hKs, hK, hK64⟩ := kingSq_some hs0 hs64
  have hsafe := hB.safe hw
  have hnatt : attacked (mirror g.pos) K .white = false := by
    unfold inCheck at hsafe; rw [hKs] at hsafe; simpa [Color.other] using hsafe
  exact ⟨K, admissible_of_inv _ hI.base.minv, hK64, hK, hnatt⟩

end Bound
