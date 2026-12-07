import Bound.Chess
/-! # The board flipped top to bottom with colours swapped

`msq` flips a square's rank (a1 ↔ a8), `mp` swaps a piece's colour, `mirror` does both to a whole position and
hands the move to the other side. Black's moves in `p` correspond one for one to White's moves in `mirror p`;
this file builds that correspondence. -/
namespace Chess

def msq (s : Nat) : Nat := (7 - s / 8) * 8 + s % 8

def mp (pc : Piece) : Piece := ⟨pc.color.other, pc.kind⟩

def Castling.flip (c : Castling) : Castling := ⟨c.bk, c.bq, c.wk, c.wq⟩

def mirror (p : Position) : Position :=
  { board := (List.range 64).map fun s => (p.at (msq s)).map mp
    turn := p.turn.other
    castling := p.castling.flip
    ep := p.ep.map msq
    halfmove := p.halfmove
    fullmove := p.fullmove }

/-! ## Squares -/

theorem msq_lt (s : Nat) : msq s < 64 := by unfold msq; omega

theorem msq_msq {s : Nat} (h : s < 64) : msq (msq s) = s := by unfold msq; omega

theorem msq_inj {a b : Nat} (ha : a < 64) (hb : b < 64) (h : msq a = msq b) : a = b := by
  have := congrArg msq h; rwa [msq_msq ha, msq_msq hb] at this

theorem fileOf_msq {s : Nat} (h : s < 64) : fileOf (msq s) = fileOf s := by
  unfold fileOf msq; omega

theorem rankOf_msq {s : Nat} (h : s < 64) : rankOf (msq s) = 7 - rankOf s := by
  unfold rankOf msq; omega

/-- Moving to file `f`, rank `7 - r` is the flip of moving to file `f`, rank `r`. -/
theorem sqAt_flip (f r : Int) : sqAt f (7 - r) = (sqAt f r).map msq := by
  unfold sqAt
  by_cases h : 0 ≤ f ∧ f < 8 ∧ 0 ≤ r ∧ r < 8
  · obtain ⟨h1, h2, h3, h4⟩ := h
    have c1 : (0 ≤ f && f < 8 && 0 ≤ 7 - r && 7 - r < 8) = true := by simp; omega
    have c2 : (0 ≤ f && f < 8 && 0 ≤ r && r < 8) = true := by simp; omega
    simp only [c1, c2, ↓reduceIte, Option.map_some, Option.some.injEq]; unfold msq; omega
  · have c1 : (0 ≤ f && f < 8 && 0 ≤ 7 - r && 7 - r < 8) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    have c2 : (0 ≤ f && f < 8 && 0 ≤ r && r < 8) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    simp only [c1, c2, Bool.false_eq_true, ↓reduceIte, Option.map_none]

/-! ## Pieces -/

theorem mp_mp (pc : Piece) : mp (mp pc) = pc := by cases pc with | mk c k => cases c <;> rfl

theorem other_other (c : Color) : c.other.other = c := by cases c <;> rfl

theorem mirror_at {p : Position} {s : Nat} (h : s < 64) : (mirror p).at s = (p.at (msq s)).map mp := by
  unfold mirror Position.at
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h, Option.map_some, Option.getD_some]

theorem sqAt_lt {f r : Int} {t : Nat} (h : sqAt f r = some t) : t < 64 := by
  unfold sqAt at h
  split at h
  · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    simp only [Option.some.injEq] at h; omega
  · cases h

/-! ## Sliding -/

/-- Sliding on the flipped board in direction `(dx, dy)` = sliding on the original in direction `(dx, -dy)`, flipped. -/
theorem go_mirror (p : Position) (d : Int × Int) :
    ∀ n f r, slide.go (mirror p) d n f r = (slide.go p (d.1, -d.2) n f (7 - r)).map msq := by
  intro n; induction n with
  | zero => intro f r; rfl
  | succ n ih =>
    intro f r
    have e : 7 - r + -d.2 = 7 - (r + d.2) := by omega
    simp only [slide.go]
    rw [e, sqAt_flip]
    cases hs : sqAt (f + d.1) (r + d.2) with
    | none => rfl
    | some t =>
      have ht := sqAt_lt hs
      simp only [Option.map_some]
      rw [mirror_at ht]
      cases hp : p.at (msq t) with
      | none => simp only [Option.map_none, List.map_cons, ih, msq_msq ht]
      | some pc => simp only [Option.map_some, List.map_cons, List.map_nil, msq_msq ht]

theorem slide_mirror (p : Position) {s : Nat} (hs : s < 64) (d : Int × Int) :
    slide (mirror p) s d = (slide p (msq s) (d.1, -d.2)).map msq := by
  unfold slide; rw [go_mirror, fileOf_msq hs, rankOf_msq hs]

theorem go_lt (p : Position) (d : Int × Int) : ∀ n f r, ∀ t ∈ slide.go p d n f r, t < 64 := by
  intro n; induction n with
  | zero => intro f r t h; simp [slide.go] at h
  | succ n ih =>
    intro f r t h
    simp only [slide.go] at h
    split at h
    · simp at h
    · rename_i u hu
      split at h
      · rcases List.mem_cons.1 h with rfl | h
        · exact sqAt_lt hu
        · exact ih _ _ _ h
      · simp only [List.mem_singleton] at h; subst h; exact sqAt_lt hu

theorem slide_lt {p : Position} {s : Nat} {d : Int × Int} {t : Nat} (h : t ∈ slide p s d) : t < 64 :=
  go_lt p d 7 _ _ t h

/-! ## Offsets and directions flip their rank component -/

def flipD (d : Int × Int) : Int × Int := (d.1, -d.2)

theorem knight_perm : (knightOffs.map flipD).Perm knightOffs := by decide
theorem king_perm : (kingOffs.map flipD).Perm kingOffs := by decide
theorem rook_perm : (rookDirs.map flipD).Perm rookDirs := by decide
theorem bishop_perm : (bishopDirs.map flipD).Perm bishopDirs := by decide
theorem queen_perm : ((rookDirs ++ bishopDirs).map flipD).Perm (rookDirs ++ bishopDirs) := by decide

theorem sqAt_flip' (f r a b : Int) : sqAt (f + a) (7 - r + -b) = (sqAt (f + a) (r + b)).map msq := by
  rw [show 7 - r + -b = 7 - (r + b) by omega, sqAt_flip]

theorem jumps_mirror {s : Nat} (hs : s < 64) (offs : List (Int × Int)) :
    (jumps s offs).map msq = jumps (msq s) (offs.map flipD) := by
  unfold jumps
  rw [List.map_filterMap, List.filterMap_map]
  congr 1; funext d
  simp only [Function.comp, flipD, fileOf_msq hs, rankOf_msq hs, sqAt_flip']

theorem slides_eq (p : Position) (s : Nat) (dirs : List (Int × Int)) :
    slides p s dirs = dirs.flatMap (slide p s) := by
  unfold slides; induction dirs with
  | nil => rfl
  | cons d ds ih => simp only [List.foldr_cons, List.flatMap_cons, ih]

theorem slides_mirror (p : Position) {s : Nat} (hs : s < 64) (dirs : List (Int × Int)) :
    slides (mirror p) s dirs = (slides p (msq s) (dirs.map flipD)).map msq := by
  rw [slides_eq, slides_eq, List.map_flatMap, List.flatMap_map]
  congr 1; funext d; rw [slide_mirror p hs]; rfl

/-! ## Attacks -/

/-- Does square `t` (if on the board) hold piece `pc`? -/
def hit (q : Position) (t : Option Nat) (pc : Piece) : Bool :=
  match t with
  | some t => q.at t == some pc
  | none => false

/-- The first piece met sliding from `sq` in direction `d`. -/
def lineHit (q : Position) (sq : Nat) (d : Int × Int) : Option Piece :=
  match (slide q sq d).getLast? with
  | some t => q.at t
  | none => none

def lineAny (q : Position) (sq : Nat) (by_ : Color) (dirs : List (Int × Int)) (k : Kind) : Bool :=
  dirs.any fun d =>
    match lineHit q sq d with
    | some pc => pc.color == by_ && (pc.kind == k || pc.kind == .queen)
    | none => false

theorem attacked_eq (q : Position) (sq : Nat) (by_ : Color) :
    attacked q sq by_ =
      ((knightOffs.any fun d => hit q (sqAt (fileOf sq + d.1) (rankOf sq + d.2)) ⟨by_, .knight⟩) ||
       (kingOffs.any fun d => hit q (sqAt (fileOf sq + d.1) (rankOf sq + d.2)) ⟨by_, .king⟩) ||
       (hit q (sqAt (fileOf sq - 1) (if by_ == .white then rankOf sq - 1 else rankOf sq + 1)) ⟨by_, .pawn⟩ ||
        hit q (sqAt (fileOf sq + 1) (if by_ == .white then rankOf sq - 1 else rankOf sq + 1)) ⟨by_, .pawn⟩) ||
       lineAny q sq by_ rookDirs .rook || lineAny q sq by_ bishopDirs .bishop) := rfl

theorem map_mp_beq (o : Option Piece) (pc : Piece) : (o.map mp == some pc) = (o == some (mp pc)) := by
  cases o with
  | none => rfl
  | some a =>
    simp only [Option.map_some]
    rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, Option.some.injEq]
    constructor
    · intro h; rw [← h, mp_mp]
    · intro h; rw [h, mp_mp]

theorem hit_mirror (p : Position) (f r : Int) (pc : Piece) :
    hit (mirror p) (sqAt f r) pc = hit p (sqAt f (7 - r)) (mp pc) := by
  rw [sqAt_flip]
  cases h : sqAt f r with
  | none => rfl
  | some t => simp only [hit, Option.map_some, mirror_at (sqAt_lt h), map_mp_beq]

theorem offs_mirror (p : Position) {sq : Nat} (hs : sq < 64) (offs : List (Int × Int))
    (hperm : (offs.map flipD).Perm offs) (pc : Piece) :
    (offs.any fun d => hit (mirror p) (sqAt (fileOf sq + d.1) (rankOf sq + d.2)) pc) =
    (offs.any fun d => hit p (sqAt (fileOf (msq sq) + d.1) (rankOf (msq sq) + d.2)) (mp pc)) := by
  rw [← hperm.any_eq, List.any_map]
  congr 1; funext d
  simp only [Function.comp, flipD, hit_mirror, fileOf_msq hs, rankOf_msq hs]
  rw [show 7 - (rankOf sq + -d.2) = 7 - rankOf sq + d.2 by omega]

theorem lineHit_mirror (p : Position) {sq : Nat} (hs : sq < 64) (d : Int × Int) :
    lineHit (mirror p) sq d = (lineHit p (msq sq) (flipD d)).map mp := by
  unfold lineHit
  rw [slide_mirror p hs, List.getLast?_map]
  simp only [flipD]
  cases h : (slide p (msq sq) (d.1, -d.2)).getLast? with
  | none => rfl
  | some t =>
    have ht : t < 64 := slide_lt (List.mem_of_getLast? h)
    simp only [Option.map_some, mirror_at (msq_lt t), msq_msq ht]

theorem lineAny_mirror (p : Position) {sq : Nat} (hs : sq < 64) (c : Color) (dirs : List (Int × Int))
    (hperm : (dirs.map flipD).Perm dirs) (k : Kind) :
    lineAny (mirror p) sq c dirs k = lineAny p (msq sq) c.other dirs k := by
  unfold lineAny
  rw [← hperm.any_eq, List.any_map]
  congr 1; funext d
  simp only [Function.comp, lineHit_mirror p hs]
  rw [show flipD (flipD d) = d by simp [flipD]]
  cases lineHit p (msq sq) d with
  | none => rfl
  | some pc => cases pc with | mk col kd => cases col <;> cases c <;> rfl

theorem pawnRank_flip (c : Color) (r : Int) :
    7 - (if c == .white then r - 1 else r + 1) = (if c.other == .white then 7 - r - 1 else 7 - r + 1) := by
  cases c <;> simp [Color.other] <;> omega

/-- **A square is attacked on the flipped board exactly when its flip is attacked by the other colour.** -/
theorem attacked_mirror (p : Position) {sq : Nat} (hs : sq < 64) (c : Color) :
    attacked (mirror p) sq c = attacked p (msq sq) c.other := by
  rw [attacked_eq, attacked_eq,
    offs_mirror p hs knightOffs knight_perm, offs_mirror p hs kingOffs king_perm,
    lineAny_mirror p hs c rookDirs rook_perm, lineAny_mirror p hs c bishopDirs bishop_perm,
    hit_mirror, hit_mirror, fileOf_msq hs, rankOf_msq hs, pawnRank_flip]
  rfl

/-! ## Piece moves -/

def mm (m : Move) : Move := ⟨msq m.src, msq m.dst, m.promo⟩

theorem jumps_lt {s : Nat} {offs : List (Int × Int)} {t : Nat} (h : t ∈ jumps s offs) : t < 64 := by
  unfold jumps at h; obtain ⟨d, -, hd⟩ := List.mem_filterMap.1 h; exact sqAt_lt hd

theorem slides_lt {p : Position} {s : Nat} {dirs : List (Int × Int)} {t : Nat} (h : t ∈ slides p s dirs) :
    t < 64 := by
  rw [slides_eq] at h; obtain ⟨d, -, hd⟩ := List.mem_flatMap.1 h; exact slide_lt hd

theorem jumps_perm {s : Nat} (hs : s < 64) (offs : List (Int × Int)) (hperm : (offs.map flipD).Perm offs) :
    (jumps s offs).Perm ((jumps (msq s) offs).map msq) := by
  rw [jumps_mirror (msq_lt s), msq_msq hs]
  unfold jumps; exact (List.Perm.filterMap _ hperm).symm

theorem slides_perm (p : Position) {s : Nat} (hs : s < 64) (dirs : List (Int × Int))
    (hperm : (dirs.map flipD).Perm dirs) :
    (slides (mirror p) s dirs).Perm ((slides p (msq s) dirs).map msq) := by
  rw [slides_mirror p hs]
  apply List.Perm.map
  rw [slides_eq, slides_eq]; exact List.Perm.flatMap_right _ hperm

/-- The move list filter shared by knight, bishop, rook, queen and king moves. -/
def tgtMove (q : Position) (s : Nat) (pc : Piece) (t : Nat) : Option Move :=
  match q.at t with
  | some q' => if q'.color == pc.color then none else some ⟨s, t, none⟩
  | none => some ⟨s, t, none⟩

theorem tgtMove_mirror (p : Position) {s t : Nat} (hs : s < 64) (ht : t < 64) (pc : Piece) :
    tgtMove (mirror p) s (mp pc) (msq t) = (tgtMove p (msq s) pc t).map mm := by
  obtain ⟨pcc, pck⟩ := pc
  unfold tgtMove
  rw [mirror_at (msq_lt t), msq_msq ht]
  cases p.at t with
  | none => simp [mm, msq_msq hs, msq_msq ht]
  | some q =>
    obtain ⟨qc, qk⟩ := q
    cases qc <;> cases pcc <;> simp [mp, Color.other, mm, msq_msq hs, msq_msq ht]

def pieceTargets (q : Position) (s : Nat) (pc : Piece) : List Nat :=
  match pc.kind with
  | .knight => jumps s knightOffs
  | .king => jumps s kingOffs
  | .bishop => slides q s bishopDirs
  | .rook => slides q s rookDirs
  | .queen => slides q s (rookDirs ++ bishopDirs)
  | .pawn => []

theorem pieceMoves_eq (q : Position) (s : Nat) (pc : Piece) :
    pieceMoves q s pc = (pieceTargets q s pc).filterMap (tgtMove q s pc) := rfl

theorem pieceTargets_lt {q : Position} {s : Nat} {pc : Piece} {t : Nat} (h : t ∈ pieceTargets q s pc) :
    t < 64 := by
  unfold pieceTargets at h; split at h
  · exact jumps_lt h
  · exact jumps_lt h
  · exact slides_lt h
  · exact slides_lt h
  · exact slides_lt h
  · simp at h

theorem pieceTargets_perm (p : Position) {s : Nat} (hs : s < 64) (pc : Piece) :
    (pieceTargets (mirror p) s (mp pc)).Perm ((pieceTargets p (msq s) pc).map msq) := by
  obtain ⟨c, k⟩ := pc
  unfold pieceTargets
  cases k
  · exact List.Perm.refl _
  · exact jumps_perm hs _ knight_perm
  · exact slides_perm p hs _ bishop_perm
  · exact slides_perm p hs _ rook_perm
  · exact slides_perm p hs _ queen_perm
  · exact jumps_perm hs _ king_perm

/-- **Piece moves on the flipped board are the flips of the original's, in some order.** -/
theorem pieceMoves_perm (p : Position) {s : Nat} (hs : s < 64) (pc : Piece) :
    (pieceMoves (mirror p) s (mp pc)).Perm ((pieceMoves p (msq s) pc).map mm) := by
  rw [pieceMoves_eq, pieceMoves_eq]
  refine (List.Perm.filterMap _ (pieceTargets_perm p hs pc)).trans ?_
  rw [List.filterMap_map, List.map_filterMap]
  apply List.Perm.of_eq
  have key : ∀ (L : List Nat), (∀ t ∈ L, t < 64) →
      L.filterMap (fun t => tgtMove (mirror p) s (mp pc) (msq t)) = L.filterMap (fun t => (tgtMove p (msq s) pc t).map mm) := by
    intro L hL; induction L with
    | nil => rfl
    | cons a L ih =>
      simp only [List.filterMap_cons]
      rw [tgtMove_mirror p hs (hL a (List.mem_cons_self ..)) pc, ih (fun t ht => hL t (List.mem_cons_of_mem _ ht))]
  exact key _ (fun t ht => pieceTargets_lt ht)

/-! ## Pawn moves -/


theorem rank_msq_iff {t : Nat} (ht : t < 64) (a : Int) : (rankOf (msq t) = a) ↔ (rankOf t = 7 - a) := by
  rw [rankOf_msq ht]; omega

theorem ep_mirror {p : Position} (hep : ∀ e, p.ep = some e → e < 64) {t : Nat} (ht : t < 64) :
    ((mirror p).ep = some t) ↔ (p.ep = some (msq t)) := by
  simp only [mirror]
  constructor
  · intro h; obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 h; rw [he, msq_msq (hep e he)]
  · intro h; rw [h]; simp [msq_msq ht]

theorem at_some_mirror_iff {p : Position} {t : Nat} (ht : t < 64) (pc : Piece) :
    ((mirror p).at t = some pc) ↔ (p.at (msq t) = some (mp pc)) := by
  rw [mirror_at ht]
  constructor
  · intro h; obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 h; rw [ha, mp_mp]
  · intro h; rw [h]; simp [mp_mp]

theorem at_none_mirror_iff {p : Position} {t : Nat} (ht : t < 64) :
    ((mirror p).at t = none) ↔ (p.at (msq t) = none) := by
  rw [mirror_at ht]; simp

theorem bw : (Color.black == Color.white) = false := rfl
theorem ww : (Color.white == Color.white) = true := rfl

theorem atnone_b {p : Position} {t : Nat} (ht : t < 64) :
    ((mirror p).at t == none) = (p.at (msq t) == none) := by
  rw [mirror_at ht]; cases p.at (msq t) <;> rfl

theorem ep_b {p : Position} (hep : ∀ e, p.ep = some e → e < 64) {t : Nat} (ht : t < 64) :
    ((mirror p).ep == some t) = (p.ep == some (msq t)) := by
  rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; exact ep_mirror hep ht

theorem rank_b {t : Nat} (ht : t < 64) (a : Int) : (rankOf (msq t) == a) = (rankOf t == 7 - a) := by
  rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; exact rank_msq_iff ht a

theorem epc_b {p : Position} (hep : ∀ e, p.ep = some e → e < 64) {t : Nat} (ht : t < 64) :
    ((mirror p).ep == some t && rankOf t == 2 &&
      (mirror p).at (t + 8) == some { color := Color.white, kind := Kind.pawn }) =
    (p.ep == some (msq t) && rankOf (msq t) == 5 &&
      p.at (msq t - 8) == some { color := Color.black, kind := Kind.pawn }) := by
  rw [ep_b hep ht]
  by_cases hr : rankOf t = 2
  · have h8 : t + 8 < 64 := by unfold rankOf at hr; omega
    have hm : msq (t + 8) = msq t - 8 := by unfold rankOf at hr; unfold msq; omega
    have h5 : rankOf (msq t) = 5 := by rw [rankOf_msq ht]; omega
    rw [mirror_at h8, hm, hr, h5]
    cases p.at (msq t - 8) with
    | none => rfl
    | some q => rcases q with ⟨c, k⟩; cases c <;> cases k <;> rfl
  · have h5 : rankOf (msq t) ≠ 5 := by rw [rankOf_msq ht]; omega
    have a : (rankOf t == 2) = false := by rw [beq_eq_false_iff_ne]; exact hr
    have b : (rankOf (msq t) == 5) = false := by rw [beq_eq_false_iff_ne]; exact h5
    rw [a, b]; simp only [Bool.and_false, Bool.false_and]

theorem capt_b {p : Position} {s t : Nat} (hs : s < 64) (ht : t < 64) (hep : ∀ e, p.ep = some e → e < 64) :
    (match (mirror p).at t with
      | some q =>
        if (q.color == Color.black) = true then []
        else
          if (rankOf t == 0) = true then
            List.map (fun k => ({ src := s, dst := t, promo := some k } : Move))
              [Kind.queen, Kind.rook, Kind.bishop, Kind.knight]
          else [{ src := s, dst := t }]
      | none =>
        if ((mirror p).ep == some t && rankOf t == 2 &&
              (mirror p).at (t + 8) == some { color := Color.white, kind := Kind.pawn }) = true then
          [{ src := s, dst := t }]
        else []) =
    List.map mm (match p.at (msq t) with
      | some q =>
        if (q.color == Color.white) = true then []
        else
          if (rankOf (msq t) == 7) = true then
            List.map (fun k => ({ src := msq s, dst := msq t, promo := some k } : Move))
              [Kind.queen, Kind.rook, Kind.bishop, Kind.knight]
          else [{ src := msq s, dst := msq t }]
      | none =>
        if (p.ep == some (msq t) && rankOf (msq t) == 5 &&
              p.at (msq t - 8) == some { color := Color.black, kind := Kind.pawn }) = true then
          [{ src := msq s, dst := msq t }]
        else []) := by
  have r7 : (rankOf (msq t) == 7) = (rankOf t == 0) := by
    rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; rw [rankOf_msq ht]; omega
  rw [epc_b hep ht, mirror_at ht, r7]
  cases p.at (msq t) with
  | none => simp only [Option.map_none]; split <;> simp [mm, msq_msq hs, msq_msq ht]
  | some q =>
    rcases q with ⟨c, k⟩
    cases c <;> simp [mp, Color.other, mm, msq_msq hs, msq_msq ht] <;> split <;> simp [mm, msq_msq hs, msq_msq ht]

theorem r7_b {t : Nat} (ht : t < 64) : (rankOf (msq t) == 7) = (rankOf t == 0) := by
  rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; rw [rankOf_msq ht]; omega

theorem pawn_mirror_black (p : Position) {s : Nat} (hs : s < 64) (hep : ∀ e, p.ep = some e → e < 64) :
    pawnMoves (mirror p) s .black = (pawnMoves p (msq s) .white).map mm := by
  unfold pawnMoves
  simp only [fileOf_msq hs, rankOf_msq hs, bw, ww, Bool.false_eq_true, ↓reduceIte, Color.other, List.foldr_cons, List.foldr_nil, List.append_nil]
  simp only [show ∀ x : Int, 7 - x + 1 = 7 - (x + -1) from fun x => by omega,
             show ∀ x : Int, 7 - x + 2 * 1 = 7 - (x + 2 * -1) from fun x => by omega, sqAt_flip,
             show (7 - rankOf s == 1) = (rankOf s == 6) by rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; omega]
  rw [List.map_append]
  congr 1
  · rcases h1 : sqAt (fileOf s) (rankOf s + -1) with _ | t
    · rfl
    have ht := sqAt_lt h1
    simp only [Option.map_some, atnone_b ht, r7_b ht]
    split
    · rw [List.map_append]
      congr 1
      · split <;> simp [mm, msq_msq hs, msq_msq ht]
      · split
        · rcases h2 : sqAt (fileOf s) (rankOf s + 2 * -1) with _ | t2
          · rfl
          have ht2 := sqAt_lt h2
          simp only [Option.map_some, atnone_b ht2]
          split <;> simp [mm, msq_msq hs, msq_msq ht2]
        · rfl
    · rfl
  · rcases h3 : sqAt (fileOf s + -1) (rankOf s + -1) with _ | a <;>
    rcases h4 : sqAt (fileOf s + 1) (rankOf s + -1) with _ | b <;>
    simp only [Option.map_some, Option.map_none, List.map_append, List.map_nil, List.append_nil, List.nil_append]
    · exact capt_b hs (sqAt_lt h4) hep
    · exact capt_b hs (sqAt_lt h3) hep
    · exact congr (congrArg (· ++ ·) (capt_b hs (sqAt_lt h3) hep)) (capt_b hs (sqAt_lt h4) hep)

theorem epc_w {p : Position} (hep : ∀ e, p.ep = some e → e < 64) {t : Nat} (ht : t < 64) :
    ((mirror p).ep == some t && rankOf t == 5 &&
      (mirror p).at (t - 8) == some { color := Color.black, kind := Kind.pawn }) =
    (p.ep == some (msq t) && rankOf (msq t) == 2 &&
      p.at (msq t + 8) == some { color := Color.white, kind := Kind.pawn }) := by
  rw [ep_b hep ht]
  by_cases hr : rankOf t = 5
  · have h8 : t - 8 < 64 := by omega
    have hm : msq (t - 8) = msq t + 8 := by unfold rankOf at hr; unfold msq; omega
    have h5 : rankOf (msq t) = 2 := by rw [rankOf_msq ht]; omega
    rw [mirror_at h8, hm, hr, h5]
    cases p.at (msq t + 8) with
    | none => rfl
    | some q => rcases q with ⟨c, k⟩; cases c <;> cases k <;> rfl
  · have h5 : rankOf (msq t) ≠ 2 := by rw [rankOf_msq ht]; omega
    have a : (rankOf t == 5) = false := by rw [beq_eq_false_iff_ne]; exact hr
    have b : (rankOf (msq t) == 2) = false := by rw [beq_eq_false_iff_ne]; exact h5
    rw [a, b]; simp only [Bool.and_false, Bool.false_and]

theorem r0_w {t : Nat} (ht : t < 64) : (rankOf (msq t) == 0) = (rankOf t == 7) := by
  rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; rw [rankOf_msq ht]; omega

theorem capt_w {p : Position} {s t : Nat} (hs : s < 64) (ht : t < 64) (hep : ∀ e, p.ep = some e → e < 64) :
    (match (mirror p).at t with
      | some q =>
        if (q.color == Color.white) = true then []
        else
          if (rankOf t == 7) = true then
            List.map (fun k => ({ src := s, dst := t, promo := some k } : Move))
              [Kind.queen, Kind.rook, Kind.bishop, Kind.knight]
          else [{ src := s, dst := t }]
      | none =>
        if ((mirror p).ep == some t && rankOf t == 5 &&
              (mirror p).at (t - 8) == some { color := Color.black, kind := Kind.pawn }) = true then
          [{ src := s, dst := t }]
        else []) =
    List.map mm (match p.at (msq t) with
      | some q =>
        if (q.color == Color.black) = true then []
        else
          if (rankOf (msq t) == 0) = true then
            List.map (fun k => ({ src := msq s, dst := msq t, promo := some k } : Move))
              [Kind.queen, Kind.rook, Kind.bishop, Kind.knight]
          else [{ src := msq s, dst := msq t }]
      | none =>
        if (p.ep == some (msq t) && rankOf (msq t) == 2 &&
              p.at (msq t + 8) == some { color := Color.white, kind := Kind.pawn }) = true then
          [{ src := msq s, dst := msq t }]
        else []) := by
  rw [epc_w hep ht, mirror_at ht, r0_w ht]
  cases p.at (msq t) with
  | none => simp only [Option.map_none]; split <;> simp [mm, msq_msq hs, msq_msq ht]
  | some q =>
    rcases q with ⟨c, k⟩
    cases c <;> simp [mp, Color.other, mm, msq_msq hs, msq_msq ht] <;> split <;> simp [mm, msq_msq hs, msq_msq ht]

theorem pawn_mirror_white (p : Position) {s : Nat} (hs : s < 64) (hep : ∀ e, p.ep = some e → e < 64) :
    pawnMoves (mirror p) s .white = (pawnMoves p (msq s) .black).map mm := by
  unfold pawnMoves
  simp only [fileOf_msq hs, rankOf_msq hs, bw, ww, Bool.false_eq_true, ↓reduceIte, Color.other, List.foldr_cons, List.foldr_nil, List.append_nil]
  simp only [show ∀ x : Int, 7 - x + -1 = 7 - (x + 1) from fun x => by omega,
             show ∀ x : Int, 7 - x + 2 * -1 = 7 - (x + 2 * 1) from fun x => by omega, sqAt_flip,
             show (7 - rankOf s == 6) = (rankOf s == 1) by rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; omega]
  rw [List.map_append]
  congr 1
  · rcases h1 : sqAt (fileOf s) (rankOf s + 1) with _ | t
    · rfl
    have ht := sqAt_lt h1
    simp only [Option.map_some, atnone_b ht, r0_w ht]
    split
    · rw [List.map_append]
      congr 1
      · split <;> simp [mm, msq_msq hs, msq_msq ht]
      · split
        · rcases h2 : sqAt (fileOf s) (rankOf s + 2 * 1) with _ | t2
          · rfl
          have ht2 := sqAt_lt h2
          simp only [Option.map_some, atnone_b ht2]
          split <;> simp [mm, msq_msq hs, msq_msq ht2]
        · rfl
    · rfl
  · rcases h3 : sqAt (fileOf s + -1) (rankOf s + 1) with _ | a <;>
    rcases h4 : sqAt (fileOf s + 1) (rankOf s + 1) with _ | b <;>
    simp only [Option.map_some, Option.map_none, List.map_append, List.map_nil, List.append_nil, List.nil_append]
    · exact capt_w hs (sqAt_lt h4) hep
    · exact capt_w hs (sqAt_lt h3) hep
    · exact congr (congrArg (· ++ ·) (capt_w hs (sqAt_lt h3) hep)) (capt_w hs (sqAt_lt h4) hep)

/-! ## Castling -/


theorem atb {p : Position} {t : Nat} (ht : t < 64) (pc : Piece) :
    ((mirror p).at t == some pc) = (p.at (msq t) == some (mp pc)) := by
  rw [mirror_at ht]
  rcases p.at (msq t) with _ | ⟨c, k⟩
  · rfl
  · rcases pc with ⟨c', k'⟩
    simp only [Option.map_some, mp]
    cases c <;> cases c' <;> cases k <;> cases k' <;> rfl

theorem castle_mirror (p : Position) : castleMoves (mirror p) = (castleMoves p).map mm := by
  unfold castleMoves
  have tm : (mirror p).turn = p.turn.other := rfl
  have cm : (mirror p).castling = p.castling.flip := rfl
  simp only [tm, cm, Castling.flip]
  cases p.turn <;>
  simp only [Color.other, bw, ww, Bool.false_eq_true, ↓reduceIte, Nat.zero_add,
    atb (show (4:Nat) < 64 by decide), atb (show (7:Nat) < 64 by decide), atb (show (5:Nat) < 64 by decide),
    atb (show (6:Nat) < 64 by decide), atb (show (0:Nat) < 64 by decide), atb (show (1:Nat) < 64 by decide),
    atb (show (2:Nat) < 64 by decide), atb (show (3:Nat) < 64 by decide),
    atb (show (60:Nat) < 64 by decide), atb (show (63:Nat) < 64 by decide), atb (show (61:Nat) < 64 by decide),
    atb (show (62:Nat) < 64 by decide), atb (show (56:Nat) < 64 by decide), atb (show (57:Nat) < 64 by decide),
    atb (show (58:Nat) < 64 by decide), atb (show (59:Nat) < 64 by decide),
    attacked_mirror p (show (4:Nat) < 64 by decide), attacked_mirror p (show (5:Nat) < 64 by decide),
    attacked_mirror p (show (6:Nat) < 64 by decide), attacked_mirror p (show (3:Nat) < 64 by decide),
    attacked_mirror p (show (2:Nat) < 64 by decide),
    attacked_mirror p (show (60:Nat) < 64 by decide), attacked_mirror p (show (61:Nat) < 64 by decide),
    attacked_mirror p (show (62:Nat) < 64 by decide), attacked_mirror p (show (59:Nat) < 64 by decide),
    attacked_mirror p (show (58:Nat) < 64 by decide), mp, Color.other] <;>
  simp only [Nat.reduceAdd] <;>
  simp only [atnone_b (show (5:Nat) < 64 by decide), atnone_b (show (6:Nat) < 64 by decide), atnone_b (show (1:Nat) < 64 by decide),
    atnone_b (show (2:Nat) < 64 by decide), atnone_b (show (3:Nat) < 64 by decide),
    atnone_b (show (61:Nat) < 64 by decide), atnone_b (show (62:Nat) < 64 by decide), atnone_b (show (57:Nat) < 64 by decide),
    atnone_b (show (58:Nat) < 64 by decide), atnone_b (show (59:Nat) < 64 by decide)] <;>
  simp only [msq, Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceSub, Nat.reduceMul] <;>
  rw [List.map_append] <;> congr 1 <;> split <;> rename_i hc <;> simp only [hc, ↓reduceIte, List.map_cons, List.map_nil] <;> rfl

/-! ## All pseudo-moves -/


def sqMoves (p : Position) (s : Nat) : List Move :=
  match p.at s with
  | some pc =>
    if pc.color == p.turn then
      (if pc.kind == .pawn then pawnMoves p s pc.color else pieceMoves p s pc)
    else []
  | none => []

theorem pseudo_eq (p : Position) :
    pseudoMoves p = (List.range 64).flatMap (sqMoves p) ++ castleMoves p := by
  unfold pseudoMoves
  congr 1
  induction (List.range 64) with
  | nil => rfl
  | cons a L ih =>
    rw [List.foldr_cons, ih, List.flatMap_cons]
    unfold sqMoves
    rcases p.at a with _ | pc
    · rfl
    · simp only; split <;> rfl

theorem range64_perm : ((List.range 64).map msq).Perm (List.range 64) := by decide

theorem sqMoves_mirror (p : Position) {s : Nat} (hs : s < 64) (hep : ∀ e, p.ep = some e → e < 64) :
    (sqMoves (mirror p) s).Perm ((sqMoves p (msq s)).map mm) := by
  unfold sqMoves
  rw [mirror_at hs]
  have tm : (mirror p).turn = p.turn.other := rfl
  rcases p.at (msq s) with _ | ⟨c, k⟩
  · exact List.Perm.refl _
  · simp only [Option.map_some, tm]
    have hc : ((mp ⟨c, k⟩).color == p.turn.other) = (c == p.turn) := by
      simp only [mp]; cases c <;> cases p.turn <;> rfl
    rw [hc]
    split
    · simp only [mp]
      split
      · rename_i hk
        have hk' : k = .pawn := by simpa using hk
        subst hk'
        cases c
        · simp only [Color.other, show (Kind.pawn == Kind.pawn) = true from rfl, ↓reduceIte]
          rw [pawn_mirror_black p hs hep]
        · simp only [Color.other, show (Kind.pawn == Kind.pawn) = true from rfl, ↓reduceIte]
          rw [pawn_mirror_white p hs hep]
      · rename_i hk
        simp only [hk, Bool.false_eq_true, ↓reduceIte]
        exact pieceMoves_perm p hs ⟨c, k⟩
    · exact List.Perm.refl _

theorem flatMap_perm_pt {α β} {L : List α} {f g : α → List β} (h : ∀ a ∈ L, (f a).Perm (g a)) :
    (L.flatMap f).Perm (L.flatMap g) := by
  induction L with
  | nil => exact List.Perm.refl _
  | cons a L ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    exact List.Perm.append (h a (List.mem_cons_self ..)) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem pseudo_mirror (p : Position) (hep : ∀ e, p.ep = some e → e < 64) :
    (pseudoMoves (mirror p)).Perm ((pseudoMoves p).map mm) := by
  rw [pseudo_eq, pseudo_eq, castle_mirror, List.map_append]
  refine List.Perm.append ?_ (List.Perm.refl _)
  have h1 : ((List.range 64).flatMap (sqMoves (mirror p))).Perm
      ((List.range 64).flatMap (fun s => (sqMoves p (msq s)).map mm)) :=
    flatMap_perm_pt (fun s hs => sqMoves_mirror p (List.mem_range.1 hs) hep)
  refine h1.trans ?_
  rw [List.map_flatMap]
  have h2 : (List.range 64).flatMap (fun s => (sqMoves p (msq s)).map mm) =
      ((List.range 64).map msq).flatMap (fun s => (sqMoves p s).map mm) := by
    rw [List.flatMap_map]
  rw [h2]
  exact List.Perm.flatMap_right _ range64_perm

end Chess
