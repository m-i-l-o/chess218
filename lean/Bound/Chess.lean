/-
  The rules of chess, in Lean
  ===========================

  A complete, runnable definition of chess legality, written so that a later
  proof (such as "no reachable position has more than 218 legal moves") can be
  stated on top of it.

  What is covered:
  * every piece's movement, captures, and blocking
  * castling (with rights, empty squares, and not castling out of, through, or
    into check), en passant, promotion to any of the four pieces
  * legal moves = moves that don't leave your own king in check
  * check, checkmate, stalemate
  * the automatic draws that end a game on their own: fivefold repetition and
    the 75-move rule
  * "reachable": positions that arise from the starting position by a legal
    game that hadn't already ended

  What is left out, on purpose:
  * the "dead position" rule (a game ends as soon as no sequence of legal
    moves could produce a checkmate). Deciding that in general is hard, and it
    never matters for the positions this project cares about, which are full
    of queens. It is the one gap between `Reachable` below and the official
    FIDE rules: `Reachable` may include a few extra positions that FIDE would
    say come after the game was already over. For an UPPER bound on moves that
    is harmless, since a bound over a larger set is still a bound.
  * draws that must be claimed (threefold repetition, 50-move rule), time
    controls, resignation, and agreed draws: none of them end the game by
    themselves.

  Squares are numbered 0 to 63: a1 = 0, b1 = 1, …, h1 = 7, a2 = 8, …, h8 = 63.
-/

namespace Chess

/-! ## Pieces and positions -/

inductive Color where
  | white | black
  deriving DecidableEq, Repr

def Color.other : Color → Color
  | .white => .black
  | .black => .white

inductive Kind where
  | pawn | knight | bishop | rook | queen | king
  deriving DecidableEq, Repr

structure Piece where
  color : Color
  kind : Kind
  deriving DecidableEq, Repr

/-- Which castling moves are still allowed (they are lost for good once the
    king or the relevant rook moves, or the rook is captured). -/
structure Castling where
  wk : Bool  -- White king side  (O-O)
  wq : Bool  -- White queen side (O-O-O)
  bk : Bool
  bq : Bool
  deriving DecidableEq, Repr

structure Position where
  /-- 64 entries, indexed by square number. -/
  board : List (Option Piece)
  turn : Color
  castling : Castling
  /-- The square a pawn could capture onto en passant, right after an enemy
      pawn's two-square advance (as in FEN). -/
  ep : Option Nat
  /-- Half-moves since the last capture or pawn move (for the 75-move rule). -/
  halfmove : Nat
  fullmove : Nat
  deriving DecidableEq, Repr

def Position.at (p : Position) (s : Nat) : Option Piece := p.board.getD s none

/-! ## Board geometry -/

def fileOf (s : Nat) : Int := ((s % 8 : Nat) : Int)
def rankOf (s : Nat) : Int := ((s / 8 : Nat) : Int)

/-- The square at file `f`, rank `r` (both 0..7), or `none` if off the board. -/
def sqAt (f r : Int) : Option Nat :=
  if 0 ≤ f && f < 8 && 0 ≤ r && r < 8 then some (r * 8 + f).toNat else none

def knightOffs : List (Int × Int) :=
  [(1,2), (2,1), (2,-1), (1,-2), (-1,-2), (-2,-1), (-2,1), (-1,2)]
def kingOffs : List (Int × Int) :=
  [(1,0), (-1,0), (0,1), (0,-1), (1,1), (1,-1), (-1,1), (-1,-1)]
def rookDirs : List (Int × Int) := [(1,0), (-1,0), (0,1), (0,-1)]
def bishopDirs : List (Int × Int) := [(1,1), (1,-1), (-1,1), (-1,-1)]

/-- Squares a sliding piece on `s` reaches in direction `d`: every empty
    square, plus the first occupied one (of either colour). -/
def slide (p : Position) (s : Nat) (d : Int × Int) : List Nat :=
  go 7 (fileOf s) (rankOf s)
where
  go : Nat → Int → Int → List Nat
    | 0, _, _ => []
    | n + 1, f, r =>
      match sqAt (f + d.1) (r + d.2) with
      | none => []
      | some t =>
        match p.at t with
        | none => t :: go n (f + d.1) (r + d.2)
        | some _ => [t]

def jumps (s : Nat) (offs : List (Int × Int)) : List Nat :=
  offs.filterMap fun d => sqAt (fileOf s + d.1) (rankOf s + d.2)

def slides (p : Position) (s : Nat) (dirs : List (Int × Int)) : List Nat :=
  dirs.foldr (fun d acc => slide p s d ++ acc) []

/-! ## Attacks and check -/

/-- Is square `sq` attacked by a piece of colour `by_`? We look outward from
    `sq`: for a knight-jump away, a king-step away, a pawn diagonally behind,
    and the first piece along each line. -/
def attacked (p : Position) (sq : Nat) (by_ : Color) : Bool :=
  let f := fileOf sq
  let r := rankOf sq
  let isPiece (t : Option Nat) (k : Kind) : Bool :=
    match t with
    | some t => p.at t == some ⟨by_, k⟩
    | none => false
  let byKnight := knightOffs.any fun d => isPiece (sqAt (f + d.1) (r + d.2)) .knight
  let byKing := kingOffs.any fun d => isPiece (sqAt (f + d.1) (r + d.2)) .king
  -- a white pawn attacks diagonally upward, so it sits one rank BELOW its target
  let pawnRank : Int := if by_ == .white then r - 1 else r + 1
  let byPawn := isPiece (sqAt (f - 1) pawnRank) .pawn || isPiece (sqAt (f + 1) pawnRank) .pawn
  let firstHit (d : Int × Int) : Option Piece :=
    match (slide p sq d).getLast? with
    | some t => p.at t
    | none => none
  let byLine (dirs : List (Int × Int)) (k : Kind) : Bool :=
    dirs.any fun d =>
      match firstHit d with
      | some pc => pc.color == by_ && (pc.kind == k || pc.kind == .queen)
      | none => false
  byKnight || byKing || byPawn || byLine rookDirs .rook || byLine bishopDirs .bishop

def kingSq (p : Position) (c : Color) : Option Nat :=
  (List.range 64).find? fun s => p.at s == some ⟨c, .king⟩

def inCheck (p : Position) (c : Color) : Bool :=
  match kingSq p c with
  | some k => attacked p k c.other
  | none => false

/-! ## Moves -/

structure Move where
  src : Nat
  dst : Nat
  promo : Option Kind := none
  deriving DecidableEq, Repr

/-- Knight, bishop, rook, queen and king moves (not castling): to any square
    the piece reaches that doesn't hold one of its own pieces. -/
def pieceMoves (p : Position) (s : Nat) (pc : Piece) : List Move :=
  let targets : List Nat :=
    match pc.kind with
    | .knight => jumps s knightOffs
    | .king => jumps s kingOffs
    | .bishop => slides p s bishopDirs
    | .rook => slides p s rookDirs
    | .queen => slides p s (rookDirs ++ bishopDirs)
    | .pawn => []
  targets.filterMap fun t =>
    match p.at t with
    | some q => if q.color == pc.color then none else some ⟨s, t, none⟩
    | none => some ⟨s, t, none⟩

def pawnMoves (p : Position) (s : Nat) (c : Color) : List Move :=
  let dir : Int := if c == .white then 1 else -1
  let startRank : Int := if c == .white then 1 else 6
  let lastRank : Int := if c == .white then 7 else 0
  let f := fileOf s
  let r := rankOf s
  -- reaching the last rank promotes: one move per piece you can promote to
  let withPromo (t : Nat) : List Move :=
    if rankOf t == lastRank then
      [Kind.queen, .rook, .bishop, .knight].map fun k => ⟨s, t, some k⟩
    else [⟨s, t, none⟩]
  let pushes : List Move :=
    match sqAt f (r + dir) with
    | some t =>
      if p.at t == none then
        withPromo t ++
          (if r == startRank then
            match sqAt f (r + 2 * dir) with
            | some t2 => if p.at t2 == none then [⟨s, t2, none⟩] else []
            | none => []
          else [])
      else []
    | none => []
  let captures : List Move :=
    [(-1 : Int), 1].foldr (fun df acc =>
      match sqAt (f + df) (r + dir) with
      | some t =>
        (match p.at t with
          | some q => if q.color == c then [] else withPromo t
          | none =>
            -- en passant: only onto the square an enemy pawn just skipped over
            let epRank : Int := if c == .white then 5 else 2
            let victim := if c == .white then t - 8 else t + 8
            if p.ep == some t && rankOf t == epRank && p.at victim == some ⟨c.other, .pawn⟩
            then [⟨s, t, none⟩] else []) ++ acc
      | none => acc) []
  pushes ++ captures

/-- Castling: rights still held, king and rook on their home squares, the
    squares between them empty, and the king not in check, not crossing an
    attacked square, and not landing on one. -/
def castleMoves (p : Position) : List Move :=
  let c := p.turn
  let opp := c.other
  let b : Nat := if c == .white then 0 else 56
  let homeOk := p.at (b + 4) == some ⟨c, .king⟩
  let empty (s : Nat) := p.at s == none
  let safe (s : Nat) := !attacked p s opp
  let kside := (if c == .white then p.castling.wk else p.castling.bk) && homeOk &&
    p.at (b + 7) == some ⟨c, .rook⟩ && empty (b + 5) && empty (b + 6) &&
    safe (b + 4) && safe (b + 5) && safe (b + 6)
  let qside := (if c == .white then p.castling.wq else p.castling.bq) && homeOk &&
    p.at b == some ⟨c, .rook⟩ && empty (b + 1) && empty (b + 2) && empty (b + 3) &&
    safe (b + 4) && safe (b + 3) && safe (b + 2)
  (if kside then [⟨b + 4, b + 6, none⟩] else []) ++
  (if qside then [⟨b + 4, b + 2, none⟩] else [])

/-- Every move that obeys the piece rules, before checking whether it leaves
    the mover's own king in check. -/
def pseudoMoves (p : Position) : List Move :=
  (List.range 64).foldr (fun s acc =>
    match p.at s with
    | some pc =>
      if pc.color == p.turn then
        (if pc.kind == .pawn then pawnMoves p s pc.color else pieceMoves p s pc) ++ acc
      else acc
    | none => acc) [] ++ castleMoves p

/-- Make a move (assumed to be one of `pseudoMoves p`). -/
def Position.play (p : Position) (m : Move) : Position :=
  match p.at m.src with
  | none => p
  | some pc =>
    let c := pc.color
    let captured := p.at m.dst
    let isEp := pc.kind == .pawn && p.ep == some m.dst && captured == none &&
      fileOf m.src != fileOf m.dst
    let placed : Piece := match m.promo with
      | some k => ⟨c, k⟩
      | none => pc
    let b1 := (p.board.set m.src none).set m.dst (some placed)
    -- en passant removes the pawn that just went past
    let b2 := if isEp then b1.set (if c == .white then m.dst - 8 else m.dst + 8) none else b1
    -- castling also moves the rook
    let b3 :=
      if pc.kind == .king && m.dst == m.src + 2 then
        (b2.set (m.src + 3) none).set (m.src + 1) (p.at (m.src + 3))
      else if pc.kind == .king && m.src == m.dst + 2 then
        (b2.set (m.src - 4) none).set (m.src - 1) (p.at (m.src - 4))
      else b2
    let touched (s : Nat) := m.src == s || m.dst == s
    let cr := p.castling
    { board := b3
      turn := c.other
      castling :=
        { wk := cr.wk && !touched 4 && !touched 7
          wq := cr.wq && !touched 4 && !touched 0
          bk := cr.bk && !touched 60 && !touched 63
          bq := cr.bq && !touched 60 && !touched 56 }
      ep := if pc.kind == .pawn && (m.dst == m.src + 16 || m.src == m.dst + 16)
            then some ((m.src + m.dst) / 2) else none
      halfmove := if pc.kind == .pawn || captured != none || isEp then 0 else p.halfmove + 1
      fullmove := if c == .black then p.fullmove + 1 else p.fullmove }

/-- The legal moves: those that don't leave your own king in check.
    (A promotion counts as four moves, one per piece.) -/
def legalMoves (p : Position) : List Move :=
  (pseudoMoves p).filter fun m => !inCheck (p.play m) p.turn

def isCheckmate (p : Position) : Bool := (legalMoves p).isEmpty && inCheck p p.turn
def isStalemate (p : Position) : Bool := (legalMoves p).isEmpty && !inCheck p p.turn

/-- Legal moves for colour `c` on this board, as if it were `c`'s turn. This
    is what the move-count records measure. -/
def movesFor (p : Position) (c : Color) : Nat := (legalMoves { p with turn := c }).length

/-! ## Games, automatic draws, and reachability -/

/-- For repetition, two positions are the same if they have the same pieces on
    the same squares, the same side to move, the same castling rights, and the
    same en passant possibility (an en passant square only counts when an en
    passant capture is actually legal). -/
def epKey (p : Position) : Option Nat :=
  if (legalMoves p).any fun m =>
      p.ep == some m.dst && (p.at m.src).map (·.kind) == some .pawn &&
      fileOf m.src != fileOf m.dst && p.at m.dst == none
  then p.ep else none

def samePosition (p q : Position) : Bool :=
  p.board == q.board && p.turn == q.turn && p.castling == q.castling && epKey p == epKey q

structure Game where
  pos : Position
  /-- Earlier positions, most recent first. -/
  history : List Position

/-- A game is over once there are no legal moves (checkmate or stalemate), or
    an automatic draw has happened: the 75-move rule, or fivefold repetition. -/
def Game.over (g : Game) : Bool :=
  (legalMoves g.pos).isEmpty ||
  g.pos.halfmove ≥ 150 ||
  (g.history.filter (samePosition g.pos)).length ≥ 4

/-! ### Reading positions (FEN) and moves (UCI) -/

def pieceOfChar : Char → Option Piece
  | 'P' => some ⟨.white, .pawn⟩   | 'N' => some ⟨.white, .knight⟩
  | 'B' => some ⟨.white, .bishop⟩ | 'R' => some ⟨.white, .rook⟩
  | 'Q' => some ⟨.white, .queen⟩  | 'K' => some ⟨.white, .king⟩
  | 'p' => some ⟨.black, .pawn⟩   | 'n' => some ⟨.black, .knight⟩
  | 'b' => some ⟨.black, .bishop⟩ | 'r' => some ⟨.black, .rook⟩
  | 'q' => some ⟨.black, .queen⟩  | 'k' => some ⟨.black, .king⟩
  | _ => none

def splitSpaces (cs : List Char) : List (List Char) :=
  (cs.foldr (fun ch acc =>
    if ch == ' ' then [] :: acc
    else match acc with
      | w :: ws => (ch :: w) :: ws
      | [] => [[ch]]) [[]]).filter (· ≠ [])

def digitVal (ch : Char) : Option Nat :=
  if '0' ≤ ch && ch ≤ '9' then some (ch.toNat - '0'.toNat) else none

def parseNat (cs : List Char) : Option Nat :=
  cs.foldl (fun acc ch => do let a ← acc; let d ← digitVal ch; pure (a * 10 + d)) (some 0)

/-- Board part of a FEN: ranks 8 down to 1, separated by '/'. -/
def parseBoard (cs : List Char) : Option (List (Option Piece)) :=
  let rec go : List Char → Int → Int → List (Option Piece) → Option (List (Option Piece))
    | [], _, _, b => some b
    | '/' :: rest, r, _, b => go rest (r - 1) 0 b
    | ch :: rest, r, f, b =>
      match digitVal ch with
      | some n => go rest r (f + n) b
      | none =>
        match pieceOfChar ch, sqAt f r with
        | some pc, some s => go rest r (f + 1) (b.set s (some pc))
        | _, _ => none
  go cs 7 0 (List.replicate 64 none)

def parseSquare : List Char → Option Nat
  | [fc, rc] => sqAt ((fc.toNat : Int) - ('a'.toNat : Int)) ((rc.toNat : Int) - ('1'.toNat : Int))
  | _ => none

def parseFEN (s : String) : Option Position := do
  match splitSpaces s.toList with
  | [b, t, c, e, h, f] =>
    let board ← parseBoard b
    let turn ← if t == ['w'] then some Color.white else if t == ['b'] then some .black else none
    let ep ← if e == ['-'] then some none else (parseSquare e).map some
    pure { board, turn
           castling := ⟨c.contains 'K', c.contains 'Q', c.contains 'k', c.contains 'q'⟩
           ep, halfmove := (parseNat h).getD 0, fullmove := (parseNat f).getD 1 }
  | _ => none

def emptyPosition : Position :=
  ⟨List.replicate 64 none, .white, ⟨false, false, false, false⟩, none, 0, 1⟩

/-- `fen!` turns a FEN string into a position (or the empty board if it is malformed). -/
def fen! (s : String) : Position := (parseFEN s).getD emptyPosition

def startPos : Position := fen! "rnbqkbnr/pppppppp/8/8/8/8/PPPPPPPP/RNBQKBNR w KQkq - 0 1"

/-- A move in UCI notation, e.g. "e2e4" or "e7e8q". -/
def parseUCI (s : String) : Option Move :=
  match s.toList with
  | [a, b, c, d] => do pure ⟨← parseSquare [a, b], ← parseSquare [c, d], none⟩
  | [a, b, c, d, k] => do
    let promo ← match k with
      | 'q' => some Kind.queen | 'r' => some .rook | 'b' => some .bishop | 'n' => some .knight
      | _ => none
    pure ⟨← parseSquare [a, b], ← parseSquare [c, d], some promo⟩
  | _ => none

/-! ### Reachability -/

/-- A game is reachable if it starts from the initial position and every move
    was legal and made while the game was still going. -/
inductive Reachable : Game → Prop
  | start : Reachable ⟨startPos, []⟩
  | step {g : Game} {m : Move} :
      Reachable g → g.over = false → m ∈ legalMoves g.pos →
      Reachable ⟨g.pos.play m, g.pos :: g.history⟩

/-- A position is reachable if some reachable game is currently in it. -/
def ReachablePos (p : Position) : Prop := ∃ g, Reachable g ∧ g.pos = p

/-- Play a list of moves from a game, checking each one; `none` if any move is
    illegal or the game had already ended. -/
def playLine (g : Game) : List Move → Option Game
  | [] => some g
  | m :: ms =>
    if !g.over && (legalMoves g.pos).contains m then
      playLine ⟨g.pos.play m, g.pos :: g.history⟩ ms
    else none

/-- If `playLine` succeeds from a reachable game, the result is reachable too.
    This is what lets a computer check stand in for a reachability proof. -/
theorem playLine_reachable :
    ∀ (ms : List Move) (g g' : Game), Reachable g → playLine g ms = some g' → Reachable g'
  | [], g, g', hg, h => by
    simp only [playLine, Option.some.injEq] at h
    exact h ▸ hg
  | m :: ms, g, g', hg, h => by
    simp only [playLine] at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem] at hc
      exact playLine_reachable ms _ g' (Reachable.step hg hc.1 hc.2) h
    · exact absurd h (by simp)

/-- Convenience: play UCI moves from the start. -/
def playUCI (moves : List String) : Option Game :=
  (moves.mapM parseUCI).bind (playLine ⟨startPos, []⟩)

/-! ## Checks you can run -/

-- 20 legal moves at the start
#eval (legalMoves startPos).length

-- Petrović's record position: 218 legal moves for White
#eval (legalMoves (fen! "R6R/3Q4/1Q4Q1/4Q3/2Q4Q/Q4Q2/pp1Q4/kBNN1KB1 w - - 0 1")).length

-- Fool's mate is checkmate
#eval (playUCI ["f2f3", "e7e5", "g2g4", "d8h4"]).map (fun g => isCheckmate g.pos)

/-- Count leaf positions to a given depth ("perft"), the standard test that a
    move generator is correct. -/
def perft (p : Position) : Nat → Nat
  | 0 => 1
  | n + 1 => (legalMoves p).foldl (fun acc m => acc + perft (p.play m) n) 0

-- Known values: 20, 400, 8902
#eval [1, 2, 3].map (perft startPos)

/-! ## Proved facts -/

end Chess
