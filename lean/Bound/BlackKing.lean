import Bound.PawnFacts
/-!
# The Black king is always on the board, and not attacked when White is to move
-/
namespace Bound
open Chess

set_option maxRecDepth 100000 in
theorem betw_comm : ∀ a < 64, ∀ b < 64, ∀ z ∈ betw a b, z ∈ betw b a := by decide +kernel

/-- Where a generated move comes from. -/
theorem pseudo_cases {p : Position} {m : Move} (h : m ∈ pseudoMoves p) :
    (∃ s pc, s < 64 ∧ p.at s = some pc ∧ pc.color = p.turn ∧
      ((pc.kind = .pawn ∧ m ∈ pawnMoves p s pc.color) ∨ (pc.kind ≠ .pawn ∧ m ∈ pieceMoves p s pc))) ∨
    m ∈ castleMoves p := by
  unfold pseudoMoves at h
  rcases List.mem_append.1 h with h' | h'
  · left
    clear h
    have hmem : ∀ s ∈ List.range 64, s < 64 := fun s hs => List.mem_range.1 hs
    generalize List.range 64 = L at hmem h'
    induction L with
    | nil => simp at h'
    | cons a L ih =>
      simp only [List.foldr_cons] at h'
      split at h'
      · rename_i pc hpc
        split at h'
        · rename_i hc
          rcases List.mem_append.1 h' with hm | hm
          · refine ⟨a, pc, hmem a (by simp), hpc, by simpa using hc, ?_⟩
            by_cases hk : pc.kind = .pawn
            · simp only [hk, beq_self_eq_true, ite_true] at hm; exact Or.inl ⟨hk, hm⟩
            · have hk' : (pc.kind == Kind.pawn) = false := by
                rcases pc with ⟨c, k⟩; cases k <;> simp_all
              simp only [hk', Bool.false_eq_true, ite_false] at hm; exact Or.inr ⟨hk, hm⟩
          · exact ih (fun s hs => hmem s (by simp [hs])) hm
        · exact ih (fun s hs => hmem s (by simp [hs])) h'
      · exact ih (fun s hs => hmem s (by simp [hs])) h'
  · exact Or.inr h'

/-- Generated moves never land on a piece of the mover's colour. -/
theorem dst_not_own {p : Position} {m : Move} (h : m ∈ pseudoMoves p) :
    p.at m.dst = none ∨ ∃ q, p.at m.dst = some q ∧ q.color ≠ p.turn := by
  rcases pseudo_cases h with ⟨s, pc, -, -, hc, (⟨-, hm⟩ | ⟨-, hm⟩)⟩ | hm
  · rw [← hc]; exact pawn_not_own p s pc.color m hm
  · rw [← hc]; exact piece_not_own hm
  · exact Or.inl (castle_facts hm).1

/-- **A White move can only land on the Black king if the king is attacked.** -/
theorem capture_attacks {p : Position} {m : Move} (h : m ∈ pseudoMoves p) (hw : p.turn = .white)
    (hK : p.at m.dst = some ⟨.black, .king⟩) : attacked p m.dst .white = true := by
  have hK64 : m.dst < 64 := by
    rcases pseudo_cases h with ⟨s, pc, hs, hpc, hc, (⟨hk, hm⟩ | ⟨hk, hm⟩)⟩ | hm
    · rw [hc, hw] at hm; exact (pawn_white p s m hm).2.2.2
    · exact (tgts_kind p s pc m.dst (mem_pieceMoves hm).2.2).2
    · rw [(castle_facts hm).1] at hK; cases hK
  rcases pseudo_cases h with ⟨s, ⟨c, kd⟩, hs, hpc, hc, (⟨hk, hm⟩ | ⟨hk, hm⟩)⟩ | hm
  · simp only at hc hk; subst hk; rw [hc, hw] at hm
    have hsrc := (pawn_white p s m hm).2.2.1
    rcases pawn_cap_white p s m hm (by rw [hK]; simp) with hq | hq <;>
    obtain ⟨-, -, -, -, hf, hr, -⟩ := sqAt_some hq
    · apply attacked_of_pawn (df := 1) (Or.inr rfl) _ (by rw [hc, hw] at hpc; exact hpc)
      rw [hf, hr]; have : Chess.fileOf s + -1 + 1 = Chess.fileOf s := by omega
      rw [this]; have : Chess.rankOf s + 1 - 1 = Chess.rankOf s := by omega
      rw [this]; exact sqAt_self hs
    · apply attacked_of_pawn (df := -1) (Or.inl rfl) _ (by rw [hc, hw] at hpc; exact hpc)
      rw [hf, hr]; have : Chess.fileOf s + 1 + -1 = Chess.fileOf s := by omega
      rw [this]; have : Chess.rankOf s + 1 - 1 = Chess.rankOf s := by omega
      rw [this]; exact sqAt_self hs
  · obtain ⟨hsrc, -, htg⟩ := mem_pieceMoves hm
    simp only at hc; rw [hw] at hc; subst hc
    have hmv : mvOk p s m.dst = true := by
      unfold mvOk; rw [hpc]
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, List.contains_iff_mem, Bool.not_eq_true']
      refine ⟨⟨⟨by simp, hk⟩, htg⟩, ?_⟩
      unfold isWhite; rw [hK]; rfl
    have hne : s ≠ m.dst := by intro e; rw [e, hK] at hpc; cases hpc
    have hcl : ∀ z ∈ betw m.dst s, p.at z = none := fun z hz =>
      path_empty hs hmv z (betw_comm m.dst hK64 s hs z hz)
    exact att_of_clear hK64 hs hne (tgts_kind p s _ m.dst htg).1 hpc rfl rfl hcl
  · rw [(castle_facts hm).1] at hK; cases hK

/-- A castling move starts from the mover's king. -/
theorem castle_src_king {p : Position} {m : Move} (h : m ∈ castleMoves p) :
    p.at m.src = some ⟨p.turn, .king⟩ := by
  unfold castleMoves at h
  dsimp only at h
  have hww : (Color.white == Color.white) = true := rfl
  have hbw : (Color.black == Color.white) = false := rfl
  cases hturn : p.turn <;>
    simp only [hturn, hww, hbw, ite_true, ite_false, Bool.false_eq_true] at h <;>
    rcases List.mem_append.1 h with hq | hq <;>
    (split at hq
     · rename_i hcond
       simp only [List.mem_singleton] at hq; subst hq
       simp only [Bool.and_eq_true, beq_iff_eq] at hcond
       simp_all
     · simp at hq)

theorem castle_dst_lt {p : Position} {m : Move} (h : m ∈ castleMoves p) : m.dst < 64 := by
  unfold castleMoves at h
  dsimp only at h
  have hww : (Color.white == Color.white) = true := rfl
  have hbw : (Color.black == Color.white) = false := rfl
  cases hturn : p.turn <;>
    simp only [hturn, hww, hbw, ite_true, ite_false, Bool.false_eq_true] at h <;>
    rcases List.mem_append.1 h with hq | hq <;>
    (split at hq
     · simp only [List.mem_singleton] at hq; subst hq; decide
     · simp at hq)

/-- A move changes only the squares it writes to. -/
theorem play_at_other {p : Position} {m : Move} {pc : Piece} (hpc : p.at m.src = some pc) {u : Nat}
    (h1 : u ≠ m.src) (h2 : u ≠ m.dst)
    (h3 : (pc.kind == Kind.pawn && p.ep == some m.dst && p.at m.dst == none &&
        Chess.fileOf m.src != Chess.fileOf m.dst) = true →
        u ≠ (if (pc.color == Color.white) = true then m.dst - 8 else m.dst + 8))
    (h4 : (pc.kind == Kind.king && m.dst == m.src + 2) = true → u ≠ m.src + 3 ∧ u ≠ m.src + 1)
    (h5 : (pc.kind == Kind.king && m.src == m.dst + 2) = true → u ≠ m.src - 4 ∧ u ≠ m.src - 1) :
    (p.play m).at u = p.at u := by
  unfold Position.at
  rw [play_board_eq p m pc hpc]
  have base : ((p.board.set m.src none).set m.dst (some (placedOf pc m))).getD u none = p.board.getD u none := by
    rw [getD_set', getD_set']; simp [h1, h2]
  by_cases c4 : (pc.kind == Kind.king && m.dst == m.src + 2) = true
  · rw [if_pos c4]; have := h4 c4
    rw [getD_set', getD_set', if_neg (by omega), if_neg (by omega)]
    split
    · rename_i c3; rw [getD_set', if_neg (by have := h3 c3; omega), base]
    · exact base
  · rw [if_neg c4]
    by_cases c5 : (pc.kind == Kind.king && m.src == m.dst + 2) = true
    · rw [if_pos c5]; have := h5 c5
      rw [getD_set', getD_set', if_neg (by omega), if_neg (by omega)]
      split
      · rename_i c3; rw [getD_set', if_neg (by have := h3 c3; omega), base]
      · exact base
    · rw [if_neg c5]
      split
      · rename_i c3; rw [getD_set', if_neg (by have := h3 c3; omega), base]
      · exact base

theorem play_len (p : Position) (m : Move) : (p.play m).board.length = p.board.length := by
  unfold Position.play
  split
  · rfl
  · dsimp only; repeat' split
    all_goals simp

theorem play_turn {p : Position} {m : Move} {pc : Piece} (hpc : p.at m.src = some pc) :
    (p.play m).turn = pc.color.other := by
  unfold Position.play; rw [hpc]

/-- A king's move puts the king on the target square. -/
theorem play_at_dst_king {p : Position} {m : Move} {pc : Piece} (hpc : p.at m.src = some pc)
    (G : GenFacts p m pc) (hk : pc.kind = .king) (hlen : m.dst < p.board.length) :
    (p.play m).at m.dst = some pc := by
  have hpl : placedOf pc m = pc := by
    have := G.promo_np (by rw [hk]; decide); simp [placedOf, this]
  have hnp : (pc.kind == Kind.pawn) = false := by rw [hk]; rfl
  unfold Position.at
  rw [play_board_eq p m pc hpc, hpl]
  simp only [hnp, Bool.false_and, Bool.false_eq_true, ite_false]
  have base : ((p.board.set m.src none).set m.dst (some pc)).getD m.dst none = some pc := by
    rw [getD_set']; simp [hlen]
  split
  · rename_i c4
    simp only [Bool.and_eq_true, beq_iff_eq] at c4
    rw [getD_set', getD_set', if_neg (by omega), if_neg (by omega), base]
  · split
    · rename_i c5
      have h4 := (G.castle2 c5).1
      simp only [Bool.and_eq_true, beq_iff_eq] at c5
      rw [getD_set', getD_set', if_neg (by omega), if_neg (by omega), base]
    · exact base

/-- The invariant: a full board, a Black king somewhere, and (White to move) Black not in check. -/
structure BKInv (p : Position) : Prop where
  len : p.board.length = 64
  king : ∃ s, p.at s = some ⟨.black, .king⟩
  safe : p.turn = .white → inCheck p .black = false

theorem kingSq_some {p : Position} {s : Nat} (h : p.at s = some ⟨.black, .king⟩) (hs : s < 64) :
    ∃ K, kingSq p .black = some K ∧ p.at K = some ⟨.black, .king⟩ ∧ K < 64 := by
  unfold kingSq
  rcases hf : (List.range 64).find? (fun s => p.at s == some ⟨.black, .king⟩) with _ | K
  · rw [List.find?_eq_none] at hf
    have := hf s (List.mem_range.2 hs); simp [h] at this
  · have h1 := List.find?_some hf
    have h2 := List.mem_of_find?_eq_some hf
    exact ⟨K, rfl, by simpa using h1, List.mem_range.1 h2⟩

theorem bkinv_step {p : Position} {m : Move} (hI : BKInv p) (hm : m ∈ legalMoves p) :
    BKInv (p.play m) := by
  have hps := (List.mem_filter.1 hm).1
  have hleg := (List.mem_filter.1 hm).2
  obtain ⟨pc, G⟩ := gen_facts hps
  have hpc := G.at_src
  have hturn : (p.play m).turn = p.turn.other := by rw [play_turn hpc, G.colour]
  refine ⟨by rw [play_len]; exact hI.len, ?_, ?_⟩
  · -- a Black king is still on the board
    obtain ⟨s0, hs0⟩ := hI.king
    have hs64 : s0 < 64 := by have := lt_of_getD_some hs0; rw [hI.len] at this; exact this
    cases hcol : p.turn with
    | white =>
      -- White moved: the first Black king is not attacked, so it was not captured
      have hsafe := hI.safe hcol
      obtain ⟨K, hKs, hK, hK64⟩ := kingSq_some hs0 hs64
      have hnatt : attacked p K .white = false := by
        unfold inCheck at hsafe; rw [hKs] at hsafe; simpa [Color.other] using hsafe
      refine ⟨K, ?_⟩
      rw [play_at_other hpc]
      · exact hK
      · intro e
        have hh : (⟨.black, .king⟩ : Piece) = pc := by rw [← e, hK] at hpc; exact Option.some.inj hpc
        have := G.colour; rw [← hh, hcol] at this; cases this
      · intro e
        have := capture_attacks hps hcol (by rw [← e]; exact hK)
        rw [← e, hnatt] at this; cases this
      · intro c3 e
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at c3
        obtain ⟨⟨⟨hpk, -⟩, hdn⟩, hfl⟩ := c3
        rcases pseudo_cases hps with ⟨s, pc', hs, hpc', hc', (⟨hk', hmv⟩ | ⟨hk', hmv⟩)⟩ | hmv
        · have hsrc : m.src = s := by
            rw [hc', hcol] at hmv; exact (pawn_white p s m hmv).2.2.1
          subst hsrc; rw [hpc] at hpc'; cases hpc'
          have hv := pawn_ep p m.src pc.color m hmv (by simpa using hdn) hfl
          rw [← e, hK] at hv; simp at hv
        · have := (mem_pieceMoves hmv).1; subst this; rw [hpc] at hpc'; cases hpc'; exact hk' hpk
        · have := castle_src_king hmv; rw [hpc] at this
          have hh := Option.some.inj this; rw [hh] at hpk; cases hpk
      · intro c4
        obtain ⟨h3, hr⟩ := G.castle1 c4
        have he := (castle_facts (by
          rcases pseudo_cases hps with ⟨s, pc', hs, hpc', hc', (⟨hk', hmv⟩ | ⟨hk', hmv⟩)⟩ | hmv
          · simp only [Bool.and_eq_true, beq_iff_eq] at c4
            have := (pawn_white p s m (by rw [hc', hcol] at hmv; exact hmv)).2.2.1
            subst this; rw [hpc] at hpc'; cases hpc'; rw [c4.1] at hk'; cases hk'
          · simp only [Bool.and_eq_true, beq_iff_eq] at c4
            obtain ⟨hsrc, -, htg⟩ := mem_pieceMoves hmv; subst hsrc; rw [hpc] at hpc'; cases hpc'
            rcases pc with ⟨c, kd⟩; simp only at c4; obtain ⟨rfl, hd⟩ := c4
            simp only [tgts] at htg; exact absurd hd (king_not_two htg).1
          · exact hmv)).2.1
        simp only [Bool.and_eq_true, beq_iff_eq] at c4
        have h1 := he c4.2
        constructor
        · intro e; rw [← e, hK] at hr; simp at hr
        · intro e; rw [← e, hK] at h1; cases h1
      · intro c5
        obtain ⟨h4, hr⟩ := G.castle2 c5
        have he := (castle_facts (by
          rcases pseudo_cases hps with ⟨s, pc', hs, hpc', hc', (⟨hk', hmv⟩ | ⟨hk', hmv⟩)⟩ | hmv
          · simp only [Bool.and_eq_true, beq_iff_eq] at c5
            have := (pawn_white p s m (by rw [hc', hcol] at hmv; exact hmv)).2.2.1
            subst this; rw [hpc] at hpc'; cases hpc'; rw [c5.1] at hk'; cases hk'
          · simp only [Bool.and_eq_true, beq_iff_eq] at c5
            obtain ⟨hsrc, -, htg⟩ := mem_pieceMoves hmv; subst hsrc; rw [hpc] at hpc'; cases hpc'
            rcases pc with ⟨c, kd⟩; simp only at c5; obtain ⟨rfl, hd⟩ := c5
            simp only [tgts] at htg; exact absurd hd (king_not_two htg).2
          · exact hmv)).2.2
        simp only [Bool.and_eq_true, beq_iff_eq] at c5
        have h1 := he c5.2
        constructor
        · intro e; rw [← e, hK] at hr; simp at hr
        · intro e; rw [← e, hK] at h1; cases h1
    | black =>
      have hcolpc : pc.color = .black := by rw [G.colour, hcol]
      have castle_of : ∀ (hk : pc.kind = .king), (m.dst = m.src + 2 ∨ m.src = m.dst + 2) → m ∈ castleMoves p := by
        intro hk hd
        rcases pseudo_cases hps with ⟨s, pc', hs, hpc', hc', (⟨hk', hmv⟩ | ⟨hk', hmv⟩)⟩ | hmv
        · have := pawn_black_src p s m (by rw [hc', hcol] at hmv; exact hmv)
          subst this; rw [hpc] at hpc'; cases hpc'; rw [hk] at hk'; cases hk'
        · obtain ⟨hsrc, -, htg⟩ := mem_pieceMoves hmv; subst hsrc; rw [hpc] at hpc'; cases hpc'
          rcases pc with ⟨c, kd⟩; simp only at hk; subst hk
          simp only [tgts] at htg
          rcases hd with hd | hd
          · exact absurd hd (king_not_two htg).1
          · exact absurd hd (king_not_two htg).2
        · exact hmv
      by_cases hsrc : m.src = s0
      · -- the king itself moved
        subst hsrc
        rw [hpc] at hs0; have hpk : pc = ⟨.black, .king⟩ := Option.some.inj hs0
        have hdst : m.dst < 64 := by
          rcases pseudo_cases hps with ⟨s, pc', hs, hpc', hc', (⟨hk', hmv⟩ | ⟨hk', hmv⟩)⟩ | hmv
          · have := pawn_black_src p s m (by rw [hc', hcol] at hmv; exact hmv)
            subst this; rw [hpc, hpk] at hpc'; cases hpc'; cases hk'
          · exact (tgts_kind p s pc' m.dst (mem_pieceMoves hmv).2.2).2
          · exact castle_dst_lt hmv
        refine ⟨m.dst, ?_⟩
        rw [play_at_dst_king hpc G (by rw [hpk]) (by rw [hI.len]; exact hdst), hpk]
      · refine ⟨s0, ?_⟩
        rw [play_at_other hpc (Ne.symm hsrc)]
        · exact hs0
        · intro e
          rcases dst_not_own hps with h | ⟨q, hq, hqc⟩
          · rw [← e, hs0] at h; cases h
          · rw [← e, hs0] at hq; cases hq; rw [hcol] at hqc; exact hqc rfl
        · intro c3 e
          simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at c3
          obtain ⟨⟨⟨hpk, -⟩, hdn⟩, hfl⟩ := c3
          rcases pseudo_cases hps with ⟨s, pc', hs, hpc', hc', (⟨hk', hmv⟩ | ⟨hk', hmv⟩)⟩ | hmv
          · have hs' : m.src = s := pawn_black_src p s m (by rw [hc', hcol] at hmv; exact hmv)
            subst hs'; rw [hpc] at hpc'; cases hpc'
            have hv := pawn_ep p m.src pc.color m hmv (by simpa using hdn) hfl
            rw [← e, hs0] at hv; simp at hv
          · have := (mem_pieceMoves hmv).1; subst this; rw [hpc] at hpc'; cases hpc'; exact hk' hpk
          · have := castle_src_king hmv; rw [hpc] at this
            have hh := Option.some.inj this; rw [hh] at hpk; cases hpk
        · intro c4
          obtain ⟨h3, hr⟩ := G.castle1 c4
          simp only [Bool.and_eq_true, beq_iff_eq] at c4
          have h1 := (castle_facts (castle_of c4.1 (Or.inl c4.2))).2.1 c4.2
          constructor
          · intro e; rw [← e, hs0] at hr; simp at hr
          · intro e; rw [← e, hs0] at h1; cases h1
        · intro c5
          obtain ⟨h4, hr⟩ := G.castle2 c5
          simp only [Bool.and_eq_true, beq_iff_eq] at c5
          have h1 := (castle_facts (castle_of c5.1 (Or.inr c5.2))).2.2 c5.2
          constructor
          · intro e; rw [← e, hs0] at hr; simp at hr
          · intro e; rw [← e, hs0] at h1; cases h1
  · intro hw
    rw [hturn] at hw
    cases hcol : p.turn with
    | white => rw [hcol] at hw; cases hw
    | black => rw [hcol] at hleg; simpa using hleg

theorem reachable_bkinv {g : Game} (h : Reachable g) : BKInv g.pos := by
  induction h with
  | start =>
    refine ⟨by decide +kernel, ⟨60, by decide +kernel⟩, fun _ => by decide +kernel⟩
  | step _ _ hm ih => exact bkinv_step ih hm

/-- **In every reachable position with White to move, the Black king stands on some
    square `K` that White does not attack.** -/
theorem reachable_case {g : Game} (h : Reachable g) (hw : g.pos.turn = .white) :
    ∃ K, CaseK g.pos K := by
  have hI := reachable_bkinv h
  obtain ⟨s0, hs0⟩ := hI.king
  have hs64 : s0 < 64 := by have := lt_of_getD_some hs0; rw [hI.len] at this; exact this
  obtain ⟨K, hKs, hK, hK64⟩ := kingSq_some hs0 hs64
  have hsafe := hI.safe hw
  have hnatt : attacked g.pos K .white = false := by
    unfold inCheck at hsafe; rw [hKs] at hsafe; simpa [Color.other] using hsafe
  exact ⟨K, reachable_admissible h, hK64, hK, hnatt⟩

end Bound
