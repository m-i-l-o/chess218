import Bound.PlayCount
/-!
# Facts about the moves `pseudoMoves` generates
-/
namespace Bound
open Chess

theorem mem_pieceMoves {p : Position} {s : Nat} {pc : Piece} {m : Move} (h : m ∈ pieceMoves p s pc) :
    m.src = s ∧ m.promo = none ∧ m.dst ∈ tgts p s pc := by
  rw [pieceMoves_eq] at h
  obtain ⟨t, ht, hm⟩ := List.mem_filterMap.1 h
  split at hm
  · split at hm
    · simp at hm
    · simp only [Option.some.injEq] at hm; subst hm; exact ⟨rfl, rfl, ht⟩
  · simp only [Option.some.injEq] at hm; subst hm; exact ⟨rfl, rfl, ht⟩


theorem sqAt_rank {f r : Int} {t : Nat} (h : sqAt f r = some t) : Chess.rankOf t = r ∧ t < 64 :=
  ⟨(sqAt_some h).2.2.2.2.2.1, (sqAt_some h).2.2.2.2.2.2⟩

set_option maxHeartbeats 4000000 in
theorem pawn_white (p : Position) (s : Nat) : ∀ x ∈ pawnMoves p s .white,
    (x.promo = none ∨ x.promo = some .queen ∨ x.promo = some .rook ∨
      x.promo = some .bishop ∨ x.promo = some .knight) ∧ Chess.rankOf s + 1 ≤ Chess.rankOf x.dst ∧
      x.src = s ∧ x.dst < 64 := by
  unfold pawnMoves
  simp only [List.foldr_cons, List.foldr_nil, List.forall_mem_append, beq_self_eq_true, ite_true,
    Int.mul_one]
  rcases h1 : sqAt (Chess.fileOf s) (Chess.rankOf s + 1) with _ | t1 <;>
  rcases h2 : sqAt (Chess.fileOf s) (Chess.rankOf s + 2) with _ | t2 <;>
  rcases h3 : sqAt (Chess.fileOf s + -1) (Chess.rankOf s + 1) with _ | t3 <;>
  rcases h4 : sqAt (Chess.fileOf s + 1) (Chess.rankOf s + 1) with _ | t4 <;>
  dsimp only <;>
  (try have r1 := sqAt_rank h1) <;> (try have r2 := sqAt_rank h2) <;>
  (try have r3 := sqAt_rank h3) <;> (try have r4 := sqAt_rank h4) <;>
  repeat' (first | split | apply And.intro)
  all_goals simp
  all_goals (try simp only [beq_iff_eq] at *)
  all_goals omega

set_option maxHeartbeats 4000000 in
theorem pawn_black_src (p : Position) (s : Nat) : ∀ x ∈ pawnMoves p s .black, x.src = s := by
  unfold pawnMoves
  have hb : (Color.black == Color.white) = false := rfl
  simp only [List.foldr_cons, List.foldr_nil, List.forall_mem_append, hb, Bool.false_eq_true, ite_false]
  repeat' (first | split | apply And.intro)
  all_goals simp

theorem king_not_two {s t : Nat} (h : t ∈ jumps s kingOffs) : t ≠ s + 2 ∧ s ≠ t + 2 := by
  obtain ⟨o, ho, hsq⟩ := (mem_jumps _ _ _).1 h
  obtain ⟨hx, hy, -⟩ := jump_geo hsq
  simp only [kingOffs, List.mem_cons, List.mem_nil_iff, or_false] at ho
  simp only [Chess.fileOf, Chess.rankOf] at hx hy
  constructor <;> intro e <;> subst e <;>
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hx hy <;> omega

theorem bishop_colour {p : Position} {s t : Nat} {pc : Piece} (hk : pc.kind = .bishop)
    (h : t ∈ tgts p s pc) : (t % 8 + t / 8) % 2 = (s % 8 + s / 8) % 2 := by
  rcases pc with ⟨c, k⟩
  simp only at hk; subst hk
  simp only [tgts] at h
  obtain ⟨d, hd, hs⟩ := (mem_slides _ _ _ _).1 h
  obtain ⟨-, -, hdg⟩ := slide_bishop hd hs
  simp only [Chess.fileOf, Chess.rankOf] at hdg
  omega

/-- Everything the material argument needs about a generated move. -/
structure GenFacts (p : Position) (m : Move) (pc : Piece) : Prop where
  at_src : p.at m.src = some pc
  colour : pc.color = p.turn
  src_lt : m.src < 64
  promo_np : pc.kind ≠ .pawn → m.promo = none
  promo_ok : pc.color = .white → (m.promo = none ∨ m.promo = some .queen ∨ m.promo = some .rook ∨
             m.promo = some .bishop ∨ m.promo = some .knight)
  bishop : pc.kind = .bishop → (m.dst % 8 + m.dst / 8) % 2 = (m.src % 8 + m.src / 8) % 2
  pawn_up : pc.kind = .pawn → pc.color = .white → 8 ≤ m.dst
  pawn_dst : pc.kind = .pawn → pc.color = .white → m.dst < 64
  castle1 : (pc.kind == .king && m.dst == m.src + 2) = true →
            m.src + 3 < 64 ∧ p.at (m.src + 3) = some ⟨pc.color, .rook⟩
  castle2 : (pc.kind == .king && m.src == m.dst + 2) = true →
            4 ≤ m.src ∧ p.at (m.src - 4) = some ⟨pc.color, .rook⟩

theorem castle_gen {p : Position} {m : Move} (h : m ∈ castleMoves p) : ∃ pc, GenFacts p m pc := by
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
       first
       | (obtain ⟨⟨⟨⟨⟨⟨⟨-, hhome⟩, hrook⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hcond
          exact ⟨⟨_, .king⟩, hhome, hturn.symm, by decide, fun _ => rfl, fun _ => Or.inl rfl,
            fun h' => by simp at h', fun h' _ => by simp at h', fun h' _ => by simp at h',
            fun _ => ⟨by decide, by simpa using hrook⟩, fun h' => by simp at h'⟩)
       | (obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, hhome⟩, hrook⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hcond
          exact ⟨⟨_, .king⟩, hhome, hturn.symm, by decide, fun _ => rfl, fun _ => Or.inl rfl,
            fun h' => by simp at h', fun h' _ => by simp at h', fun h' _ => by simp at h',
            fun h' => by simp at h', fun _ => ⟨by decide, by simpa using hrook⟩⟩)
     · simp at hq)

theorem gen_facts {p : Position} {m : Move} (h : m ∈ pseudoMoves p) : ∃ pc, GenFacts p m pc := by
  unfold pseudoMoves at h
  rcases List.mem_append.1 h with h' | h'
  · clear h
    have hmem : ∀ s ∈ List.range 64, s < 64 := fun s hs => List.mem_range.1 hs
    generalize List.range 64 = L at hmem h'
    induction L with
    | nil => simp at h'
    | cons a L ih =>
      have h := h'
      clear h'
      simp only [List.foldr_cons] at h
      split at h
      · rename_i pc hpc
        split at h
        · rename_i hc
          rcases List.mem_append.1 h with hm | hm
          · have ha := hmem a (by simp)
            have hcol : pc.color = p.turn := by simpa using hc
            refine ⟨pc, ?_⟩
            by_cases hk : pc.kind = .pawn
            · simp only [hk, beq_self_eq_true, ite_true] at hm
              have hkb : (pc.kind == Kind.king) = false := by rw [hk]; rfl
              rcases pc with ⟨c, k⟩
              simp only at hk hcol hm hkb ⊢
              subst hk
              cases c with
              | white =>
                obtain ⟨hpr, hup, hs, hd⟩ := pawn_white p a m hm
                subst hs
                refine ⟨hpc, hcol, ha, fun h' => absurd rfl h', fun _ => hpr, fun h' => by simp at h',
                  fun _ _ => ?_, fun _ _ => hd, fun h' => by simp [hkb] at h', fun h' => by simp [hkb] at h'⟩
                simp only [Chess.rankOf] at hup; omega
              | black =>
                have hs := pawn_black_src p a m hm
                subst hs
                exact ⟨hpc, hcol, ha, fun h' => absurd rfl h', fun h' => by simp at h', fun h' => by simp at h',
                  fun _ h' => by simp at h', fun _ h' => by simp at h', fun h' => by simp [hkb] at h',
                  fun h' => by simp [hkb] at h'⟩
            · have hk' : (pc.kind == Kind.pawn) = false := by
                rcases pc with ⟨c, k⟩; cases k <;> simp_all
              simp only [hk', Bool.false_eq_true, ite_false] at hm
              obtain ⟨hs, hpr, ht⟩ := mem_pieceMoves hm
              subst hs
              have hd := (tgts_kind p m.src pc m.dst ht).2
              refine ⟨hpc, hcol, ha, fun _ => hpr, fun _ => Or.inl hpr, fun hb => bishop_colour hb ht,
                fun h' => absurd h' hk, fun h' => absurd h' hk, ?_, ?_⟩
              · intro hc1
                have hking : pc.kind = .king := by simp at hc1; exact hc1.1
                have hd2 : m.dst = m.src + 2 := by simp at hc1; exact hc1.2
                rcases pc with ⟨c, k⟩
                simp only at hking; subst hking
                exact absurd hd2 (king_not_two ht).1
              · intro hc2
                have hking : pc.kind = .king := by simp at hc2; exact hc2.1
                have hd2 : m.src = m.dst + 2 := by simp at hc2; exact hc2.2
                rcases pc with ⟨c, k⟩
                simp only at hking; subst hking
                exact absurd hd2 (king_not_two ht).2
          · exact ih (fun s hs => hmem s (by simp [hs])) hm
        · exact ih (fun s hs => hmem s (by simp [hs])) h
      · exact ih (fun s hs => hmem s (by simp [hs])) h
  · -- castling
    clear h
    exact castle_gen h'

end Bound
