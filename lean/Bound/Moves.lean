import Bound.Values
/-!
# Where a piece's moves go

Each target of a White piece lies in the right geometric relation to its
square, so the piece's kind is one of `kindsFor s t`; and a slider that
reaches a square also reaches the one before it.
-/
namespace Bound
open Chess

theorem slide_step {p : Position} {s : Nat} {d : Int × Int} {t : Nat} (h : t ∈ slide p s d) :
    ∃ j : Nat, 1 ≤ j ∧ j ≤ 7 ∧ t < 64 ∧
      Chess.fileOf t = Chess.fileOf s + j * d.1 ∧ Chess.rankOf t = Chess.rankOf s + j * d.2 ∧
      ∀ i : Nat, 1 ≤ i → i < j →
        ∃ u, sqAt (Chess.fileOf s + i * d.1) (Chess.rankOf s + i * d.2) = some u ∧ p.at u = none := by
  have h' : t ∈ slide.go p d 7 (Chess.fileOf s) (Chess.rankOf s) := h
  obtain ⟨j, hj1, hj7, hsq, hb⟩ := go_mem p d 7 _ _ t h'
  obtain ⟨-, -, -, -, hf, hr, ht⟩ := sqAt_some hsq
  exact ⟨j, hj1, hj7, ht, hf, hr, hb⟩

theorem slide_rook {p : Position} {s : Nat} {d : Int × Int} {t : Nat}
    (hd : d ∈ rookDirs) (h : t ∈ slide p s d) :
    s ≠ t ∧ (Chess.fileOf t - Chess.fileOf s = 0 ∨ Chess.rankOf t - Chess.rankOf s = 0) := by
  obtain ⟨j, hj1, -, ht, hf, hr, -⟩ := slide_step h
  simp only [rookDirs, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl <;> simp at hf hr <;>
    exact ⟨fun e => by subst e; omega, by omega⟩

theorem slide_bishop {p : Position} {s : Nat} {d : Int × Int} {t : Nat}
    (hd : d ∈ bishopDirs) (h : t ∈ slide p s d) :
    s ≠ t ∧ ¬ (Chess.fileOf t - Chess.fileOf s = 0 ∨ Chess.rankOf t - Chess.rankOf s = 0) ∧
      (Chess.fileOf t - Chess.fileOf s).natAbs = (Chess.rankOf t - Chess.rankOf s).natAbs := by
  obtain ⟨j, hj1, -, ht, hf, hr, -⟩ := slide_step h
  simp only [bishopDirs, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl <;> simp at hf hr <;>
    refine ⟨fun e => by subst e; omega, by omega, ?_⟩ <;> omega

theorem jump_geo {s t : Nat} {o : Int × Int}
    (h : sqAt (Chess.fileOf s + o.1) (Chess.rankOf s + o.2) = some t) :
    Chess.fileOf t - Chess.fileOf s = o.1 ∧ Chess.rankOf t - Chess.rankOf s = o.2 ∧ t < 64 := by
  obtain ⟨-, -, -, -, hf, hr, ht⟩ := sqAt_some h
  exact ⟨by omega, by omega, ht⟩

theorem ne_of_off {s t : Nat} {a b : Int} (hx : Chess.fileOf t - Chess.fileOf s = a)
    (hy : Chess.rankOf t - Chess.rankOf s = b) (h : a ≠ 0 ∨ b ≠ 0) : s ≠ t := by
  intro e; subst e; omega

/-- The kind of a White piece always fits the geometry of its move. -/
theorem tgts_kind (p : Position) (s : Nat) (pc : Piece) (t : Nat) (ht : t ∈ tgts p s pc) :
    kidx pc.kind ∈ kindsFor s t ∧ t < 64 := by
  rcases pc with ⟨c, k⟩
  cases k with
  | pawn => simp [tgts] at ht
  | knight =>
    simp only [tgts] at ht
    obtain ⟨o, ho, hsq⟩ := (mem_jumps _ _ _).1 ht
    obtain ⟨hx, hy, hlt⟩ := jump_geo hsq
    refine ⟨?_, hlt⟩
    simp only [knightOffs, List.mem_cons, List.mem_nil_iff, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at hx hy <;>
      exact knight_in_kindsFor (ne_of_off hx hy (by decide)) (by rw [hx, hy]; decide)
  | king =>
    simp only [tgts] at ht
    obtain ⟨o, ho, hsq⟩ := (mem_jumps _ _ _).1 ht
    obtain ⟨hx, hy, hlt⟩ := jump_geo hsq
    refine ⟨?_, hlt⟩
    simp only [kingOffs, List.mem_cons, List.mem_nil_iff, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at hx hy <;>
      exact king_in_kindsFor (ne_of_off hx hy (by decide)) (by rw [hx, hy]; decide)
  | rook =>
    simp only [tgts] at ht
    obtain ⟨d, hd, hs⟩ := (mem_slides _ _ _ _).1 ht
    obtain ⟨hne, hst⟩ := slide_rook hd hs
    exact ⟨(straight_in_kindsFor hne hst).2, (slide_step hs).choose_spec.2.2.1⟩
  | bishop =>
    simp only [tgts] at ht
    obtain ⟨d, hd, hs⟩ := (mem_slides _ _ _ _).1 ht
    obtain ⟨hne, hn, hdg⟩ := slide_bishop hd hs
    exact ⟨(diag_in_kindsFor hne hn hdg).2, (slide_step hs).choose_spec.2.2.1⟩
  | queen =>
    simp only [tgts] at ht
    obtain ⟨d, hd, hs⟩ := (mem_slides _ _ _ _).1 ht
    refine ⟨?_, (slide_step hs).choose_spec.2.2.1⟩
    rcases List.mem_append.1 hd with hd | hd
    · obtain ⟨hne, hst⟩ := slide_rook hd hs
      exact (straight_in_kindsFor hne hst).1
    · obtain ⟨hne, hn, hdg⟩ := slide_bishop hd hs
      exact (diag_in_kindsFor hne hn hdg).1

theorem mvOk_spec {p : Position} {s t : Nat} (h : mvOk p s t = true) :
    ∃ pc, p.at s = some pc ∧ pc.color = .white ∧ pc.kind ≠ .pawn ∧ t ∈ tgts p s pc ∧ isWhite p t = false := by
  unfold mvOk at h
  split at h
  · rename_i pc hpc
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, List.contains_iff_mem,
      Bool.not_eq_true'] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    exact ⟨pc, hpc, h1, h2, h3, h4⟩
  · simp at h

end Bound
