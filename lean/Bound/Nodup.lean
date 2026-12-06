import Bound.Faithful
/-!
# No square is listed twice among a piece's targets
-/
namespace Bound
open Chess

set_option maxRecDepth 100000 in
theorem jumps_nodup : ∀ s < 64, (jumps s knightOffs).Nodup ∧ (jumps s kingOffs).Nodup := by
  decide +kernel

theorem go_nodup (p : Position) {d : Int × Int} (hd : d ∈ rookDirs ++ bishopDirs) :
    ∀ n f r, (slide.go p d n f r).Nodup := by
  intro n
  induction n with
  | zero => intro f r; simp [slide.go]
  | succ n ih =>
    intro f r
    simp only [slide.go]
    split
    · simp
    · rename_i u hu
      split
      · refine List.nodup_cons.2 ⟨?_, ih _ _⟩
        intro hm
        obtain ⟨j, hj1, -, hsq, -⟩ := go_mem p d n _ _ u hm
        obtain ⟨-, -, -, -, hf1, hr1, -⟩ := sqAt_some hu
        obtain ⟨-, -, -, -, hf2, hr2, -⟩ := sqAt_some hsq
        simp only [rookDirs, bishopDirs, List.cons_append, List.nil_append, List.mem_cons,
          List.mem_nil_iff, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          dsimp only at hf1 hr1 hf2 hr2 <;> omega
      · simp

theorem slide_disjoint {p : Position} {s t : Nat} {d e : Int × Int}
    (hd : d ∈ rookDirs ++ bishopDirs) (he : e ∈ rookDirs ++ bishopDirs)
    (h1 : t ∈ slide p s d) (h2 : t ∈ slide p s e) : d = e := by
  obtain ⟨j, hj1, -, -, hf1, hr1, -⟩ := slide_step h1
  obtain ⟨i, hi1, -, -, hf2, hr2, -⟩ := slide_step h2
  simp only [rookDirs, bishopDirs, List.cons_append, List.nil_append, List.mem_cons,
    List.mem_nil_iff, or_false] at hd he
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | (dsimp only at hf1 hr1 hf2 hr2; omega)

theorem slides_nodup (p : Position) (s : Nat) :
    ∀ L : List (Int × Int), L.Nodup → (∀ d ∈ L, d ∈ rookDirs ++ bishopDirs) →
      (slides p s L).Nodup := by
  intro L
  induction L with
  | nil => intro _ _; simp [slides]
  | cons d L ih =>
    intro hnd hsub
    have hnd' := List.nodup_cons.1 hnd
    simp only [slides, List.foldr_cons]
    refine List.nodup_append.2 ⟨go_nodup p (hsub d (by simp)) _ _ _, ?_, ?_⟩
    · exact ih hnd'.2 (fun e he => hsub e (by simp [he]))
    · intro a ha b hb hab
      subst hab
      obtain ⟨e, heL, hae⟩ := (mem_slides _ _ _ _).1 hb
      have := slide_disjoint (hsub d (by simp)) (hsub e (by simp [heL])) ha hae
      subst this; exact hnd'.1 heL

theorem tgts_nodup (p : Position) {s : Nat} (hs : s < 64) (pc : Piece) : (tgts p s pc).Nodup := by
  rcases pc with ⟨c, k⟩
  cases k with
  | pawn => simp [tgts]
  | knight => exact (jumps_nodup s hs).1
  | king => exact (jumps_nodup s hs).2
  | rook => exact slides_nodup p s _ (by decide) (fun d hd => List.mem_append_left _ hd)
  | bishop => exact slides_nodup p s _ (by decide) (fun d hd => List.mem_append_right _ hd)
  | queen => exact slides_nodup p s _ (by decide) (fun d hd => hd)

/-- A list without repeats, all of whose entries lie in `L` and score 1, is
    no longer than the total score of `L`. -/
theorem length_le_lsum (g : Nat → Int) : ∀ (L M : List Nat), L.Nodup → M.Nodup →
    (∀ a ∈ M, a ∈ L ∧ g a = 1) → (∀ a ∈ L, 0 ≤ g a) → (M.length : Int) ≤ lsum L g := by
  intro L
  induction L with
  | nil =>
    intro M _ _ hM _
    cases M with
    | nil => simp [lsum]
    | cons a M => exact absurd (hM a (by simp)).1 (by simp)
  | cons a L ih =>
    intro M hL hM hMs hg
    have hL' := List.nodup_cons.1 hL
    simp only [lsum_cons]
    by_cases ha : a ∈ M
    · have hlen := List.length_erase_of_mem ha
      have hE : ((M.erase a).length : Int) ≤ lsum L g := by
        apply ih (M.erase a) hL'.2 (hM.erase a)
        · intro b hb
          have hb' := (List.Nodup.mem_erase_iff hM).1 hb
          obtain ⟨hbL, hb1⟩ := hMs b hb'.2
          simp only [List.mem_cons] at hbL
          rcases hbL with rfl | hbL
          · exact absurd rfl hb'.1
          · exact ⟨hbL, hb1⟩
        · intro b hb; exact hg b (by simp [hb])
      have g1 := (hMs a ha).2
      have hpos : 0 < M.length := List.length_pos_of_mem ha
      omega
    · have := ih M hL'.2 hM (fun b hb => by
          obtain ⟨hbL, hb1⟩ := hMs b hb
          simp only [List.mem_cons] at hbL
          rcases hbL with rfl | hbL
          · exact absurd hb ha
          · exact ⟨hbL, hb1⟩) (fun b hb => hg b (by simp [hb]))
      have := hg a (by simp)
      omega

end Bound
