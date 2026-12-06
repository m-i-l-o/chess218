import Bound.Prefix
/-!
# The direction rule

Along any line out of a square `t`, at most one White piece can move onto `t`
(the nearest piece blocks everything behind it), and none can if a White
piece already stands on `t`.
-/
namespace Bound
open Chess

set_option maxRecDepth 100000 in
theorem ray_nodup : ∀ t < 64, ∀ d < 8, (ray t (dirs.getD d (0,0))).Nodup := by decide +kernel

theorem mem_ray {t s : Nat} {D : Int × Int} (h : s ∈ ray t D) :
    ∃ k : Nat, k < 7 ∧ s < 64 ∧
      Chess.fileOf s = Chess.fileOf t + D.1 * ((k : Int) + 1) ∧
      Chess.rankOf s = Chess.rankOf t + D.2 * ((k : Int) + 1) := by
  unfold ray at h
  obtain ⟨k, hk, hs⟩ := List.mem_filterMap.1 h
  simp only at hs
  split at hs
  · rename_i hc
    obtain ⟨h1, h2, h3, h4⟩ := hc
    simp only [Option.some.injEq] at hs
    have hq := sqAt_of h1 h2 h3 h4
    rw [hs] at hq
    obtain ⟨-, -, -, -, hf, hr, hlt⟩ := sqAt_some hq
    exact ⟨k, List.mem_range.1 hk, hlt, hf, hr⟩
  · simp at hs

/-- Two different squares on the same line out of `t` cannot both send a
    White piece to `t`: the nearer one is in the farther one's way. -/
theorem ray_block {p : Position} {t s1 s2 : Nat} {D : Int × Int} (hD : D ∈ dirs)
    {k1 k2 : Nat} (hk : k1 < k2) (hs1 : s1 < 64)
    (hf1 : Chess.fileOf s1 = Chess.fileOf t + D.1 * ((k1 : Int) + 1))
    (hr1 : Chess.rankOf s1 = Chess.rankOf t + D.2 * ((k1 : Int) + 1))
    (hf2 : Chess.fileOf s2 = Chess.fileOf t + D.1 * ((k2 : Int) + 1))
    (hr2 : Chess.rankOf s2 = Chess.rankOf t + D.2 * ((k2 : Int) + 1))
    (h1 : mvOk p s1 t = true) (h2 : mvOk p s2 t = true) : False := by
  obtain ⟨pc1, hpc1, -, -, -, -⟩ := mvOk_spec h1
  obtain ⟨pc2, hpc2, hw2, hk2, htg, -⟩ := mvOk_spec h2
  simp only [dirs, List.mem_cons, List.mem_nil_iff, or_false] at hD
  rcases pc2 with ⟨c, k⟩
  cases k with
  | pawn => exact hk2 rfl
  | knight =>
    simp only [tgts] at htg
    obtain ⟨o, ho, hsq⟩ := (mem_jumps _ _ _).1 htg
    obtain ⟨hx, hy, -⟩ := jump_geo hsq
    simp only [knightOffs, List.mem_cons, List.mem_nil_iff, or_false] at ho
    rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp only at hx hy hf2 hr2 <;> omega
  | king =>
    simp only [tgts] at htg
    obtain ⟨o, ho, hsq⟩ := (mem_jumps _ _ _).1 htg
    obtain ⟨hx, hy, -⟩ := jump_geo hsq
    simp only [kingOffs, List.mem_cons, List.mem_nil_iff, or_false] at ho
    rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp only at hx hy hf2 hr2 <;> omega
  | rook | bishop | queen =>
    obtain ⟨E, hE, hst, -⟩ := tgts_slider htg (by simp)
    obtain ⟨i, hi1, -, -, hft, hrt, hb⟩ := slide_step hst
    simp only [rookDirs, bishopDirs, List.cons_append, List.nil_append, List.mem_cons,
      List.mem_nil_iff, or_false] at hE
    rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp only at hft hrt hf2 hr2 hf1 hr1 <;>
      first
      | omega
      | (obtain ⟨u, hu, he⟩ := hb (k2 - k1) (by omega) (by omega)
         obtain ⟨-, -, -, -, hfu, hru, hul⟩ := sqAt_some hu
         dsimp only at hfu hru
         have : u = s1 := sq_ext hul hs1 (by omega) (by omega)
         subst this
         rw [he] at hpc1
         cases hpc1)

theorem lsum_zero (L : List Nat) : lsum L (fun _ => (0 : Int)) = 0 := by
  induction L with
  | nil => rfl
  | cons c L ih => simp only [lsum_cons, ih]; omega

theorem lsum_le_one {L : List Nat} {g : Nat → Int} (hnd : L.Nodup)
    (h0 : ∀ a ∈ L, 0 ≤ g a) (h1 : ∀ a ∈ L, g a ≤ 1)
    (hu : ∀ a ∈ L, ∀ b ∈ L, g a = 1 → g b = 1 → a = b) : lsum L g ≤ 1 := by
  induction L with
  | nil => simp [lsum]
  | cons a L ih =>
    simp only [lsum_cons]
    have hnd' := List.nodup_cons.1 hnd
    by_cases ha : g a = 1
    · have : lsum L g = 0 := by
        have hz : ∀ b ∈ L, g b = 0 := by
          intro b hb
          have := h0 b (by simp [hb]); have := h1 b (by simp [hb])
          by_cases hb1 : g b = 1
          · have := hu a (by simp) b (by simp [hb]) ha hb1
            subst this; exact absurd hb hnd'.1
          · omega
        rw [lsum_congr hz]; exact lsum_zero L
      omega
    · have := h0 a (by simp); have := h1 a (by simp)
      have := ih hnd'.2 (fun b hb => h0 b (by simp [hb])) (fun b hb => h1 b (by simp [hb]))
        (fun b hb c hc => hu b (by simp [hb]) c (by simp [hc]))
      omega

theorem lsum_range6 (g : Nat → Int) :
    lsum (List.range 6) g = g 0 + (g 1 + (g 2 + (g 3 + (g 4 + (g 5 + 0))))) := rfl

theorem pc_sum (p : Position) (t : Nat) :
    lsum (List.range 6) (pcVal p t) = if isWhite p t then 1 else 0 := by
  rw [lsum_range6]
  unfold pcVal isWhite
  rcases p.at t with _ | ⟨c, k⟩
  · simp
  · cases c <;> cases k <;> simp [kidx]

theorem valid_dirW (p : Position) {t d : Nat} (ht : t < 64) (hd : d < 8) :
    eval (xv p) (Rule.dirW t d).terms ≤ (Rule.dirW t d).rhs := by
  simp only [Rule.terms, Rule.rhs]
  rw [eval_append, eval_map, eval_map, lsum_one_mul, lsum_one_mul]
  have e1 : lsum (List.range 6) (fun k => xv p (vPc t k)) = lsum (List.range 6) (pcVal p t) :=
    lsum_congr fun k hk => xv_pc p ht (List.mem_range.1 hk)
  have e2 : lsum (ray t (dirs.getD d (0,0))) (fun s => xv p (vMv s t)) =
      lsum (ray t (dirs.getD d (0,0))) (fun s => mvVal p s t) :=
    lsum_congr fun s hs => xv_mv p (by obtain ⟨_, _, h, _⟩ := mem_ray hs; exact h) ht
  rw [e1, e2, pc_sum]
  have hDm : dirs.getD d (0,0) ∈ dirs := by
    have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [dirs]
  split
  · rename_i hwt
    have : lsum (ray t (dirs.getD d (0,0))) (fun s => mvVal p s t) = 0 := by
      have hz : ∀ s ∈ ray t (dirs.getD d (0,0)), mvVal p s t = 0 := by
        intro s _
        unfold mvVal
        split
        · rename_i h; obtain ⟨-, -, -, -, -, hn⟩ := mvOk_spec h; rw [hwt] at hn; simp at hn
        · rfl
      rw [lsum_congr hz]; exact lsum_zero _
    omega
  · have := lsum_le_one (L := ray t (dirs.getD d (0,0))) (g := fun s => mvVal p s t)
      (ray_nodup t ht d hd) (fun a _ => mvVal_nonneg p a t) (fun a _ => mvVal_le_one p a t)
      (by
        intro a ha b hb h1 h2
        have h1' : mvOk p a t = true := by unfold mvVal at h1; split at h1 <;> simp_all
        have h2' : mvOk p b t = true := by unfold mvVal at h2; split at h2 <;> simp_all
        obtain ⟨k1, -, ha64, hfa, hra⟩ := mem_ray ha
        obtain ⟨k2, -, hb64, hfb, hrb⟩ := mem_ray hb
        rcases Nat.lt_trichotomy k1 k2 with hlt | heq | hgt
        · exact (ray_block hDm hlt ha64 hfa hra hfb hrb h1' h2').elim
        · subst heq; exact sq_ext ha64 hb64 (by rw [hfa, hfb]) (by rw [hra, hrb])
        · exact (ray_block hDm hgt hb64 hfb hrb hfa hra h2' h1').elim)
    omega

end Bound
