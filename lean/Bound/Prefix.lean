import Bound.Rules
/-!
# The "square before" rule

If a White piece on `s` can move to a square `t` two or more steps away along
a line, it can also move to the square just before `t`.
-/
namespace Bound
open Chess

theorem tgts_slider {p : Position} {s : Nat} {pc : Piece} {t : Nat} (ht : t ∈ tgts p s pc)
    (hk : pc.kind = .rook ∨ pc.kind = .bishop ∨ pc.kind = .queen) :
    ∃ d ∈ rookDirs ++ bishopDirs, t ∈ slide p s d ∧ ∀ u, u ∈ slide p s d → u ∈ tgts p s pc := by
  rcases pc with ⟨c, k⟩
  simp only at hk
  rcases hk with rfl | rfl | rfl <;> simp only [tgts] at ht ⊢ <;>
    obtain ⟨d, hd, hs⟩ := (mem_slides _ _ _ _).1 ht <;>
    exact ⟨d, by simp_all, hs, fun u hu => (mem_slides _ _ _ _).2 ⟨d, hd, hu⟩⟩

theorem prefix_slider {p : Position} {s t : Nat} {d : Int × Int} {pc : Piece}
    (hd : d ∈ rookDirs ++ bishopDirs) (hst : t ∈ slide p s d)
    (hall : ∀ u, u ∈ slide p s d → u ∈ tgts p s pc)
    (hpc : p.at s = some pc) (hw : pc.color = .white) (hk : pc.kind ≠ .pawn)
    (hd2 : 2 ≤ dist s t) :
    mvOk p s (prevSq s t) = true ∧ prevSq s t < 64 := by
  obtain ⟨j, hj1, hj7, htl, hf, hr, hb⟩ := slide_step hst
  unfold dist at hd2
  rw [fileOf_eq, fileOf_eq, rankOf_eq, rankOf_eq, hf, hr] at hd2
  have hj2 : 2 ≤ j := by
    simp only [rookDirs, bishopDirs, List.cons_append, List.nil_append, List.mem_cons,
      List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hd2 <;> omega
  obtain ⟨u, hu, he⟩ := hb (j - 1) (by omega) (by omega)
  have hum : u ∈ slide p s d := by
    show u ∈ slide.go p d 7 (Chess.fileOf s) (Chess.rankOf s)
    exact go_mem_of p d 7 _ _ (j - 1) u (by omega) (by omega) hu
      (fun i hi1 hi2 => hb i hi1 (by omega))
  obtain ⟨-, -, -, -, hfu, hru, hul⟩ := sqAt_some hu
  have hprev : prevSq s t = u := by
    have hx : Bound.fileOf t - Bound.fileOf s = (j : Int) * d.1 := by rw [fileOf_eq, fileOf_eq, hf]; omega
    have hy : Bound.rankOf t - Bound.rankOf s = (j : Int) * d.2 := by rw [rankOf_eq, rankOf_eq, hr]; omega
    have ej : ((j - 1 : Nat) : Int) = (j : Int) - 1 := by omega
    rw [ej, Int.sub_mul, Int.one_mul] at hfu hru
    have hU : (u : Int) = (t : Int) - (d.2 * 8 + d.1) := by
      have a1 : Chess.fileOf u = Chess.fileOf t - d.1 := by rw [hfu, hf]; omega
      have a2 : Chess.rankOf u = Chess.rankOf t - d.2 := by rw [hru, hr]; omega
      simp only [Chess.fileOf, Chess.rankOf] at a1 a2
      omega
    have hp : (0 : Int) < j := by omega
    have hsg : ((j : Int) * d.1).sign = d.1 ∧ ((j : Int) * d.2).sign = d.2 := by
      simp only [rookDirs, bishopDirs, List.cons_append, List.nil_append, List.mem_cons,
        List.mem_nil_iff, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [Int.sign_eq_one_of_pos hp, Int.sign_eq_neg_one_of_neg (show -(j : Int) < 0 by omega)]
    unfold prevSq
    simp only [hx, hy, hsg.1, hsg.2]
    omega
  refine ⟨?_, hprev ▸ hul⟩
  rw [hprev]
  unfold mvOk
  rw [hpc]
  simp [hw, hk, hall u hum, isWhite, he]

theorem valid_prefix (p : Position) {s t : Nat} (hs : s < 64) (ht : t < 64)
    (hd2 : 2 ≤ dist s t) (hn4 : 4 ∉ kindsFor s t) :
    eval (xv p) (Rule.prefix s t).terms ≤ (Rule.prefix s t).rhs := by
  simp only [Rule.terms, Rule.rhs, eval]
  rw [xv_mv p hs ht]
  by_cases hm : mvOk p s t = true
  · obtain ⟨pc, hpc, hw, hk, htg, -⟩ := mvOk_spec hm
    have key : mvOk p s (prevSq s t) = true ∧ prevSq s t < 64 := by
      rcases pc with ⟨c, k⟩
      cases k with
      | pawn => exact absurd rfl hk
      | knight => exact absurd (tgts_kind p s _ t htg).1 hn4
      | king =>
        exfalso
        simp only [tgts] at htg
        obtain ⟨o, ho, hsq⟩ := (mem_jumps _ _ _).1 htg
        obtain ⟨hx, hy, -⟩ := jump_geo hsq
        unfold dist at hd2
        rw [fileOf_eq, fileOf_eq, rankOf_eq, rankOf_eq, hx, hy] at hd2
        simp only [kingOffs, List.mem_cons, List.mem_nil_iff, or_false] at ho
        rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hd2
      | rook =>
        obtain ⟨d, hd, hst, hall⟩ := tgts_slider htg (by simp)
        exact prefix_slider hd hst hall hpc hw hk hd2
      | bishop =>
        obtain ⟨d, hd, hst, hall⟩ := tgts_slider htg (by simp)
        exact prefix_slider hd hst hall hpc hw hk hd2
      | queen =>
        obtain ⟨d, hd, hst, hall⟩ := tgts_slider htg (by simp)
        exact prefix_slider hd hst hall hpc hw hk hd2
    rw [xv_mv p hs key.2]
    simp [mvVal, hm, key.1]
  · have := xv_nonneg p (vMv s (prevSq s t))
    simp [mvVal, hm]
    omega

end Bound
