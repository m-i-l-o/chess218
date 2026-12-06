import Bound.Chess
import Bound.Model
/-!
# Geometry of the move generator

What `Chess.slide`, `Chess.jumps` and the coordinate helpers actually compute,
stated in file/rank coordinates so later proofs can use `omega`.
-/
namespace Bound
open Chess

theorem fileOf_eq (s : Nat) : Bound.fileOf s = Chess.fileOf s := rfl
theorem rankOf_eq (s : Nat) : Bound.rankOf s = Chess.rankOf s := rfl

theorem sqAt_some {f r : Int} {t : Nat} (h : sqAt f r = some t) :
    0 ≤ f ∧ f < 8 ∧ 0 ≤ r ∧ r < 8 ∧ Chess.fileOf t = f ∧ Chess.rankOf t = r ∧ t < 64 := by
  unfold sqAt at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
    simp only [Option.some.injEq] at h
    subst h
    unfold Chess.fileOf Chess.rankOf
    omega
  · simp at h

theorem sqAt_of {f r : Int} (h1 : 0 ≤ f) (h2 : f < 8) (h3 : 0 ≤ r) (h4 : r < 8) :
    sqAt f r = some (r * 8 + f).toNat := by
  unfold sqAt; simp [h1, h2, h3, h4]

theorem sq_ext {a b : Nat} (ha : a < 64) (hb : b < 64)
    (hf : Chess.fileOf a = Chess.fileOf b) (hr : Chess.rankOf a = Chess.rankOf b) : a = b := by
  unfold Chess.fileOf Chess.rankOf at *; omega

theorem coords_lt (s : Nat) : 0 ≤ Chess.fileOf s ∧ Chess.fileOf s < 8 ∧ 0 ≤ Chess.rankOf s := by
  unfold Chess.fileOf Chess.rankOf; omega

theorem rank_lt {s : Nat} (h : s < 64) : Chess.rankOf s < 8 := by unfold Chess.rankOf; omega

/-- A square from its coordinates. -/
theorem sqAt_self {s : Nat} (h : s < 64) : sqAt (Chess.fileOf s) (Chess.rankOf s) = some s := by
  have := coords_lt s
  rw [sqAt_of this.1 this.2.1 this.2.2 (rank_lt h)]
  congr 1; unfold Chess.fileOf Chess.rankOf; omega

/-- Step arithmetic: `j+1` steps from `f` is `j` steps from `f + d`. -/
theorem step_succ (f d : Int) (j : Nat) : f + ((j + 1 : Nat) : Int) * d = f + d + (j : Int) * d := by
  push_cast; rw [Int.add_mul, Int.one_mul]; omega

/-- Everything `slide.go` returns: the square `j` steps away, with every
    square before it on the board and empty. -/
theorem go_mem (p : Position) (d : Int × Int) : ∀ (n : Nat) (f r : Int) (t : Nat),
    t ∈ slide.go p d n f r →
    ∃ j : Nat, 1 ≤ j ∧ j ≤ n ∧ sqAt (f + j * d.1) (r + j * d.2) = some t ∧
      ∀ i : Nat, 1 ≤ i → i < j →
        ∃ u, sqAt (f + i * d.1) (r + i * d.2) = some u ∧ p.at u = none := by
  intro n
  induction n with
  | zero => intro f r t h; simp [slide.go] at h
  | succ n ih =>
    intro f r t h
    simp only [slide.go] at h
    split at h
    · simp at h
    · rename_i u hu
      split at h
      · rename_i he
        simp only [List.mem_cons] at h
        rcases h with h | h
        · subst h
          exact ⟨1, Nat.le_refl _, by omega, by simpa using hu, fun i h1 h2 => by omega⟩
        · obtain ⟨j, hj1, hjn, hj, hb⟩ := ih _ _ t h
          refine ⟨j + 1, by omega, by omega, ?_, ?_⟩
          · rw [step_succ, step_succ]; exact hj
          · intro i hi1 hi2
            by_cases hi : i = 1
            · subst hi; exact ⟨u, by simpa using hu, he⟩
            · obtain ⟨u', hu', he'⟩ := hb (i - 1) (by omega) (by omega)
              refine ⟨u', ?_, he'⟩
              have e : i = (i - 1) + 1 := by omega
              rw [e, step_succ, step_succ]; exact hu'
      · simp only [List.mem_singleton] at h
        subst h
        exact ⟨1, Nat.le_refl _, by omega, by simpa using hu, fun i h1 h2 => by omega⟩

/-- Conversely: if the squares before step `j` are on the board and empty and
    step `j` is on the board, `slide.go` returns step `j`. -/
theorem go_mem_of (p : Position) (d : Int × Int) : ∀ (n : Nat) (f r : Int) (j : Nat) (t : Nat),
    1 ≤ j → j ≤ n → sqAt (f + j * d.1) (r + j * d.2) = some t →
    (∀ i : Nat, 1 ≤ i → i < j → ∃ u, sqAt (f + i * d.1) (r + i * d.2) = some u ∧ p.at u = none) →
    t ∈ slide.go p d n f r := by
  intro n
  induction n with
  | zero => intro f r j t h1 h2; omega
  | succ n ih =>
    intro f r j t h1 h2 ht hb
    simp only [slide.go]
    by_cases hj : j = 1
    · subst hj
      have ht' : sqAt (f + d.1) (r + d.2) = some t := by simpa using ht
      simp only [ht']
      cases hq : p.at t <;> simp
    · obtain ⟨u, hu, he⟩ := hb 1 (Nat.le_refl _) (by omega)
      have hu' : sqAt (f + d.1) (r + d.2) = some u := by simpa using hu
      rw [hu']
      simp only [he]
      apply List.mem_cons_of_mem
      apply ih (f + d.1) (r + d.2) (j - 1) t (by omega) (by omega)
      · have e : j = (j - 1) + 1 := by omega
        rw [e, step_succ, step_succ] at ht; exact ht
      · intro i hi1 hi2
        obtain ⟨u', hu', he'⟩ := hb (i + 1) (by omega) (by omega)
        rw [step_succ, step_succ] at hu'
        exact ⟨u', hu', he'⟩

theorem mem_slides (p : Position) (s : Nat) (L : List (Int × Int)) (t : Nat) :
    t ∈ slides p s L ↔ ∃ d ∈ L, t ∈ slide p s d := by
  induction L with
  | nil => simp [slides]
  | cons d L ih =>
    simp only [slides, List.foldr_cons, List.mem_append] at ih ⊢
    rw [ih]; simp

theorem mem_jumps (s : Nat) (offs : List (Int × Int)) (t : Nat) :
    t ∈ jumps s offs ↔ ∃ o ∈ offs, sqAt (Chess.fileOf s + o.1) (Chess.rankOf s + o.2) = some t := by
  simp [jumps, List.mem_filterMap]

/-! ## The kinds that move between two squares -/

theorem kindsFor_ne {s t : Nat} (h : s ≠ t) : kindsFor s t =
    (if max (Bound.fileOf t - Bound.fileOf s).natAbs (Bound.rankOf t - Bound.rankOf s).natAbs = 1 then [0] else []) ++
    (if Bound.fileOf t - Bound.fileOf s = 0 ∨ Bound.rankOf t - Bound.rankOf s = 0 then [1, 2]
      else if (Bound.fileOf t - Bound.fileOf s).natAbs = (Bound.rankOf t - Bound.rankOf s).natAbs then [1, 3] else []) ++
    (if ((Bound.fileOf t - Bound.fileOf s).natAbs = 1 ∧ (Bound.rankOf t - Bound.rankOf s).natAbs = 2) ∨
        ((Bound.fileOf t - Bound.fileOf s).natAbs = 2 ∧ (Bound.rankOf t - Bound.rankOf s).natAbs = 1) then [4] else []) := by
  simp only [kindsFor, if_neg h]

theorem king_in_kindsFor {s t : Nat} (h : s ≠ t)
    (hm : max (Chess.fileOf t - Chess.fileOf s).natAbs (Chess.rankOf t - Chess.rankOf s).natAbs = 1) :
    0 ∈ kindsFor s t := by
  rw [kindsFor_ne h]
  have hm' : max (Bound.fileOf t - Bound.fileOf s).natAbs (Bound.rankOf t - Bound.rankOf s).natAbs = 1 := hm
  simp [hm']

theorem straight_in_kindsFor {s t : Nat} (h : s ≠ t)
    (hs : Chess.fileOf t - Chess.fileOf s = 0 ∨ Chess.rankOf t - Chess.rankOf s = 0) :
    1 ∈ kindsFor s t ∧ 2 ∈ kindsFor s t := by
  rw [kindsFor_ne h]
  have hs' : Bound.fileOf t - Bound.fileOf s = 0 ∨ Bound.rankOf t - Bound.rankOf s = 0 := hs
  simp [hs']

theorem diag_in_kindsFor {s t : Nat} (h : s ≠ t)
    (hn : ¬ (Chess.fileOf t - Chess.fileOf s = 0 ∨ Chess.rankOf t - Chess.rankOf s = 0))
    (hd : (Chess.fileOf t - Chess.fileOf s).natAbs = (Chess.rankOf t - Chess.rankOf s).natAbs) :
    1 ∈ kindsFor s t ∧ 3 ∈ kindsFor s t := by
  rw [kindsFor_ne h]
  have hn' : ¬ (Bound.fileOf t - Bound.fileOf s = 0 ∨ Bound.rankOf t - Bound.rankOf s = 0) := hn
  have hd' : (Bound.fileOf t - Bound.fileOf s).natAbs = (Bound.rankOf t - Bound.rankOf s).natAbs := hd
  simp only [hn', hd', if_false, if_true]
  simp

theorem knight_in_kindsFor {s t : Nat} (h : s ≠ t)
    (hk : ((Chess.fileOf t - Chess.fileOf s).natAbs = 1 ∧ (Chess.rankOf t - Chess.rankOf s).natAbs = 2) ∨
          ((Chess.fileOf t - Chess.fileOf s).natAbs = 2 ∧ (Chess.rankOf t - Chess.rankOf s).natAbs = 1)) :
    4 ∈ kindsFor s t := by
  rw [kindsFor_ne h]
  have hk' : ((Bound.fileOf t - Bound.fileOf s).natAbs = 1 ∧ (Bound.rankOf t - Bound.rankOf s).natAbs = 2) ∨
          ((Bound.fileOf t - Bound.fileOf s).natAbs = 2 ∧ (Bound.rankOf t - Bound.rankOf s).natAbs = 1) := hk
  simp [hk']

end Bound
