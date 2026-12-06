import Bound.Model240
/-!
# When the chess rules call a square attacked

If a White piece could reach the Black king along a clear line (or by a knight jump,
king step or pawn capture), `attacked` says the king's square is attacked.
-/
namespace Bound
open Chess

theorem go_last (p : Position) (d : Int × Int) : ∀ (n : Nat) (f r : Int) (t : Nat),
    t ∈ slide.go p d n f r → p.at t ≠ none → (slide.go p d n f r).getLast? = some t := by
  intro n
  induction n with
  | zero => intro f r t h; simp [slide.go] at h
  | succ n ih =>
    intro f r t h ht
    simp only [slide.go] at h ⊢
    rcases hu : sqAt (f + d.1) (r + d.2) with _ | u
    · simp [hu] at h
    · simp only [hu] at h ⊢
      rcases he : p.at u with _ | q
      · simp only [he, List.mem_cons] at h ⊢
        rcases h with rfl | h
        · exact absurd he ht
        · rw [List.getLast?_cons, ih _ _ t h ht]; rfl
      · simp only [he, List.mem_singleton] at h ⊢
        subst h; rfl

theorem attacked_of_line {p : Position} {K s : Nat} {d : Int × Int} {k : Kind}
    (hd : (d ∈ rookDirs ∧ (k = .rook ∨ k = .queen)) ∨ (d ∈ bishopDirs ∧ (k = .bishop ∨ k = .queen)))
    (hl : (slide p K d).getLast? = some s) (hs : p.at s = some ⟨.white, k⟩) :
    attacked p K .white = true := by
  unfold attacked
  simp only [Bool.or_eq_true, List.any_eq_true]
  rcases hd with ⟨hd, hk⟩ | ⟨hd, hk⟩
  · left; right; refine ⟨d, hd, ?_⟩
    simp only [hl, hs]; rcases hk with rfl | rfl <;> rfl
  · right; refine ⟨d, hd, ?_⟩
    simp only [hl, hs]; rcases hk with rfl | rfl <;> rfl

theorem attacked_of_knight {p : Position} {K s : Nat} {o : Int × Int} (ho : o ∈ knightOffs)
    (hq : sqAt (Chess.fileOf K + o.1) (Chess.rankOf K + o.2) = some s) (hs : p.at s = some ⟨.white, .knight⟩) :
    attacked p K .white = true := by
  unfold attacked
  simp only [Bool.or_eq_true, List.any_eq_true]
  left; left; left; left
  exact ⟨o, ho, by simp [hq, hs]⟩

theorem attacked_of_king {p : Position} {K s : Nat} {o : Int × Int} (ho : o ∈ kingOffs)
    (hq : sqAt (Chess.fileOf K + o.1) (Chess.rankOf K + o.2) = some s) (hs : p.at s = some ⟨.white, .king⟩) :
    attacked p K .white = true := by
  unfold attacked
  simp only [Bool.or_eq_true, List.any_eq_true]
  left; left; left; right
  exact ⟨o, ho, by simp [hq, hs]⟩

theorem attacked_of_pawn {p : Position} {K s : Nat} {df : Int} (hdf : df = -1 ∨ df = 1)
    (hq : sqAt (Chess.fileOf K + df) (Chess.rankOf K - 1) = some s) (hs : p.at s = some ⟨.white, .pawn⟩) :
    attacked p K .white = true := by
  unfold attacked
  simp only [Bool.or_eq_true, List.any_eq_true]
  left; left; right
  rcases hdf with rfl | rfl
  · left; simp only [Int.add_neg_one] at hq; simp [hq, hs]
  · right; simp [hq, hs]

/-- A slide that passes only empty squares and reaches an occupied `s` ends at `s`. -/
theorem line_hit {p : Position} {K s : Nat} (a b : Int) (n : Nat) (hn1 : 1 ≤ n) (hn7 : n ≤ 7)
    (hs : sqAt (Chess.fileOf K + n * a) (Chess.rankOf K + n * b) = some s)
    (hcl : ∀ i : Nat, 1 ≤ i → i < n → ∃ u, sqAt (Chess.fileOf K + i * a) (Chess.rankOf K + i * b) = some u ∧ p.at u = none)
    (hocc : p.at s ≠ none) : (slide p K (a, b)).getLast? = some s := by
  unfold slide
  exact go_last p (a, b) 7 _ _ s (go_mem_of p (a, b) 7 _ _ n s hn1 hn7 hs hcl) hocc

theorem step_bound (f a fn : Int) (n i : Nat) (ha : a = -1 ∨ a = 0 ∨ a = 1) (hf : 0 ≤ f ∧ f < 8)
    (hfn : fn = f + n * a) (hb : 0 ≤ fn ∧ fn < 8) (hi : i ≤ n) : 0 ≤ f + i * a ∧ f + i * a < 8 := by
  rcases ha with rfl | rfl | rfl <;> simp only [Int.mul_neg, Int.mul_one, Int.mul_zero] at * <;> omega

theorem sign_cases (x : Int) : (x.sign = -1 ∧ x < 0) ∨ (x.sign = 0 ∧ x = 0) ∨ (x.sign = 1 ∧ 0 < x) := by
  rcases Int.lt_trichotomy x 0 with h | h | h
  · exact Or.inl ⟨Int.sign_eq_neg_one_of_neg h, h⟩
  · exact Or.inr (Or.inl ⟨by simp [h], h⟩)
  · exact Or.inr (Or.inr ⟨Int.sign_eq_one_of_pos h, h⟩)

set_option maxHeartbeats 4000000 in
/-- **Clear line ⇒ attacked.** A White piece on `s` whose kind moves from `s` to `K`
    on an empty board, with every square between them empty, attacks `K`. -/
theorem att_of_clear {p : Position} {K s k : Nat} {pc : Piece} (hK : K < 64) (hs64 : s < 64) (hne : s ≠ K)
    (hk : k ∈ kindsFor s K) (hpc : p.at s = some pc) (hw : pc.color = .white) (hkk : kidx pc.kind = k)
    (hclear : ∀ z ∈ betw K s, p.at z = none) : attacked p K .white = true := by
  rcases pc with ⟨c, kd⟩
  simp only at hw; subst hw
  have hfK : 0 ≤ Chess.fileOf K ∧ Chess.fileOf K < 8 := by unfold Chess.fileOf; omega
  have hrK : 0 ≤ Chess.rankOf K ∧ Chess.rankOf K < 8 := by unfold Chess.rankOf; omega
  have hfs : 0 ≤ Chess.fileOf s ∧ Chess.fileOf s < 8 := by unfold Chess.fileOf; omega
  have hrs : 0 ≤ Chess.rankOf s ∧ Chess.rankOf s < 8 := by unfold Chess.rankOf; omega
  have hsq : ∀ x y : Int, x = Chess.fileOf s → y = Chess.rankOf s → sqAt x y = some s := by
    intro x y hx hy; subst hx hy; exact sqAt_self hs64
  generalize hdx : Chess.fileOf s - Chess.fileOf K = dx
  generalize hdy : Chess.rankOf s - Chess.rankOf K = dy
  have hkF : kindsFor s K = kindsFor s K := rfl
  rw [kindsFor_ne hne] at hk
  simp only [Bound.fileOf, Bound.rankOf] at hk
  have e1 : ((K % 8 : Nat) : Int) - ((s % 8 : Nat) : Int) = -dx := by unfold Chess.fileOf at hdx; omega
  have e2 : ((K / 8 : Nat) : Int) - ((s / 8 : Nat) : Int) = -dy := by unfold Chess.rankOf at hdy; omega
  simp only [e1, e2] at hk
  simp only [Int.natAbs_neg] at hk
  simp only [List.mem_append] at hk
  rcases hk with (hk | hk) | hk
  · -- king step
    split at hk
    · rename_i hm
      simp only [List.mem_singleton] at hk; subst hk
      cases kd <;> simp [kidx] at hkk
      apply attacked_of_king (o := (dx, dy)) _ (hsq _ _ (by omega) (by omega)) hpc
      simp only [kingOffs, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq]
      omega
    · simp at hk
  · -- slider
    have hcl : ∀ (a b : Int) (n : Nat), (a = -1 ∨ a = 0 ∨ a = 1) → (b = -1 ∨ b = 0 ∨ b = 1) →
        1 ≤ n → n ≤ 7 → dx = n * a → dy = n * b →
        betw K s = (List.range (n - 1)).map (fun (i : Nat) =>
          ((Chess.rankOf K + b * ((i : Int) + 1)) * 8 + (Chess.fileOf K + a * ((i : Int) + 1))).toNat) →
        (slide p K (a, b)).getLast? = some s := by
      intro a b n ha hb hn1 hn7 hxa hyb hbet
      apply line_hit a b n hn1 hn7 (hsq _ _ (by omega) (by omega))
      · intro i hi1 hin
        have bx := step_bound _ a _ n i ha hfK (by omega : Chess.fileOf s = Chess.fileOf K + n * a) hfs (by omega)
        have byy := step_bound _ b _ n i hb hrK (by omega : Chess.rankOf s = Chess.rankOf K + n * b) hrs (by omega)
        refine ⟨_, sqAt_of bx.1 bx.2 byy.1 byy.2, hclear _ ?_⟩
        rw [hbet, List.mem_map]
        refine ⟨i - 1, List.mem_range.2 (by omega), ?_⟩
        have : ((i - 1 : Nat) : Int) + 1 = (i : Int) := by omega
        rw [this, Int.mul_comm b, Int.mul_comm a]
      · rw [hpc]; simp
    have hbetw : ∀ n : Nat, n = max dx.natAbs dy.natAbs → (dx = 0 ∨ dy = 0 ∨ dx.natAbs = dy.natAbs) →
        betw K s = (List.range (n - 1)).map (fun (i : Nat) =>
          ((Chess.rankOf K + dy.sign * ((i : Int) + 1)) * 8 + (Chess.fileOf K + dx.sign * ((i : Int) + 1))).toNat) := by
      intro n hn hl
      unfold betw
      have h1 : Bound.fileOf s - Bound.fileOf K = dx := hdx
      have h2 : Bound.rankOf s - Bound.rankOf K = dy := hdy
      simp only [h1, h2]
      rw [if_neg (by intro h; rcases h with h | h; exact hne h.symm; exact h hl)]
      subst hn; rfl
    split at hk
    · rename_i hst
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
      have hl : dx = 0 ∨ dy = 0 := by omega
      have hB := hbetw _ rfl (by omega)
      rcases sign_cases dx with ⟨sx, hx⟩ | ⟨sx, hx⟩ | ⟨sx, hx⟩ <;>
      rcases sign_cases dy with ⟨sy, hy⟩ | ⟨sy, hy⟩ | ⟨sy, hy⟩ <;>
      (try omega) <;>
      (rw [sx, sy] at hB
       have hL := hcl _ _ (max dx.natAbs dy.natAbs) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hB
       apply attacked_of_line _ hL hpc
       left
       refine ⟨by simp [rookDirs], ?_⟩
       rcases hk with rfl | rfl <;> cases kd <;> simp_all [kidx])
    · split at hk
      · rename_i hst hdg
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
        have hB := hbetw _ rfl (by omega)
        rcases sign_cases dx with ⟨sx, hx⟩ | ⟨sx, hx⟩ | ⟨sx, hx⟩ <;>
        rcases sign_cases dy with ⟨sy, hy⟩ | ⟨sy, hy⟩ | ⟨sy, hy⟩ <;>
        (try omega) <;>
        (rw [sx, sy] at hB
         have hL := hcl _ _ (max dx.natAbs dy.natAbs) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hB
         apply attacked_of_line _ hL hpc
         right
         refine ⟨by simp [bishopDirs], ?_⟩
         rcases hk with rfl | rfl <;> cases kd <;> simp_all [kidx])
      · simp at hk
  · -- knight
    split at hk
    · simp only [List.mem_singleton] at hk; subst hk
      cases kd <;> simp [kidx] at hkk
      apply attacked_of_knight (o := (dx, dy)) _ (hsq _ _ (by omega) (by omega)) hpc
      simp only [knightOffs, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq]
      omega
    · simp at hk

end Bound
