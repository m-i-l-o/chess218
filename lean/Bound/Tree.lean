import Bound.Model
/-!
# Certificate trees

A generic checker for "branch-and-bound with weight certificates".

* A *model* is a list of linear rules `Σ a·x ≤ rhs` (looked up by number), an
  objective, and starting bounds `lo ≤ x ≤ hi` on the `n` variables.
* A *certificate* is a list of (rule number, weight) pairs with natural-number weights.
  From it we compute a bound `B` with `S · objective(x) ≤ B` for every integer `x`
  that obeys the rules and the current bounds.
* A *tree* says how to cover every case:
  - `leaf w`       : the certificate `w` gives `B < lim`, so this case is impossible;
  - `fix w fx t`   : the certificate `w` shows each listed value `x_j = v` is impossible,
                     so `x_j` takes its other value; continue with `t`;
  - `split j t0 t1`: `x_j` is `lo_j` or `lo_j + 1`; `t0` and `t1` cover the two cases.

`chk_sound` proves: if the check passes, then `S · objective(x) < lim` for every
integer `x` that obeys all rules and the starting bounds. Nothing about how the tree
was produced needs to be trusted.
-/
namespace Bound

abbrev Terms := List (Nat × Int)

/-- A model: `n` variables, rules by number (`r < nr`), objective coefficients. -/
structure Mdl where
  n : Nat
  nr : Nat
  rule : Nat → Terms × Int
  obj : Nat → Int

abbrev Cert := List (Nat × Nat)

inductive Tree where
  | leaf (w : Cert)
  | fix (w : Cert) (fx : List (Nat × Int)) (t : Tree)
  | split (j : Nat) (t0 t1 : Tree)

/-! ## Computing a certificate's bound -/

def addTerms (w : Int) : Terms → Array Int → Array Int
  | [], a => a
  | (i, c) :: F, a => addTerms w F (if i < a.size then a.modify i (· + w * c) else a)

def colArr (M : Mdl) (w : Cert) : Array Int :=
  w.foldl (fun a rw => addTerms rw.2 (M.rule rw.1).1 a) (Array.replicate M.n 0)

def rhsSum (M : Mdl) (w : Cert) : Int :=
  w.foldr (fun rw acc => (rw.2 : Int) * (M.rule rw.1).2 + acc) 0

/-- Every rule number is valid and every variable index is below `n`. -/
def wOk (M : Mdl) (w : Cert) : Bool :=
  w.all fun rw => decide (rw.1 < M.nr) && (M.rule rw.1).1.all fun p => decide (p.1 < M.n)

/-- Gap of variable `j`: objective coefficient (times `S`) minus the weighted column. -/
def gapOf (M : Mdl) (S : Int) (col : Array Int) (j : Nat) : Int := S * M.obj j - col.getD j 0

def termOf (g lo hi : Int) : Int := max (g * lo) (g * hi)

def bndOf (M : Mdl) (S : Int) (w : Cert) (col : Array Int) (lo hi : Nat → Int) : Int :=
  rhsSum M w + sumTo (fun j => termOf (gapOf M S col j) (lo j) (hi j)) M.n

def upd (f : Nat → Int) (j : Nat) (v : Int) : Nat → Int := fun i => if i = j then v else f i

/-- The other value of a two-valued variable. -/
def other (lo hi : Int) (v : Int) : Int := if v = lo then hi else lo

def fixAll (lo0 hi0 : Nat → Int) : List (Nat × Int) → (Nat → Int) → (Nat → Int) → (Nat → Int) × (Nat → Int)
  | [], lo, hi => (lo, hi)
  | (j, v) :: F, lo, hi =>
    let o := other (lo0 j) (hi0 j) v
    fixAll lo0 hi0 F (upd lo j o) (upd hi j o)

def fixOk (M : Mdl) (S lim B : Int) (col : Array Int) (lo hi : Nat → Int) (jv : Nat × Int) : Bool :=
  let j := jv.1; let v := jv.2
  decide (j < M.n) && decide (hi j = lo j + 1) && (decide (v = lo j) || decide (v = hi j)) &&
  decide (B - termOf (gapOf M S col j) (lo j) (hi j) + gapOf M S col j * v < lim)

def chk (M : Mdl) (S lim : Int) : Tree → (Nat → Int) → (Nat → Int) → Bool
  | .leaf w, lo, hi =>
    wOk M w && decide (bndOf M S w (colArr M w) lo hi < lim)
  | .fix w fx t, lo, hi =>
    let col := colArr M w
    let B := bndOf M S w col lo hi
    wOk M w && fx.all (fixOk M S lim B col lo hi) &&
      (let p := fixAll lo hi fx lo hi; chk M S lim t p.1 p.2)
  | .split j t0 t1, lo, hi =>
    decide (j < M.n) && decide (hi j = lo j + 1) &&
      chk M S lim t0 (upd lo j (lo j)) (upd hi j (lo j)) &&
      chk M S lim t1 (upd lo j (hi j)) (upd hi j (hi j))

/-! ## Soundness -/

/-- Column of the weighted sum, as a plain formula. -/
def colL (M : Mdl) (w : Cert) (j : Nat) : Int :=
  w.foldr (fun rw acc => (rw.2 : Int) * coef (M.rule rw.1).1 j + acc) 0

theorem size_addTerms (w : Int) : ∀ (F : Terms) (a : Array Int), (addTerms w F a).size = a.size
  | [], a => rfl
  | (i, c) :: F, a => by
    simp only [addTerms]; rw [size_addTerms w F]; split <;> simp

theorem getD_addTerms (w : Int) : ∀ (F : Terms) (a : Array Int) (j : Nat), j < a.size →
    (addTerms w F a).getD j 0 = a.getD j 0 + w * coef F j
  | [], a, j, _ => by simp [addTerms, coef]
  | (i, c) :: F, a, j, hj => by
    simp only [addTerms, coef]
    have hs : j < (if i < a.size then a.modify i (· + w * c) else a).size := by
      split <;> simp [hj]
    rw [getD_addTerms w F _ j hs]
    have key : (if i < a.size then a.modify i (· + w * c) else a).getD j 0 =
        a.getD j 0 + (if i = j then w * c else 0) := by
      by_cases hi : i < a.size
      · rw [if_pos hi]
        have h2 : j < (a.modify i (· + w * c)).size := by simp [hj]
        rw [← Array.getElem_eq_getD (h := h2) 0, ← Array.getElem_eq_getD (h := hj) 0,
          Array.getElem_modify h2]
        by_cases hij : i = j <;> simp [hij]
      · rw [if_neg hi]
        have : i ≠ j := fun e => hi (e ▸ hj)
        simp [this]
    rw [key]
    by_cases hij : i = j
    · subst hij; simp [Int.mul_add]; omega
    · simp [hij]

theorem foldl_spec (M : Mdl) (j : Nat) : ∀ (w : Cert) (a : Array Int), j < a.size →
    (w.foldl (fun a rw => addTerms rw.2 (M.rule rw.1).1 a) a).getD j 0 = a.getD j 0 + colL M w j
  | [], a, _ => by simp [colL]
  | rw :: w, a, hj => by
    simp only [List.foldl_cons]
    rw [foldl_spec M j w _ (by rw [size_addTerms]; exact hj), getD_addTerms _ _ _ _ hj]
    simp only [colL, List.foldr_cons]
    omega

theorem colArr_spec (M : Mdl) (w : Cert) (j : Nat) (hj : j < M.n) :
    (colArr M w).getD j 0 = colL M w j := by
  unfold colArr
  rw [foldl_spec M j w _ (by simp [hj])]
  simp [Array.getD, hj]

def weval (M : Mdl) (x : Nat → Int) (w : Cert) : Int :=
  w.foldr (fun rw acc => (rw.2 : Int) * eval x (M.rule rw.1).1 + acc) 0

theorem sum_colL (M : Mdl) (x : Nat → Int) : ∀ (w : Cert),
    (∀ rw ∈ w, ∀ p ∈ (M.rule rw.1).1, p.1 < M.n) →
    sumTo (fun j => colL M w j * x j) M.n = weval M x w
  | [], _ => by
    simp only [colL, weval, List.foldr_nil, Int.zero_mul]
    induction M.n with
    | zero => rfl
    | succ n ih => simp [sumTo, ih]
  | rw :: w, h => by
    have h1 := h rw (by simp)
    have hw : ∀ q ∈ w, ∀ p ∈ (M.rule q.1).1, p.1 < M.n := fun q hq => h q (by simp [hq])
    have e : (fun j => colL M (rw :: w) j * x j) =
        (fun j => (rw.2 : Int) * (coef (M.rule rw.1).1 j * x j) + colL M w j * x j) := by
      funext j; simp only [colL, List.foldr_cons]; rw [Int.add_mul, Int.mul_assoc]
    rw [e, sumTo_add, sumTo_mul, ← eval_eq_sum x _ _ h1, sum_colL M x w hw]
    simp [weval]

theorem weval_le (M : Mdl) (x : Nat → Int)
    (hr : ∀ r < M.nr, eval x (M.rule r).1 ≤ (M.rule r).2) : ∀ (w : Cert),
    (∀ rw ∈ w, rw.1 < M.nr) → weval M x w ≤ rhsSum M w
  | [], _ => by simp [weval, rhsSum]
  | rw :: w, h => by
    have h1 := hr rw.1 (h rw (by simp))
    have := weval_le M x hr w (fun q hq => h q (by simp [hq]))
    have hw : (0 : Int) ≤ rw.2 := Int.natCast_nonneg _
    have := Int.mul_le_mul_of_nonneg_left h1 hw
    simp only [weval, rhsSum, List.foldr_cons] at *
    omega

theorem sumTo_mono (f g : Nat → Int) (n : Nat) (h : ∀ i < n, f i ≤ g i) : sumTo f n ≤ sumTo g n := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => simp only [sumTo]; have := ih (fun i hi => h i (by omega)); have := h n (by omega); omega

theorem sumTo_upd (f : Nat → Int) (j : Nat) (a : Int) (n : Nat) (hj : j < n) :
    sumTo (fun i => if i = j then a else f i) n = sumTo f n - f j + a := by
  have e : (fun i => if i = j then a else f i) = (fun i => f i + (if j = i then a - f j else 0)) := by
    funext i; by_cases h : i = j
    · subst h; simp; omega
    · have : ¬ j = i := fun e => h e.symm
      simp [h, this]
  rw [e, sumTo_add, sumTo_single j _ n hj]; omega

theorem mul_le_term (g lo hi x : Int) (h1 : lo ≤ x) (h2 : x ≤ hi) : g * x ≤ termOf g lo hi := by
  unfold termOf
  rcases Int.le_total 0 g with hg | hg
  · have := Int.mul_le_mul_of_nonneg_left h2 hg; omega
  · have := Int.mul_le_mul_of_nonpos_left hg h1; omega

def Ok (M : Mdl) (x : Nat → Int) : Prop := ∀ r < M.nr, eval x (M.rule r).1 ≤ (M.rule r).2
def InB (M : Mdl) (x : Nat → Int) (lo hi : Nat → Int) : Prop := ∀ j < M.n, lo j ≤ x j ∧ x j ≤ hi j

/-- The weighted-sum argument with any per-variable estimate `e`. -/
theorem key (M : Mdl) (S : Int) (w : Cert) (x : Nat → Int) (hw : wOk M w = true) (hx : Ok M x)
    (e : Nat → Int) (he : ∀ j < M.n, gapOf M S (colArr M w) j * x j ≤ e j) :
    S * sumTo (fun j => M.obj j * x j) M.n ≤ rhsSum M w + sumTo e M.n := by
  simp only [wOk, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hw
  have hc := sum_colL M x w (fun rw h p hp => (hw rw h).2 p hp)
  have hl := weval_le M x hx w (fun rw h => (hw rw h).1)
  have hs := sumTo_mono _ _ _ he
  have split : S * sumTo (fun j => M.obj j * x j) M.n =
      sumTo (fun j => colL M w j * x j) M.n + sumTo (fun j => gapOf M S (colArr M w) j * x j) M.n := by
    rw [← sumTo_mul, ← sumTo_add]
    apply sumTo_congr; intro j hj
    simp only [gapOf, colArr_spec M w j hj]; rw [Int.sub_mul, Int.mul_assoc]; omega
  omega

theorem key_bnd (M : Mdl) (S : Int) (w : Cert) (x : Nat → Int) (lo hi : Nat → Int)
    (hw : wOk M w = true) (hx : Ok M x) (hb : InB M x lo hi) :
    S * sumTo (fun j => M.obj j * x j) M.n ≤ bndOf M S w (colArr M w) lo hi :=
  key M S w x hw hx _ (fun j hj => mul_le_term _ _ _ _ (hb j hj).1 (hb j hj).2)

theorem key_fix (M : Mdl) (S : Int) (w : Cert) (x : Nat → Int) (lo hi : Nat → Int)
    (hw : wOk M w = true) (hx : Ok M x) (hb : InB M x lo hi) (j : Nat) (hj : j < M.n) :
    S * sumTo (fun j => M.obj j * x j) M.n ≤ bndOf M S w (colArr M w) lo hi
      - termOf (gapOf M S (colArr M w) j) (lo j) (hi j) + gapOf M S (colArr M w) j * x j := by
  have := key M S w x hw hx
    (fun i => if i = j then gapOf M S (colArr M w) j * x j
      else termOf (gapOf M S (colArr M w) i) (lo i) (hi i))
    (fun i hi' => by
      by_cases h : i = j
      · subst h; simp
      · simp only [h, ite_false]; exact mul_le_term _ _ _ _ (hb i hi').1 (hb i hi').2)
  rw [sumTo_upd _ j _ _ hj] at this
  unfold bndOf; omega

theorem fixAll_inB (M : Mdl) (x : Nat → Int) (lo0 hi0 : Nat → Int) : ∀ (F : List (Nat × Int)) (lo hi : Nat → Int),
    InB M x lo hi → (∀ jv ∈ F, jv.1 < M.n ∧ x jv.1 = other (lo0 jv.1) (hi0 jv.1) jv.2) →
    InB M x (fixAll lo0 hi0 F lo hi).1 (fixAll lo0 hi0 F lo hi).2
  | [], lo, hi, hb, _ => hb
  | (j, v) :: F, lo, hi, hb, hF => by
    simp only [fixAll]
    apply fixAll_inB M x lo0 hi0 F
    · intro i hi'
      have := hb i hi'
      have hxj := (hF (j, v) (by simp)).2
      simp only [upd]
      by_cases h : i = j
      · subst h; simp [hxj]
      · simp [h, this]
    · exact fun jv h => hF jv (by simp [h])

theorem upd_inB (M : Mdl) (x : Nat → Int) (lo hi : Nat → Int) (j : Nat) (v : Int)
    (hb : InB M x lo hi) (hv : x j = v) : InB M x (upd lo j v) (upd hi j v) := by
  intro i hi'
  simp only [upd]
  by_cases h : i = j
  · subst h; simp [hv]
  · simp [h, hb i hi']

/-- **Soundness of the tree check.** -/
theorem chk_sound (M : Mdl) (S lim : Int) (x : Nat → Int) (hx : Ok M x) :
    ∀ (t : Tree) (lo hi : Nat → Int), chk M S lim t lo hi = true → InB M x lo hi →
      S * sumTo (fun j => M.obj j * x j) M.n < lim
  | .leaf w, lo, hi, h, hb => by
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at h
    have := key_bnd M S w x lo hi h.1 hx hb; omega
  | .fix w fx t, lo, hi, h, hb => by
    simp only [chk, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨⟨hw, hfx⟩, ht⟩ := h
    by_cases hex : ∃ jv ∈ fx, x jv.1 = jv.2
    · obtain ⟨⟨j, v⟩, hmem, hxv⟩ := hex
      have hf := hfx (j, v) hmem
      simp only [fixOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hf
      have := key_fix M S w x lo hi hw hx hb j hf.1.1.1
      simp only at hxv; rw [hxv] at this; omega
    · apply chk_sound M S lim x hx t _ _ ht
      apply fixAll_inB M x lo hi fx lo hi hb
      intro ⟨j, v⟩ hmem
      have hf := hfx (j, v) hmem
      simp only [fixOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hf
      obtain ⟨⟨⟨hj, hlh⟩, hv⟩, -⟩ := hf
      have hne : x j ≠ v := fun e => hex ⟨(j, v), hmem, e⟩
      have := hb j hj
      refine ⟨hj, ?_⟩
      simp only [other]
      rcases hv with rfl | rfl
      · simp only [ite_true]; omega
      · split <;> omega
  | .split j t0 t1, lo, hi, h, hb => by
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hj, hlh⟩, h0⟩, h1⟩ := h
    have := hb j hj
    by_cases hx0 : x j = lo j
    · exact chk_sound M S lim x hx t0 _ _ h0 (upd_inB M x lo hi j _ hb hx0)
    · exact chk_sound M S lim x hx t1 _ _ h1 (upd_inB M x lo hi j _ hb (by omega))

/-! ## Array version (what actually runs)

Same checker, with the bounds kept in arrays so that each lookup is fast. -/

def getA (a : Array Int) : Nat → Int := fun i => a.getD i 0

theorem getD_setIf (a : Array Int) (i j : Nat) (v : Int) (hj : j < a.size) :
    (a.setIfInBounds j v).getD i 0 = if i = j then v else a.getD i 0 := by
  by_cases hi : i < a.size
  · have h2 : i < (a.setIfInBounds j v).size := by simp [hi]
    rw [← Array.getElem_eq_getD (h := h2) 0, ← Array.getElem_eq_getD (h := hi) 0,
      Array.getElem_setIfInBounds hi]
    by_cases h : i = j
    · subst h; simp
    · have : ¬ j = i := fun e => h e.symm
      simp [h, this]
  · have h2 : ¬ i < (a.setIfInBounds j v).size := by simp [hi]
    have : i ≠ j := fun e => hi (e ▸ hj)
    rw [Array.getD, dif_neg h2, Array.getD, dif_neg hi]; simp [this]

def fixAllA (lo0 hi0 : Array Int) : List (Nat × Int) → Array Int → Array Int → Array Int × Array Int
  | [], lo, hi => (lo, hi)
  | (j, v) :: F, lo, hi =>
    let o := other (lo0.getD j 0) (hi0.getD j 0) v
    fixAllA lo0 hi0 F (lo.setIfInBounds j o) (hi.setIfInBounds j o)

def sizeOk (M : Mdl) (lo hi : Array Int) : Bool := lo.size == M.n && hi.size == M.n

def chkA (M : Mdl) (S lim : Int) : Tree → Array Int → Array Int → Bool
  | .leaf w, lo, hi =>
    wOk M w && decide (bndOf M S w (colArr M w) (getA lo) (getA hi) < lim)
  | .fix w fx t, lo, hi =>
    let col := colArr M w
    let B := bndOf M S w col (getA lo) (getA hi)
    sizeOk M lo hi && wOk M w && fx.all (fixOk M S lim B col (getA lo) (getA hi)) &&
      (let p := fixAllA lo hi fx lo hi; chkA M S lim t p.1 p.2)
  | .split j t0 t1, lo, hi =>
    sizeOk M lo hi && decide (j < M.n) && decide (hi.getD j 0 = lo.getD j 0 + 1) &&
      chkA M S lim t0 (lo.setIfInBounds j (lo.getD j 0)) (hi.setIfInBounds j (lo.getD j 0)) &&
      chkA M S lim t1 (lo.setIfInBounds j (hi.getD j 0)) (hi.setIfInBounds j (hi.getD j 0))

theorem setIf_inB (M : Mdl) (x : Nat → Int) (lo hi : Array Int) (j : Nat) (v : Int)
    (hs : lo.size = M.n ∧ hi.size = M.n) (hj : j < M.n)
    (hb : InB M x (getA lo) (getA hi)) (hv : x j = v) :
    InB M x (getA (lo.setIfInBounds j v)) (getA (hi.setIfInBounds j v)) := by
  intro i hi'
  simp only [getA]
  rw [getD_setIf _ _ _ _ (by omega), getD_setIf _ _ _ _ (by omega)]
  by_cases h : i = j
  · subst h; simp [hv]
  · simp only [h, ite_false]; exact hb i hi'

theorem fixAllA_inB (M : Mdl) (x : Nat → Int) (lo0 hi0 : Array Int) : ∀ (F : List (Nat × Int)) (lo hi : Array Int),
    lo.size = M.n ∧ hi.size = M.n → InB M x (getA lo) (getA hi) →
    (∀ jv ∈ F, jv.1 < M.n ∧ x jv.1 = other (lo0.getD jv.1 0) (hi0.getD jv.1 0) jv.2) →
    InB M x (getA (fixAllA lo0 hi0 F lo hi).1) (getA (fixAllA lo0 hi0 F lo hi).2)
  | [], lo, hi, _, hb, _ => hb
  | (j, v) :: F, lo, hi, hs, hb, hF => by
    simp only [fixAllA]
    have hj := hF (j, v) (by simp)
    apply fixAllA_inB M x lo0 hi0 F
    · simp [hs]
    · exact setIf_inB M x lo hi j _ hs hj.1 hb hj.2
    · exact fun jv h => hF jv (by simp [h])

/-- **Soundness of the array checker.** -/
theorem chkA_sound (M : Mdl) (S lim : Int) (x : Nat → Int) (hx : Ok M x) :
    ∀ (t : Tree) (lo hi : Array Int), chkA M S lim t lo hi = true → InB M x (getA lo) (getA hi) →
      S * sumTo (fun j => M.obj j * x j) M.n < lim
  | .leaf w, lo, hi, h, hb => by
    simp only [chkA, Bool.and_eq_true, decide_eq_true_eq] at h
    have := key_bnd M S w x _ _ h.1 hx hb; omega
  | .fix w fx t, lo, hi, h, hb => by
    simp only [chkA, Bool.and_eq_true, List.all_eq_true, sizeOk, beq_iff_eq] at h
    obtain ⟨⟨⟨hs, hw⟩, hfx⟩, ht⟩ := h
    by_cases hex : ∃ jv ∈ fx, x jv.1 = jv.2
    · obtain ⟨⟨j, v⟩, hmem, hxv⟩ := hex
      have hf := hfx (j, v) hmem
      simp only [fixOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hf
      have := key_fix M S w x _ _ hw hx hb j hf.1.1.1
      simp only at hxv; rw [hxv] at this; omega
    · apply chkA_sound M S lim x hx t _ _ ht
      apply fixAllA_inB M x lo hi fx lo hi hs hb
      intro ⟨j, v⟩ hmem
      have hf := hfx (j, v) hmem
      simp only [fixOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, getA] at hf
      obtain ⟨⟨⟨hj, hlh⟩, hv⟩, -⟩ := hf
      have hv' : v = lo.getD j 0 ∨ v = hi.getD j 0 := by simpa using hv
      have hlh' : hi.getD j 0 = lo.getD j 0 + 1 := by simpa using hlh
      have hne : x j ≠ v := fun e => hex ⟨(j, v), hmem, e⟩
      have := hb j hj
      simp only [getA] at this
      refine ⟨hj, ?_⟩
      simp only [other]
      rcases hv' with rfl | rfl
      · simp only [ite_true]; omega
      · split <;> omega
  | .split j t0 t1, lo, hi, h, hb => by
    simp only [chkA, Bool.and_eq_true, decide_eq_true_eq, sizeOk, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨hs, hj⟩, hlh⟩, h0⟩, h1⟩ := h
    have := hb j hj
    simp only [getA] at this
    by_cases hx0 : x j = lo.getD j 0
    · exact chkA_sound M S lim x hx t0 _ _ h0 (setIf_inB M x lo hi j _ hs hj hb hx0)
    · exact chkA_sound M S lim x hx t1 _ _ h1 (setIf_inB M x lo hi j _ hs hj hb (by omega))

end Bound
