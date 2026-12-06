import Bound.Tree
/-! # Split trees

A big certificate tree can be cut into a *top* part and many *chunks*. The top part is a tree
whose some subtrees are replaced by `hole i`; chunk `i` is an ordinary `Tree` checked by `chkA`
on its own bound arrays `H i`. The top check `chkT` verifies that at hole `i` the bounds are
exactly `H i`. `chkT_sound` combines: if the top passes and every chunk is sound on `H i`, the
whole region is bounded. Chunks can then live in separate files and be checked in parallel. -/
namespace Bound

inductive TTree where
  | leaf (w : Cert)
  | fix (w : Cert) (fx : List (Nat × Int)) (t : TTree)
  | split (j : Nat) (t0 t1 : TTree)
  | hole (i : Nat)

def chkT (M : Mdl) (S lim : Int) (H : Nat → Array Int × Array Int) : TTree → Array Int → Array Int → Bool
  | .leaf w, lo, hi =>
    wOk M w && decide (bndOf M S w (colArr M w) (getA lo) (getA hi) < lim)
  | .fix w fx t, lo, hi =>
    let col := colArr M w
    let B := bndOf M S w col (getA lo) (getA hi)
    sizeOk M lo hi && wOk M w && fx.all (fixOk M S lim B col (getA lo) (getA hi)) &&
      (let p := fixAllA lo hi fx lo hi; chkT M S lim H t p.1 p.2)
  | .split j t0 t1, lo, hi =>
    sizeOk M lo hi && decide (j < M.n) && decide (hi.getD j 0 = lo.getD j 0 + 1) &&
      chkT M S lim H t0 (lo.setIfInBounds j (lo.getD j 0)) (hi.setIfInBounds j (lo.getD j 0)) &&
      chkT M S lim H t1 (lo.setIfInBounds j (hi.getD j 0)) (hi.setIfInBounds j (hi.getD j 0))
  | .hole i, lo, hi => lo == (H i).1 && hi == (H i).2

/-- What a chunk provides: every admissible point inside its bounds is below the limit. -/
def ChunkOk (M : Mdl) (S lim : Int) (x : Nat → Int) (b : Array Int × Array Int) : Prop :=
  InB M x (getA b.1) (getA b.2) → S * sumTo (fun j => M.obj j * x j) M.n < lim

theorem chunkOk_of_chkA (M : Mdl) (S lim : Int) (x : Nat → Int) (hx : Ok M x) (t : Tree)
    (b : Array Int × Array Int) (h : chkA M S lim t b.1 b.2 = true) : ChunkOk M S lim x b :=
  fun hb => chkA_sound M S lim x hx t b.1 b.2 h hb

/-- **Soundness of split trees.** -/
theorem chkT_sound (M : Mdl) (S lim : Int) (H : Nat → Array Int × Array Int) (x : Nat → Int)
    (hx : Ok M x) (hH : ∀ i, ChunkOk M S lim x (H i)) :
    ∀ (t : TTree) (lo hi : Array Int), chkT M S lim H t lo hi = true → InB M x (getA lo) (getA hi) →
      S * sumTo (fun j => M.obj j * x j) M.n < lim
  | .hole i, lo, hi, h, hb => by
    simp only [chkT, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨h1, h2⟩ := h
    apply hH i; rw [← h1, ← h2]; exact hb
  | .leaf w, lo, hi, h, hb => by
    simp only [chkT, Bool.and_eq_true, decide_eq_true_eq] at h
    have := key_bnd M S w x _ _ h.1 hx hb; omega
  | .fix w fx t, lo, hi, h, hb => by
    simp only [chkT, Bool.and_eq_true, List.all_eq_true, sizeOk, beq_iff_eq] at h
    obtain ⟨⟨⟨hs, hw⟩, hfx⟩, ht⟩ := h
    by_cases hex : ∃ jv ∈ fx, x jv.1 = jv.2
    · obtain ⟨⟨j, v⟩, hmem, hxv⟩ := hex
      have hf := hfx (j, v) hmem
      simp only [fixOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hf
      have := key_fix M S w x _ _ hw hx hb j hf.1.1.1
      simp only at hxv; rw [hxv] at this; omega
    · apply chkT_sound M S lim H x hx hH t _ _ ht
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
    simp only [chkT, Bool.and_eq_true, decide_eq_true_eq, sizeOk, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨hs, hj⟩, hlh⟩, h0⟩, h1⟩ := h
    have := hb j hj
    simp only [getA] at this
    by_cases hx0 : x j = lo.getD j 0
    · exact chkT_sound M S lim H x hx hH t0 _ _ h0 (setIf_inB M x lo hi j _ hs hj hb hx0)
    · exact chkT_sound M S lim H x hx hH t1 _ _ h1 (setIf_inB M x lo hi j _ hs hj hb (by omega))

end Bound
