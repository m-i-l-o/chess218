import Bound.Trees235
/-!
# The 235 bound

For each of the 64 squares of the Black king there is a certificate tree
(`data235/t<K>.tree`, produced by a search program). `trees_ok` checks all of them
(compiled code, `native_decide`); `chkA_sound` turns the check into a theorem; the
faithfulness proofs say every rule holds for real positions; `legal_le_model2` says the
model's count bounds White's legal moves. Together: in every reachable position with
White to move, White has at most 235 legal moves.
-/
namespace Bound
open Chess

theorem objective_lt : ∀ q ∈ objective, q.1 < 4741 := by
  have h := cert_ok
  simp only [certOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h.1.1.2

theorem objective2_lt : ∀ q ∈ objective2, q.1 < numVars2 := by
  intro q hq
  simp only [objective2, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with hq | rfl | rfl
  · have := objective_lt q hq; unfold numVars2; omega
  · decide
  · decide

theorem objArr_spec (j : Nat) (hj : j < numVars2) : objArr.getD j 0 = coef objective2 j := by
  unfold objArr
  rw [getD_addTerms _ _ _ _ (by simp [hj])]
  have : (Array.replicate numVars2 (0 : Int)).getD j 0 = 0 := by simp [Array.getD, hj]
  rw [this]; omega

theorem rule_mem {K r : Nat} (hr : r < (rulesA K).size) : (rulesA K).getD r .triv ∈ rulesL K := by
  unfold rulesA at *
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray]
  have hr' : r < (rulesL K).length := by simpa using hr
  rw [List.getElem?_eq_getElem hr']
  exact List.getElem_mem hr'

theorem xv2_nonneg (p : Position) (K j : Nat) : 0 ≤ xv2 p K j := by
  unfold xv2 c1Val c2Val
  split
  · exact bVal_nonneg _ _ _
  · split
    · split <;> omega
    · split
      · split <;> omega
      · exact xv_nonneg _ _

theorem hiArr_spec (j : Nat) (hj : j < numVars2) :
    hiArr.getD j 0 = if 4736 ≤ j ∧ j < 4741 then 8 else 1 := by
  unfold hiArr
  rw [← Array.getElem_eq_getD (h := by simp [hj]) 0, Array.getElem_ofFn]

theorem xv2_le (p : Position) (hA : Admissible p) (K j : Nat) (hj : j < numVars2) :
    xv2 p K j ≤ hiArr.getD j 0 := by
  rw [hiArr_spec j hj]
  by_cases hlow : j < 4741
  · rw [xv2_low p K hlow]
    have := valid_upper p hA (v := j) (by unfold numVars; omega)
    simp only [Rule.terms, Rule.rhs, eval] at this
    split <;> split at this <;> omega
  · unfold xv2 c1Val c2Val numVars2 at *
    split
    · have := bVal_le_one p K (j - 4741); split <;> omega
    · split
      · split <;> split <;> omega
      · split
        · split <;> split <;> omega
        · omega

theorem getA_eq (a : Array Int) (j : Nat) : getA a j = a.getD j 0 := rfl

theorem loArr_spec (j : Nat) (hj : j < numVars2) : loArr.getD j 0 = 0 := by
  unfold loArr; simp [Array.getD, hj]

/-- **The model bound for one square.** -/
theorem model_le_235 (p : Position) (K : Nat) (hc : CaseK p K) :
    eval (xv p) objective + c1Val p + c2Val p ≤ 235 := by
  have hK := hc.lt
  have hT := List.all_eq_true.1 trees_ok K (List.mem_range.2 hK)
  have hW := List.all_eq_true.1 (List.all_eq_true.1 rules_wf K (List.mem_range.2 hK))
  have hok : Ok (mdlOf K) (xv2 p K) := by
    intro r hr
    exact valid2 p K hc _ (hW _ (rule_mem hr))
  have hb : InB (mdlOf K) (xv2 p K) (getA loArr) (getA hiArr) := by
    intro j hj
    have hj' : j < numVars2 := hj
    rw [getA_eq, getA_eq, loArr_spec j hj']
    exact ⟨xv2_nonneg p K j, xv2_le p hc.adm K j hj'⟩
  have h := chkA_sound (mdlOf K) 1000000 236000000 (xv2 p K) hok (treeOf K) loArr hiArr hT hb
  have e : sumTo (fun j => (mdlOf K).obj j * xv2 p K j) (mdlOf K).n = eval (xv2 p K) objective2 := by
    rw [eval_eq_sum _ _ numVars2 objective2_lt]
    apply sumTo_congr; intro j hj
    simp only [mdlOf, mkMdl]; rw [objArr_spec j hj]
  rw [e] at h
  have e2 : eval (xv2 p K) objective2 = eval (xv p) objective + c1Val p + c2Val p := by
    unfold objective2
    rw [eval_append, eval_congr_low p K _ objective_lt]
    have e1 : xv2 p K vC1 = c1Val p := by unfold xv2 vC1; simp
    have e2' : xv2 p K vC2 = c2Val p := by unfold xv2 vC2; simp
    simp only [eval, e1, e2']; omega
  rw [e2] at h
  omega

/-- **Main theorem.** In every position reachable in a real game, with White to move,
    White has at most 235 legal moves. -/
theorem reachable_white_le_235 {g : Game} (h : Reachable g) (hw : g.pos.turn = .white) :
    (legalMoves g.pos).length ≤ 235 := by
  obtain ⟨K, hc⟩ := reachable_case h hw
  have h1 := legal_le_model2 g.pos hc.adm hw
  have h2 := model_le_235 g.pos K hc
  omega

end Bound
