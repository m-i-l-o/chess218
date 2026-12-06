import Bound.BlackKing
import Bound.Parse
/-! # 218: the generic step

For any Black-king square `K` and any certificate tree `t` that passes `chkA` with
limit 219·S, the model value of every position in case `K` is at most 218.
The per-square trees live in `Bound/T218/K<k>.lean`; `Final218` assembles them. -/
namespace Bound.V218
open Bound Chess

def mdlOf (K : Nat) : Mdl := mkMdl (rulesA K) K objArr

/-- Every listed rule meets its side conditions. -/
theorem rules_wf : (List.range 64).all (fun K => (rulesL K).all (Rule2.wf2 K)) = true := by
  native_decide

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


/-- Square `K` is settled: every admissible model point within the root bounds is below 219. -/
def Sq218 (K : Nat) : Prop :=
  ∀ x, Ok (mdlOf K) x → InB (mdlOf K) x (getA loArr) (getA hiArr) →
    1000000 * sumTo (fun j => (mdlOf K).obj j * x j) (mdlOf K).n < 219000000

theorem sq_of_chkA (K : Nat) (t : Tree) (hT : chkA (mdlOf K) 1000000 219000000 t loArr hiArr = true) :
    Sq218 K := fun x hx hb => chkA_sound _ _ _ x hx t _ _ hT hb

/-- An impossible bound pair, used for unused hole numbers. -/
def noBnd : Array Int × Array Int := (#[1], #[0])

theorem chunk_noBnd (K : Nat) (x : Nat → Int) : ChunkOk (mdlOf K) 1000000 219000000 x noBnd := by
  intro hb
  have h := hb 0 (by simp [mdlOf, mkMdl, numVars2])
  simp [noBnd, getA] at h
  omega

theorem sq_of_chkT (K : Nat) (H : Nat → Array Int × Array Int) (t : TTree)
    (hT : chkT (mdlOf K) 1000000 219000000 H t loArr hiArr = true)
    (hH : ∀ i x, Ok (mdlOf K) x → ChunkOk (mdlOf K) 1000000 219000000 x (H i)) : Sq218 K :=
  fun x hx hb => chkT_sound _ _ _ H x hx (fun i => hH i x hx) t _ _ hT hb

/-- `P` holds for every element (unfolds to a plain conjunction, easy to supply). -/
def allP {α : Type} (P : α → Prop) : List α → Prop
  | [] => True
  | a :: l => P a ∧ allP P l

theorem allP_getD {α : Type} (P : α → Prop) (d : α) (hd : P d) :
    ∀ (L : List α) (i : Nat), allP P L → P (L.getD i d)
  | [], i, _ => by simpa [List.getD] using hd
  | _ :: _, 0, h => by simpa [List.getD] using h.1
  | _ :: l, i + 1, h => by simpa [List.getD_cons_succ] using allP_getD P d hd l i h.2

/-- A split square: a top tree whose hole `i` is the `i`-th chunk's bounds, every chunk proven. -/
theorem sq_of_chunks (K : Nat) (L : List (Array Int × Array Int)) (t : TTree)
    (hT : chkT (mdlOf K) 1000000 219000000 (fun i => L.getD i noBnd) t loArr hiArr = true)
    (hL : allP (fun b => ∀ x, Ok (mdlOf K) x → ChunkOk (mdlOf K) 1000000 219000000 x b) L) :
    Sq218 K :=
  sq_of_chkT K _ t hT fun i x hx =>
    allP_getD (fun b => ∀ x, Ok (mdlOf K) x → ChunkOk (mdlOf K) 1000000 219000000 x b) noBnd
      (fun x _ => chunk_noBnd K x) L i hL x hx

theorem model_le_218_of (p : Position) (K : Nat) (hc : CaseK p K) (hS : Sq218 K) :
    eval (xv p) objective + c1Val p + c2Val p ≤ 218 := by
  have hK := hc.lt
  have hW := List.all_eq_true.1 (List.all_eq_true.1 rules_wf K (List.mem_range.2 hK))
  have hok : Ok (mdlOf K) (xv2 p K) := by
    intro r hr
    exact valid2 p K hc _ (hW _ (rule_mem hr))
  have hb : InB (mdlOf K) (xv2 p K) (getA loArr) (getA hiArr) := by
    intro j hj
    have hj' : j < numVars2 := hj
    rw [getA_eq, getA_eq, loArr_spec j hj']
    exact ⟨xv2_nonneg p K j, xv2_le p hc.adm K j hj'⟩
  have h := hS (xv2 p K) hok hb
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

/-- If a square's tree passes, White has at most 218 legal moves in every reachable
    position, with White to move, whose Black king is on that square. -/
theorem legal_le_218_of {g : Game} (hw : g.pos.turn = .white) (K : Nat) (hc : CaseK g.pos K)
    (hS : Sq218 K) :
    (legalMoves g.pos).length ≤ 218 := by
  have h1 := legal_le_model2 g.pos hc.adm hw
  have h2 := model_le_218_of g.pos K hc hS
  omega

end Bound.V218
