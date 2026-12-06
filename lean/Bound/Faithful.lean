import Bound.DirW
import Bound.Check
/-!
# Every certificate rule holds for every admissible position
-/
namespace Bound
open Chess

theorem cert_wf : cert.all (fun rw => rw.1.wf) = true := by decide +kernel

theorem valid_rule (p : Position) (hA : Admissible p) (r : Rule) (hr : r.wf = true) :
    eval (xv p) r.terms ≤ r.rhs := by
  cases r with
  | oneKing => exact valid_oneKing p hA
  | matQ => exact (valid_mat p).1
  | matN => exact (valid_mat p).2.1
  | matBl => exact (valid_mat p).2.2.1
  | matBd => exact (valid_mat p).2.2.2
  | matSum => exact valid_matSum p hA
  | units => exact valid_units p hA
  | needPiece s t =>
    simp only [Rule.wf, Bool.and_eq_true, decide_eq_true_eq] at hr
    exact valid_needPiece p hr.1.1 hr.1.2
  | needPawn s j =>
    simp only [Rule.wf, Bool.and_eq_true, decide_eq_true_eq] at hr
    exact valid_needPawn p hr.1 hr.2
  | «prefix» s t =>
    simp only [Rule.wf, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      List.contains_iff_mem] at hr
    obtain ⟨⟨⟨⟨hs, ht⟩, hd⟩, -⟩, h4⟩ := hr
    have h4' : 4 ∉ kindsFor s t := by
      intro hm; have : (kindsFor s t).contains 4 = true := List.contains_iff_mem.2 hm
      rw [this] at h4; exact Bool.noConfusion h4
    exact valid_prefix p hs ht hd h4'
  | dirW t d =>
    simp only [Rule.wf, Bool.and_eq_true, decide_eq_true_eq] at hr
    exact valid_dirW p hr.1 hr.2
  | upper v =>
    simp only [Rule.wf, decide_eq_true_eq] at hr
    exact valid_upper p hA hr
  | nonneg v => exact valid_nonneg p v

/-- **The model bound for real positions.** For every admissible position,
    the move count the model assigns is at most 248.856206. -/
theorem model_bound (p : Position) (hA : Admissible p) :
    (scale : Int) * eval (xv p) objective ≤ boundNum := by
  apply abstract_bound
  intro rw hrw
  have hwf : rw.1.wf = true := by
    have := List.all_eq_true.1 cert_wf rw hrw
    simpa using this
  exact valid_rule p hA rw.1 hwf

/-- Model count at most 248 (it is a whole number). -/
theorem model_le_248 (p : Position) (hA : Admissible p) : eval (xv p) objective ≤ 248 := by
  have := model_bound p hA
  simp only [scale, boundNum] at this
  omega

end Bound
