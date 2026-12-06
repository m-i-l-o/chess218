import Bound.Model
import Bound.CertData
namespace Bound

/-- The certificate passes the check (computed by compiled code). -/
theorem cert_ok : certOk cert scale boundNum = true := by native_decide

/-- **Abstract bound.** Any assignment of the variables that satisfies every
    rule in the certificate has objective at most 248.856206 (times 10^6). -/
theorem abstract_bound (x : Nat → Int)
    (h : ∀ rw ∈ cert, eval x rw.1.terms ≤ rw.1.rhs) :
    (scale : Int) * eval x objective ≤ boundNum :=
  bound_of_certOk cert scale boundNum cert_ok x h

end Bound
