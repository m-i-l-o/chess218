import Bound.BlackKing
import Bound.Parse
/-! The 64 certificate trees for the 235 bound, and their check. -/
namespace Bound

def treeStrs : Array String := #[
  include_str "data235/t0.tree",
  include_str "data235/t1.tree",
  include_str "data235/t2.tree",
  include_str "data235/t3.tree",
  include_str "data235/t4.tree",
  include_str "data235/t5.tree",
  include_str "data235/t6.tree",
  include_str "data235/t7.tree",
  include_str "data235/t8.tree",
  include_str "data235/t9.tree",
  include_str "data235/t10.tree",
  include_str "data235/t11.tree",
  include_str "data235/t12.tree",
  include_str "data235/t13.tree",
  include_str "data235/t14.tree",
  include_str "data235/t15.tree",
  include_str "data235/t16.tree",
  include_str "data235/t17.tree",
  include_str "data235/t18.tree",
  include_str "data235/t19.tree",
  include_str "data235/t20.tree",
  include_str "data235/t21.tree",
  include_str "data235/t22.tree",
  include_str "data235/t23.tree",
  include_str "data235/t24.tree",
  include_str "data235/t25.tree",
  include_str "data235/t26.tree",
  include_str "data235/t27.tree",
  include_str "data235/t28.tree",
  include_str "data235/t29.tree",
  include_str "data235/t30.tree",
  include_str "data235/t31.tree",
  include_str "data235/t32.tree",
  include_str "data235/t33.tree",
  include_str "data235/t34.tree",
  include_str "data235/t35.tree",
  include_str "data235/t36.tree",
  include_str "data235/t37.tree",
  include_str "data235/t38.tree",
  include_str "data235/t39.tree",
  include_str "data235/t40.tree",
  include_str "data235/t41.tree",
  include_str "data235/t42.tree",
  include_str "data235/t43.tree",
  include_str "data235/t44.tree",
  include_str "data235/t45.tree",
  include_str "data235/t46.tree",
  include_str "data235/t47.tree",
  include_str "data235/t48.tree",
  include_str "data235/t49.tree",
  include_str "data235/t50.tree",
  include_str "data235/t51.tree",
  include_str "data235/t52.tree",
  include_str "data235/t53.tree",
  include_str "data235/t54.tree",
  include_str "data235/t55.tree",
  include_str "data235/t56.tree",
  include_str "data235/t57.tree",
  include_str "data235/t58.tree",
  include_str "data235/t59.tree",
  include_str "data235/t60.tree",
  include_str "data235/t61.tree",
  include_str "data235/t62.tree",
  include_str "data235/t63.tree"]

def treeOf (K : Nat) : Tree := (parseTree (tokens (treeStrs.getD K "")) 0).1

def mdlOf (K : Nat) : Mdl := mkMdl (rulesA K) K objArr

/-- All 64 trees pass the check. -/
theorem trees_ok : (List.range 64).all (fun K => chkA (mdlOf K) 1000000 236000000 (treeOf K) loArr hiArr) = true := by
  native_decide

/-- Every listed rule meets its side conditions. -/
theorem rules_wf : (List.range 64).all (fun K => (rulesL K).all (Rule2.wf2 K)) = true := by
  native_decide

end Bound
