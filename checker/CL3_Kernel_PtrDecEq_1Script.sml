Theory CL3_Kernel_PtrDecEq_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.withPtrEq_eq  Kernel_PtrDecEq.lean:31 *)
(* erased: no HOL counterpart (withPtrEq is the pointer-test primitive of Init.Util, erased; its equation holds by rfl and no reachable declaration uses it) *)
