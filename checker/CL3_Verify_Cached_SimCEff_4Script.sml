Theory CL3_Verify_Cached_SimCEff_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Level
  CL_Verify_Level_1 CLT_Kernel_Expr CL3_Verify_Cached_SimCEff_1 CL3_Verify_Cached_SimCEff_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.isEquiv_cascade_eq  Verify_Cached_SimCEff.lean:209 *)
Theorem CL_Cached_isEquiv_cascade_eq:
  !(l:CL_Level) (r:CL_Level).
    CL_Level_isEquiv l r =
      (if CL_Level_simplify l = CL_Level_simplify r then
         SOME T
       else
         case CL_Level_leqCore CL_Level_defaultFuel (CL_Level_simplify l) (CL_Level_simplify r) 0 of
           NONE => NONE
         | SOME F => SOME F
         | SOME T => CL_Level_leqCore CL_Level_defaultFuel (CL_Level_simplify r) (CL_Level_simplify l) 0)
Proof
  rw [CL_Level_isEquiv_eq_withoutPtr, CL_Level_leq_def] >>
  Cases_on `CL_Level_leqCore CL_Level_defaultFuel (CL_Level_simplify l)
    (CL_Level_simplify r) 0` >> simp [] >>
  Cases_on `x` >> simp []
QED
