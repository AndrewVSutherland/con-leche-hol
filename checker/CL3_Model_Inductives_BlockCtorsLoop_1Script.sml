Theory CL3_Model_Inductives_BlockCtorsLoop_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name
  CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CL3_Kernel_Inductives_SumParts_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.memberShapeI  Model_Inductives_BlockCtorsLoop.lean:36 *)
Definition CL_Model_memberShapeI_def:
  (CL_Model_memberShapeI : CL_Name -> CL_Name list -> num -> num -> CL_Level -> bool -> bool -> CL_InductiveShape)
    (TT:CL_Name)
    (lps:CL_Name list)
    (nP:num)
    (nIdx:num)
    (resSort:CL_Level)
    (isProp:bool)
    (large:bool) =
    (<| cvT := (<| name := TT ; levelParams := lps ; type := CL_Expr_sort CL_Level_zero |> : CL_ConstantVal) ; ctors := [] ; nP := nP ; nIdx := nIdx ; cvR := (<| name := CL_Name_anonymous ; levelParams := [] ; type := CL_Expr_sort CL_Level_zero |> : CL_ConstantVal) ; elim := CL_Name_anonymous ; resSort := resSort ; rhss := [] ; large := large ; isProp := isProp |> : CL_InductiveShape)
End
