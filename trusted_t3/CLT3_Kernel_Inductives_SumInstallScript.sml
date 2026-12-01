Theory CLT3_Kernel_Inductives_SumInstall
Ancestors list option arithmetic words integer finite_map pred_set gcd string rich_list CLT_Prelude CLT3_Prelude CLT3_Cached_StateC CLT3_Kernel_Error CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.checkSumTele  ConLeche/Kernel/Inductives/SumInstall.lean:34-39 *)
Definition CL_checkSumTele_def:
  (CL_checkSumTele : num -> CL_ConstantVal -> CL_Cached_CState -> (CL_CheckError, (CL_ConstantVal # CL_Level) # CL_Cached_CState) CL_Except)
    n
    (cvTa0:CL_ConstantVal) =
    case CL_Expr_stripPis n cvTa0.type of
      SOME (_, CL_Expr_sort s) => CL_StateT_pure (cvTa0, s)
    | _ =>
          CL_StateT_throw
            (CL_CheckError_invalid
               (CL_Str "direct sum: type former does not reduce to a sort after its parameters and indices"))
End

(* Lean: ConLeche.sumRules  ConLeche/Kernel/Inductives/SumInstall.lean:128-134 *)
Definition CL_sumRules_def:
  CL_sumRules ((c:CL_ConstantVal # num) :: (cs:(CL_ConstantVal # num) list)) (rhs :: rhss) =
    (<| ctor := (FST c).name ; nfields := SND c ; fire := CL_RecRuleFire_plain ; rhs := rhs |> : CL_RecRule) ::
      CL_sumRules cs rhss /\
  CL_sumRules _ _ = []
End
