Theory CL_T3InstancesPairM
Ancestors list option arithmetic words integer finite_map pred_set gcd string rich_list CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CL_T3PairM CLT3_Kernel_Error
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.liftFueled  (trusted, monad-generic; instance at PairM) *)
Definition CL_liftFueled_PairM_def:
  (CL_liftFueled_PairM : CL_String -> 'alpha option -> (CL_CheckError, 'alpha) CL_Except # (CL_CheckError, 'alpha) CL_Except)
    (what:CL_String)
    (SOME (a:'alpha)) =
    CL_PairM_pure a /\
  (CL_liftFueled_PairM : CL_String -> 'alpha option -> (CL_CheckError, 'alpha) CL_Except # (CL_CheckError, 'alpha) CL_Except)
    (what:CL_String)
    NONE =
    CL_PairM_throw (CL_CheckError_notImplemented (I (CL_Str "resource limit: fuel exhausted: ") ++ I what))
End
