Theory CL3_Cached_Decls_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Cached_Decls CLT3_Cached_Justify CLT3_Cached_StateC
  CLT3_Kernel_Env CLT3_Kernel_FEnv CLT3_Kernel_NatOpPinSet CLT_Kernel_Env CL_T3FEnvOk CL_T3InstancesPairM
  CL_T3PairM CL_T3TeleS CL_T3Triple CLT3_Kernel_Error CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_Expr
  CLT3_Kernel_Basis
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.DeclsRun  Cached_Decls.lean:60 *)
Inductive CL_Cached_DeclsRun:
[CL_Cached_DeclsRun_nil:]
  (!(p:num # CL_FEnv). CL_Cached_DeclsRun mode pins maxNatSize J [] p p)
[CL_Cached_DeclsRun_cons:]
  (!(pd:CL_Declaration) (ds:CL_Declaration list) (p:num # CL_FEnv) (p1:num # CL_FEnv) (p':num # CL_FEnv).
     CL_Cached_declStep mode pins maxNatSize J p pd = CL_Except_ok p1 /\
     CL_Cached_DeclsRun mode pins maxNatSize J ds p1 p' ==>
     CL_Cached_DeclsRun mode pins maxNatSize J (pd :: ds) p p')
End

(* Lean: ConLeche.Cached.declStep_ok  Cached_Decls.lean:69 *)
Theorem CL_Cached_declStep_ok:
  !(mode:CL_CheckMode) (pins:CL_NatOpPinSet list) (maxNatSize:num) (J:CL_Cached_Solution option) (p:num # CL_FEnv) (q:num # CL_FEnv) (pd:CL_Declaration).
    CL_Cached_declStep mode pins maxNatSize J p pd = CL_Except_ok q ==>
    (?(fe':CL_FEnv).
       (?(s':CL_Cached_CState).
          q = (FST p + 1, fe') /\
          CL_Cached_checkRecordC mode pins J (SND p) pd
            (<| constTyAt := FEMPTY ; constValAt := FEMPTY ; ruleBodyAt := FEMPTY ; whnfCoreC := FEMPTY ; whnfCoreCheapC := FEMPTY ; whnfC := FEMPTY ; inferC := FEMPTY ; inferIOC := FEMPTY ; defeqC := FEMPTY ; lsimpC := FEMPTY ; lnzC := FEMPTY ; eqvC := FEMPTY ; instC := FEMPTY ; eagerMemos := (<| whnfCoreC := FEMPTY ; whnfCoreCheapC := FEMPTY ; whnfC := FEMPTY ; inferC := FEMPTY ; inferIOC := FEMPTY ; defeqC := FEMPTY |> : CL_Cached_ModeMemos) ; maxNatSize := maxNatSize |> : CL_Cached_CState) =
            CL_Except_ok (fe', s')))
Proof
  rpt gen_tac >> simp [CL_Cached_declStep_def] >>
  IF_CASES_TAC >> simp [] >> CASE_TAC >> simp [] >>
  CASE_TAC >> simp []
QED
