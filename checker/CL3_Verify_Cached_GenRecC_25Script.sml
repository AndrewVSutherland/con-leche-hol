Theory CL3_Verify_Cached_GenRecC_25
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Expr CLT3_Kernel_Name CLT_Kernel_Name CLT3_Kernel_Inductives_RecCheck
  CLT3_Kernel_Inductives_StreamRecs CLT_Kernel_Env CLT3_Kernel_Inductives_BlockShape CLT3_Cached_StateC
  CL3_Verify_Cached_GenRecC_1 CL3_Verify_Cached_GenRecC_2 CL3_Verify_Cached_GenRecC_3
  CL3_Verify_Cached_GenRecC_4 CL3_Verify_Cached_GenRecC_5 CL3_Verify_Cached_GenRecC_6
  CL3_Verify_Cached_GenRecC_7 CL3_Verify_Cached_GenRecC_8 CL3_Verify_Cached_GenRecC_9
  CL3_Verify_Cached_GenRecC_10 CL3_Verify_Cached_GenRecC_11 CL3_Verify_Cached_GenRecC_12
  CL3_Verify_Cached_GenRecC_13 CL3_Verify_Cached_GenRecC_14 CL3_Verify_Cached_GenRecC_15
  CL3_Verify_Cached_GenRecC_16 CL3_Verify_Cached_GenRecC_17 CL3_Verify_Cached_GenRecC_18
  CL3_Verify_Cached_GenRecC_19 CL3_Verify_Cached_GenRecC_20 CL3_Verify_Cached_GenRecC_21
  CL3_Verify_Cached_GenRecC_22 CL3_Verify_Cached_GenRecC_23 CL3_Verify_Cached_GenRecC_24
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.streamKCheck_run  Verify_Cached_GenRecC.lean:888 *)
Theorem CL_Cached_streamKCheck_run:
  !(p:CL_BlockShape) (recs:CL_RecShape list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (s:CL_Cached_CState) (s':CL_Cached_CState) (u:unit).
    CL_streamKCheck p recs out s = CL_Except_ok (u, s') ==>
    s' = s /\ CL_streamKCheck_CheckM p recs out = CL_Except_ok ()
Proof
  gen_tac >> Induct_on `recs` >> Cases_on `out` >>
  simp [CL_streamKCheck_def, CL_streamKCheck_CheckM_def,
        CL_StateT_pure_apply] >>
  rpt gen_tac >> IF_CASES_TAC >>
  fs [CL_StateT_bind_ok, CL_StateT_throw_apply] >>
  metis_tac []
QED
