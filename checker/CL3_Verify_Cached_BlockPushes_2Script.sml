Theory CL3_Verify_Cached_BlockPushes_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Env CLT3_Kernel_Inductives_BlockShape CLT_Kernel_Expr CLT_Kernel_Name
  CLT3_Kernel_FEnv CLT3_Kernel_Env CLT3_Kernel_Inductives_ClassRead CLT3_Kernel_Inductives_Positivity
  CLT3_Kernel_Inductives_RecCheck CLT3_Kernel_Install CLT3_Kernel_Inductives_BlockInstall
  CLT3_Kernel_Inductives_StreamRecs CL3_Verify_Inductives_StreamRecsInv_1 CL3_Verify_Inductives_StreamRecsInv_2
  CL3_Kernel_Inductives_StreamRecs_1 CL3_Kernel_Inductives_BlockInstall_1 CL3_Verify_Inductives_BlockInv_1
  CL3_Verify_Inductives_BlockInv_2 CL3_Verify_Inductives_BlockInv_3 CL3_Verify_Inductives_BlockInv_4
  CL3_Kernel_Inductives_GenRec_1 CL3_Kernel_Install_1 CL3_Kernel_Inductives_RecCheck_1
  CL3_Verify_Cached_GenRecC_1 CL3_Verify_Cached_GenRecC_2 CL3_Verify_Cached_GenRecC_3
  CL3_Verify_Cached_GenRecC_4 CL3_Verify_Cached_GenRecC_5 CL3_Verify_Cached_GenRecC_6
  CL3_Verify_Cached_GenRecC_7 CL3_Verify_Cached_GenRecC_8 CL3_Verify_Cached_GenRecC_9
  CL3_Verify_Cached_GenRecC_10 CL3_Verify_Cached_GenRecC_11 CL3_Verify_Cached_GenRecC_12
  CL3_Verify_Cached_GenRecC_13 CL3_Verify_Cached_GenRecC_14 CL3_Verify_Cached_GenRecC_15
  CL3_Verify_Cached_GenRecC_16 CL3_Verify_Cached_GenRecC_17 CL3_Verify_Cached_GenRecC_18
  CL3_Verify_Cached_GenRecC_19 CL3_Verify_Cached_GenRecC_20 CL3_Verify_Cached_GenRecC_21
  CL3_Verify_Cached_GenRecC_22 CL3_Verify_Cached_GenRecC_23 CL3_Verify_Cached_GenRecC_24
  CL3_Verify_Cached_GenRecC_25 CL3_Verify_Cached_GenRecC_26 CL3_Verify_Cached_GenRecC_27
  CL3_Verify_Cached_GenRecC_28 CL3_Verify_Cached_GenRecC_29 CL3_Verify_Cached_GenRecC_30
  CL3_Verify_Cached_GenRecC_31 CL3_Verify_Cached_GenRecC_32 CL3_Verify_Cached_GenRecC_33
  CL3_Verify_Cached_GenRecC_34 CL3_Verify_Cached_GenRecC_35 CL3_Verify_Cached_GenRecC_36
  CL3_Verify_Cached_GenRecC_37 CL3_Kernel_Inductives_BlockTail_1 CL3_Kernel_CheckerBase_1
  CL3_Verify_Cached_BlockPushes_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.blockInstall_of_checks  Verify_Cached_BlockPushes.lean:270 *)
Theorem CL_blockInstall_of_checks:
  !(FF:num) (env:CL_Env) (env1:CL_Env) (block:CL_ConstantInfo list) (p0:CL_BlockShape) (p1:CL_BlockShape) (params:CL_Expr list) (tbl:CL_NestCtorNf list) (rd:CL_ClassRead) (Ms0:CL_TargetMajor list) (nestedBit:bool) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (Q:CL_ProjTable list).
    CL_checkBlockInds_CheckM (CL_fueledOps CL_CheckMode_verified FF) env p0 (CL_blockIsRec p0) =
      CL_Except_ok (env1, p1) ==>
    CL_checkBlockClasses_CheckM (CL_fueledOps CL_CheckMode_verified FF) (CL_mkFEnv env1) p1 params =
      CL_Except_ok (rd, Ms0) ==>
    CL_genRecCheck_CheckM (CL_fueledOps CL_CheckMode_verified FF)
      (CL_mkFEnv (CL_consBlockCtors p1.nP (CL_BlockShape_ctorGroups p1) env1))
      p1
      nestedBit
      params
      tbl
      rd
      Ms0
      block =
      CL_Except_ok out ==>
    CL_streamKCheck_CheckM p1 p1.recs out = CL_Except_ok () ==>
    (!(fe:CL_FEnv).
       CL_FEnv_ok fe ==>
       CL_streamRecsCheck_CheckM (CL_fueledOps CL_CheckMode_verified FF) fe p1.recs out = CL_Except_ok () ==>
       CL_Env_pushDelta env (CL_blockConstants p0) Q =
         CL_Env_pushDelta
           (CL_consBlockRecsT p1 0 (CL_streamRecs p1.recs out)
              (CL_consBlockCtors p1.nP (CL_BlockShape_ctorGroups p1) env1))
           []
           Q)
Proof
  rpt strip_tac >>
  drule CL_checkBlockInds_shape >> strip_tac >>
  `p1.recs = p0.recs /\ p1.nP = p0.nP /\
   CL_BlockShape_ctorGroups p1 = CL_BlockShape_ctorGroups p0 /\
   CL_BlockShape_k p0 = CL_BlockShape_k p1 /\ p1.members = p0.members /\
   (!i. CL_blockCapsAt p1 i (CL_blockIsRec p0) =
        CL_blockCapsAt p0 i (CL_blockIsRec p0))` by
    asm_simp_tac (srw_ss()) [CL_BlockShape_withSort_def,
      CL_BlockShape_ctorGroups_def, CL_BlockShape_k_def,
      CL_blockCapsAt_def, CL_BlockShape_memberNames_def] >>
  qpat_x_assum `CL_FEnv_ok fe` (fn hok =>
    mp_tac (Q.SPECL [`p1.recs`, `out`]
      (MP (Q.SPECL [`CL_fueledOps CL_CheckMode_verified FF`, `fe`]
         CL_streamRecsCheck_inv) hok)) >> assume_tac hok) >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  mp_tac (Q.SPECL [`p1`, `p1.recs`, `out`] CL_streamKCheck_inv) >>
  impl_tac >- first_assum ACCEPT_TAC >> disch_tac >>
  mp_tac (SIMP_RULE (srw_ss()) [CL_FEnv_ok_mkFEnv]
    (Q.SPEC `CL_mkFEnv (CL_consBlockCtors p1.nP (CL_BlockShape_ctorGroups p1) env1)`
      (SIMP_RULE (srw_ss()) [CL_FEnv_ok_mkFEnv]
        (Q.SPECL [`CL_CheckMode_verified`, `CL_mkFEnv env1`] CL_genRecCheck_outMajor)))) >>
  disch_then (qspecl_then [`p1`, `nestedBit`, `params`, `tbl`, `rd`, `Ms0`, `block`, `out`, `FF`]
    mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- first_assum ACCEPT_TAC >> disch_tac >>
  mp_tac (Q.SPECL [`p1`, `nestedBit`, `params`, `tbl`, `rd`, `Ms0`, `block`, `out`, `FF`]
    (SIMP_RULE (srw_ss()) [CL_FEnv_ok_mkFEnv]
      (Q.SPECL [`CL_CheckMode_verified`,
        `CL_mkFEnv (CL_consBlockCtors p1.nP (CL_BlockShape_ctorGroups p1) env1)`]
        CL_Cached_genRecCheck_outCv))) >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  qpat_x_assum `p1 = CL_BlockShape_withSort _ _` kall_tac >>
  `CL_blockRecs p1 p1.recs = CL_blockRecInfosTF p1 0 (CL_streamRecs p1.recs out)` by
    (irule CL_blockRecs_eq_infos >> SIMP_TAC (srw_ss()) [] >> conj_tac >>
     TRY (first_assum ACCEPT_TAC) >> rpt strip_tac >>
     let
       fun at_index pat =
         qpat_x_assum pat (qspecl_then [`i`, `rc`, `oo`] mp_tac) >>
         (impl_tac >- first_assum ACCEPT_TAC) >>
         (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac
     in
       at_index `!j rc g. _ ==> _ ==> CL_streamRecCheck_CheckM _ _ rc g = _` >>
       at_index `!i rc oo. _ ==> _ ==> (rc.isK <=> _)` >>
       at_index `!i rc oo. _ ==> _ ==> rc.tgt = _ /\ _` >>
       at_index `!i rc oo. _ ==> _ ==> FST oo = _`
     end >>
     mp_tac (Q.SPECL [`CL_fueledOps CL_CheckMode_verified FF`, `fe`] CL_streamRecCheck_inv) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspecl_then [`rc`, `oo`] mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     strip_tac >>
     PURE_REWRITE_TAC [CL_RecAgrees_def] >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `CL_blockRecs p0 p0.recs = CL_blockRecs p1 p0.recs` by
    (irule CL_blockRecs_congr >> first_assum ACCEPT_TAC) >>
  `CL_blockRecs p0 p0.recs = CL_blockRecInfosTF p1 0 (CL_streamRecs p1.recs out)` by
    (qpat_x_assum `CL_blockRecs p0 p0.recs = CL_blockRecs p1 p0.recs` SUBST1_TAC >>
     qpat_x_assum `p1.recs = p0.recs` (SUBST1_TAC o SYM) >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `env1 = CL_consBlockInds _ _ _ _ _` SUBST1_TAC >>
  asm_simp_tac (srw_ss()) [CL_Env_pushDelta_def, CL_blockConstants_def,
    CL_blockFormers_def, CL_blockCtors_def, CL_consBlockRecsT_eq_infos,
    CL_consBlockCtors_eq, CL_consBlockInds_consts', REVERSE_APPEND,
    APPEND_ASSOC, pairTheory.ELIM_UNCURRY, LET_THM]
QED
