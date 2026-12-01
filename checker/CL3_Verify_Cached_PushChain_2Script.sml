Theory CL3_Verify_Cached_PushChain_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Error CLT_Kernel_Env CLT3_Cached_CheckerC
  CLT3_Kernel_Inductives_BlockInstall CLT3_Cached_IndBlock CLT_Kernel_Expr CLT3_Kernel_Inductives_BlockShape
  CLT_Kernel_Name CLT3_Kernel_Env CLT3_Kernel_Inductives_ClassRead CLT3_Kernel_Inductives_RecCheck
  CLT3_Cached_StateC CLT3_Kernel_FEnv CLT3_Kernel_Inductives_BlockTail CLT3_Cached_IndPositivity
  CL3_Verify_Cached_IndPositivityC_1 CL3_Verify_Cached_IndPositivityC_2 CL3_Verify_Cached_IndPositivityC_3
  CL3_Verify_Cached_IndBlockC_1 CL3_Verify_Cached_IndBlockC_2 CL3_Kernel_Inductives_BlockInstall_1
  CL3_Verify_Cached_DeclPushes_1 CL3_Verify_Cached_DeclPushes_2 CL3_Verify_Cached_DeclPushes_3
  CL3_Verify_Cached_DeclPushes_4 CL3_Verify_Cached_DeclPushes_5 CL3_Kernel_Inductives_GenRec_1
  CL3_Kernel_Inductives_Positivity_1 CL3_Verify_Cached_PushChain_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem blockPass_consBlockIndsF_ok[local]:
  !cvs p rec i fe. CL_FEnv_ok fe ==>
    CL_FEnv_ok (CL_Cached_consBlockIndsF p rec cvs i fe)
Proof
  Induct >> simp [CL_Cached_consBlockIndsF_def, CL_FEnv_ok_push]
QED

(* Lean: ConLeche.Cached.checkBlockPassS_push  Verify_Cached_PushChain.lean:241 *)
Theorem CL_Cached_checkBlockPassS_push:
  !(mode:CL_CheckMode) (env:CL_Env) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    CL_Cached_PushChain env fe ==>
    (!(p0:CL_BlockShape) (isRec:bool).
       MAP (\(x:CL_MemberShape). x.declared.name) p0.members =
         MAP (\(x:CL_MemberShape). x.cvT.name) p0.members ==>
       ALL_DISTINCT (MAP (\(x:CL_MemberShape). x.cvT.name) p0.members) ==>
       CL_Cached_Yields (CL_Cached_checkBlockPassS mode fe p0 isRec)
         (\(r:CL_FEnv CL_BlockPass).
            CL_Cached_PushChain env r.env1 /\
            r.p.members = p0.members /\
            r.p.recs = p0.recs /\
            r.p.nP = p0.nP /\
            (!(c:CL_ConstantVal # num).
               MEM c (CL_BlockShape_allCtors p0) ==> CL_FEnv_findQ r.env1 (FST c).name = NONE) /\
            (!(ms:CL_MemberShape). MEM ms p0.members ==> CL_FEnv_findQ fe ms.cvT.name = NONE) /\
            (!(n:CL_Name).
               CL_FEnv_findQ r.env1 n = NONE ==>
               ~MEM n (MAP (\(x:CL_MemberShape). x.cvT.name) p0.members) /\ CL_FEnv_findQ fe n = NONE)))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  REWRITE_TAC [CL_Cached_Yields_def, CL_Cached_checkBlockPassS_def] >>
  map_every qx_gen_tac [`st0`,`res`,`stf`] >>
  disch_then mp_tac >>
  SIMP_TAC (srw_ss()) [Once CL_StateT_bind_ok, LET_THM] >>
  disch_then (qx_choose_then `fp` (qx_choose_then `s1` strip_assume_tac)) >>
  Cases_on `fp` >> rename1 `CL_Cached_checkBlockIndsC _ _ _ _ _ = CL_Except_ok ((fe1,p1),_)` >>
  qpat_x_assum `CL_FEnv_ok fe` (fn ok =>
    assume_tac ok >> mp_tac (Q.SPECL [`p0`,`isRec`]
      (MP (Q.SPECL [`mode`,`fe`] CL_Cached_checkBlockIndsC_fresh) ok))) >>
  PURE_REWRITE_TAC [CL_Cached_Yields_def] >>
  disch_then (qspecl_then [`st0`,`(fe1,p1)`,`s1`] mp_tac) >>
  simp [] >> strip_tac >>
  `MAP (\(x:CL_ConstantVal). x.name) (MAP (\(x:CL_MemberShape). x.declared) p0.members) =
   MAP (\(x:CL_MemberShape). x.cvT.name) p0.members` by simp [MAP_MAP_o, o_DEF] >>
  `CL_Cached_FreshNames fe.env
    (MAP (\(x:CL_ConstantVal). x.name) (MAP (\(x:CL_MemberShape). x.declared) p0.members))` by
    (asm_rewrite_tac [CL_Cached_FreshNames_def] >>
     drule_all CL_Cached_PushChain_findQ >>
     simp [MEM_MAP, PULL_EXISTS] >> metis_tac []) >>
  `CL_Cached_PushChain env fe1` by
    (once_asm_rewrite_tac [] >> irule CL_Cached_consBlockIndsF_push >> simp []) >>
  `CL_FEnv_ok fe1` by
    (once_asm_rewrite_tac [] >> irule blockPass_consBlockIndsF_ok >> simp []) >>
  RULE_ASSUM_TAC (SIMP_RULE (srw_ss()) [LET_THM, pairTheory.UNCURRY]) >>
  qpat_x_assum `CL_StateT_bind CL_Cached_flushC _ s1 = _` mp_tac >>
  SIMP_TAC (srw_ss()) [Once CL_StateT_bind_ok, LET_THM] >> strip_tac >>
  qpat_x_assum `CL_StateT_bind (CL_Cached_checkBlockCtorsC _ _ _ _ _) _ _ = _` mp_tac >>
  SIMP_TAC (srw_ss()) [Once CL_StateT_bind_ok, LET_THM] >> strip_tac >>
  rename1 `CL_Cached_checkBlockCtorsC mode fe1 fe1 p1 p1.members s2 = CL_Except_ok (u,s3)` >>
  qpat_x_assum `CL_FEnv_ok fe1` (fn ok =>
    assume_tac ok >> mp_tac (Q.SPECL [`p1`,`p1.members`]
      (MP (Q.SPEC `fe1` (MP (Q.SPECL [`mode`,`fe1`] CL_Cached_checkBlockCtorsC_fresh) ok)) ok))) >>
  PURE_REWRITE_TAC [CL_Cached_Yields_def] >>
  disch_then (qspecl_then [`s2`,`u`,`s3`] mp_tac) >>
  simp [] >> strip_tac >>
  `p1.members = p0.members /\ p1.recs = p0.recs /\ p1.nP = p0.nP` by
    simp [CL_BlockShape_withSort_def] >>
  `!c. MEM c (CL_BlockShape_allCtors p0) ==> CL_FEnv_findQ fe1 (FST c).name = NONE` by
    (simp [CL_BlockShape_allCtors_def, MEM_FLAT, MEM_MAP, PULL_EXISTS] >> metis_tac []) >>
  `!n. CL_FEnv_findQ fe1 n = NONE ==>
       ~MEM n (MAP (\(x:CL_MemberShape). x.cvT.name) p0.members) /\ CL_FEnv_findQ fe n = NONE` by
    (rpt gen_tac >> disch_tac >>
     qspecl_then [`p1`, `isRec`, `n`, `MAP (\(x:CL_MemberShape). x.declared) p0.members`, `0`, `fe`] mp_tac
       CL_Cached_consBlockIndsF_findQ_none >>
     metis_tac [CL_Cached_PushChain_canon]) >>
  rpt (qpat_x_assum `CL_StateT_bind _ _ _ = _` mp_tac >>
       SIMP_TAC (srw_ss()) [Once CL_StateT_bind_ok, pairTheory.EXISTS_PROD, LET_THM, pairTheory.UNCURRY] >> strip_tac) >>
  gvs [CL_StateT_pure_apply]
QED
