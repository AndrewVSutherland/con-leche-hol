Theory CL3_Model_Inductives_BlockAssembly_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Kernel_Name CLT_Kernel_Expr CLT_Kernel_Env CLT_SetTheory_Core CLT3_Kernel_Inductives_BlockShape
  CLT3_Kernel_Error CLT_Verify_Denote_VClosed CLT_Semantics_Interp CLT3_Kernel_Env CLT_Semantics_WellDenoted
  CLT_Kernel_CoreDefs CLT_Semantics_Tower_TowerKit CLT3_Kernel_Inductives_BlockInstall CLT_Kernel_Level
  CLT_Model_Env_EnvModel CLT_Verify_EnvWF CL3_Model_Inductives_FormerInEnv_1 CL3_Model_Inductives_FormerInEnv_2
  CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Verify_Inductives_BlockWF_1 CL3_Verify_Inductives_BlockWF_2 CL3_Verify_Inductives_BlockWF_3
  CL3_Verify_Inductives_BlockWF_4 CL3_Verify_Inductives_BlockInv_1 CL3_Verify_Inductives_BlockInv_2
  CL3_Verify_Inductives_BlockInv_3 CL3_Verify_Inductives_BlockInv_4 CL3_Kernel_Inductives_BlockInstall_1
  CL3_Model_Inductives_BlockStageFormer_1 CL3_Model_Inductives_BlockStageFormer_2
  CL3_Model_Inductives_BlockStageFormer_3 CL3_Model_Inductives_StructFrameKit_1
  CL3_Model_Inductives_StructFrameKit_2 CL3_Model_Inductives_StructFrameKit_3
  CL3_Model_Inductives_StructFrameKit_4 CL3_Model_Inductives_StructFrameKit_5
  CL3_Model_Inductives_StructFrameKit_6 CL3_Model_Inductives_StructFrameKit_7
  CL3_Model_Inductives_StructFrameKit_8 CL3_Model_Inductives_StructFrameKit_9
  CL3_Model_Inductives_StructFrameKit_10 CL3_Kernel_CheckerBase_1 CL3_Model_Inductives_BlockAssembly_1
  CL3_Model_Inductives_BlockAssembly_2 CL3_Model_Inductives_BlockAssembly_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem blockFormerFacts_same_name[local]:
  !L env m q dcl formers ppsOf sOf j cvS cvTa.
  CL_Model_BlockFormerFacts L env m q dcl formers ppsOf sOf ==>
  oEL j dcl = SOME cvS ==> oEL j formers = SOME cvTa ==>
  cvS.name = cvTa.name
Proof
  rpt gen_tac >> disch_then
    (assume_tac o (fn ths => List.nth (ths, 2)) o CONJUNCTS o
      REWRITE_RULE [CL_Model_BlockFormerFacts_def]) >>
  rpt strip_tac >>
  first_x_assum (qspecl_then [`j`, `cvS`, `cvTa`] mp_tac) >>
  simp [CL_Model_FormerDeclared_def]
QED

(* Lean: ConLeche.Model.BlockFormerFacts.dclAt  Model_Inductives_BlockAssembly.lean:376 *)
Theorem CL_Model_BlockFormerFacts_dclAt:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(q:CL_BlockShape) (dcl:CL_ConstantVal list) (formers:CL_ConstantVal list) (ppsOf:num -> (CL_Name -> num) -> CL_Term_Term list) (sOf:num -> CL_Level).
          CL_Model_BlockFormerFacts L env (FST mp) q dcl formers ppsOf sOf ==>
          (!(j:num) (cvTb:CL_ConstantVal).
             oEL j formers = SOME cvTb ==>
             (?(cvS:CL_ConstantVal). oEL j dcl = SOME cvS /\ cvS.name = cvTb.name))))
Proof
  rpt strip_tac >>
  `LENGTH dcl = LENGTH formers` by fs [CL_Model_BlockFormerFacts_def] >>
  `j < LENGTH dcl` by fs [oEL_EQ_EL] >>
  `oEL j dcl = SOME (EL j dcl)` by simp [oEL_EQ_EL] >>
  qexists_tac `EL j dcl` >> simp [] >>
  qspecl_then [`L`, `env`, `FST mp`, `q`, `dcl`, `formers`,
    `ppsOf`, `sOf`, `j`, `EL j dcl`, `cvTb`] mp_tac blockFormerFacts_same_name >> simp []
QED

(* Lean: ConLeche.Model.BlockFormerFacts.ofDcl  Model_Inductives_BlockAssembly.lean:385 *)
Theorem CL_Model_BlockFormerFacts_ofDcl:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(q:CL_BlockShape) (dcl:CL_ConstantVal list) (formers:CL_ConstantVal list) (ppsOf:num -> (CL_Name -> num) -> CL_Term_Term list) (sOf:num -> CL_Level).
          CL_Model_BlockFormerFacts L env (FST mp) q dcl formers ppsOf sOf ==>
          (!(cvS:CL_ConstantVal).
             MEM cvS dcl ==> (?(cvTb:CL_ConstantVal). MEM cvTb formers /\ cvS.name = cvTb.name))))
Proof
  rpt strip_tac >>
  `LENGTH dcl = LENGTH formers` by fs [CL_Model_BlockFormerFacts_def] >>
  qpat_x_assum `MEM cvS dcl` (qx_choose_then `j` strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
  `oEL j dcl = SOME cvS` by simp [oEL_EQ_EL] >>
  `j < LENGTH formers` by fs [] >>
  `oEL j formers = SOME (EL j formers)` by simp [oEL_EQ_EL] >>
  qexists_tac `EL j formers` >> conj_tac >-
    (simp [MEM_EL] >> qexists_tac `j` >> simp []) >>
  qspecl_then [`L`, `env`, `FST mp`, `q`, `dcl`, `formers`,
    `ppsOf`, `sOf`, `j`, `cvS`, `EL j formers`] mp_tac blockFormerFacts_same_name >> simp []
QED

(* Lean: ConLeche.Model.blockFormerPass  Model_Inductives_BlockAssembly.lean:396 *)
Theorem CL_Model_blockFormerPass:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(FF:num) (p0:CL_BlockShape) (isRec:bool) (formers:CL_ConstantVal list) (q:CL_BlockShape) (envI:CL_Env) (ppsOf:num -> (CL_Name -> num) -> CL_Term_Term list) (sOf:num -> CL_Level).
          CL_checkBlockInds_CheckM (CL_fueledOps CL_CheckMode_verified FF) env p0 isRec =
            CL_Except_ok (envI, q) ==>
          (!(ms:CL_MemberShape). MEM ms p0.members ==> CL_MemberDeclaredWF env ms) ==>
          CL_Model_BlockFormerFacts L env (FST mp) q (MAP (\(x:CL_MemberShape). x.declared) p0.members)
            formers
            ppsOf
            sOf ==>
          ALL_DISTINCT (CL_BlockShape_memberNames q) ==>
          (!(A:num -> (CL_Name -> num) -> CL_Term_Term).
             (!(j:num) (cvTa:CL_ConstantVal).
                oEL j formers = SOME cvTa ==> (!(psi:CL_Name -> num). CL_Term_Term_bvarsBelow 0 (A j psi))) ==>
             (!(j:num) (cvTa:CL_ConstantVal).
                oEL j formers = SOME cvTa ==>
                (!(psi1:CL_Name -> num) (psi2:CL_Name -> num).
                   (!(n:CL_Name). MEM n cvTa.levelParams ==> psi1 n = psi2 n) ==> A j psi1 = A j psi2)) ==>
             (!(j:num) (cvTa:CL_ConstantVal).
                oEL j formers = SOME cvTa ==>
                (!(psi:CL_Name -> num) (rho:num -> 'V). CL_Semantics_WellDenoted L rho (A j psi))) ==>
             (!(j:num) (cvTa:CL_ConstantVal).
                oEL j formers = SOME cvTa ==>
                (!(psi:CL_Name -> num) (rho:num -> 'V).
                   L.Mem (CL_Semantics_interp L rho (A j psi))
                     (CL_Semantics_interp L rho
                        (CL_Semantics_mkPisAV (ppsOf j psi) (CL_Term_Term_sort (CL_Level_eval psi q.resSort)))))) ==>
             (?(mp':(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
                (CL_Model_EnvModel L envI (FST mp') /\ CL_Model_EnvModelM L envI (FST mp') (SND mp')) /\
                (!(j:num) (cvTa:CL_ConstantVal).
                   oEL j formers = SOME cvTa ==>
                   CL_Model_FormerData L envI (FST mp') cvTa
                     (q.nP + CL_List_getD (CL_BlockShape_nIdxs q) j 0)
                     q.resSort
                     (ppsOf j)) /\
                (!(j:num) (cvS:CL_ConstantVal) (cvTa:CL_ConstantVal).
                   oEL j (MAP (\(x:CL_MemberShape). x.declared) p0.members) = SOME cvS ==>
                   oEL j formers = SOME cvTa ==>
                   CL_Model_FormerDeclared L envI (FST mp') cvS cvTa) /\
                (!(j:num) (cvS:CL_ConstantVal) (cvTa:CL_ConstantVal).
                   oEL j (MAP (\(x:CL_MemberShape). x.declared) p0.members) = SOME cvS ==>
                   oEL j formers = SOME cvTa ==>
                   CL_Env_findQ envI cvTa.name =
                     SOME (CL_ConstantInfo_indInfo cvS (CL_blockCapsAt q j isRec)) /\
                   (!(psi:CL_Name -> num). FST mp' cvTa.name psi = A j psi)) /\
                (!(n:CL_Name).
                   (!(cvTb:CL_ConstantVal). MEM cvTb formers ==> n <> cvTb.name) ==> FST mp' n = FST mp n)))))
Proof
  rpt strip_tac >>
  `!cvS. MEM cvS (MAP (\(x:CL_MemberShape). x.declared) p0.members) ==>
     ?cvTb. MEM cvTb formers /\ cvS.name = cvTb.name` by
    (qspec_then `L` mp_tac CL_Model_BlockFormerFacts_ofDcl >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspecl_then [`env`, `mp`] mp_tac) >>
     impl_tac >- simp [] >>
     disch_then (qspecl_then
       [`q`, `MAP (\(x:CL_MemberShape). x.declared) p0.members`,
        `formers`, `ppsOf`, `sOf`] mp_tac) >> simp []) >>
  `envI = CL_consBlockInds q isRec (MAP (\(x:CL_MemberShape). x.declared) p0.members) 0 env` by
    (drule CL_checkBlockInds_shape >> strip_tac >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `CL_Model_BlockFormerFacts _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [CL_Model_BlockFormerFacts_def]) >>
  `LENGTH (CL_BlockShape_memberNames q) = LENGTH formers` by
    fs [CL_BlockShape_k_def, CL_BlockShape_memberNames_def] >>
  `!j (c:CL_ConstantVal). oEL j formers = SOME c ==>
     j < LENGTH (CL_BlockShape_memberNames q) /\
     c.name = EL j (CL_BlockShape_memberNames q)` by
    (rpt gen_tac >> disch_tac >>
     `j < LENGTH (CL_BlockShape_memberNames q)` by
       (qpat_assum `LENGTH (CL_BlockShape_memberNames q) = LENGTH formers`
          (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
        qpat_assum `oEL j formers = SOME c`
          (ACCEPT_TAC o CONJUNCT1 o REWRITE_RULE [oEL_EQ_EL])) >>
     conj_tac >- first_assum ACCEPT_TAC >>
     qpat_x_assum `!m (cvTa:CL_ConstantVal). oEL m formers = SOME cvTa ==>
         cvTa.name = CL_List_getD (CL_BlockShape_memberNames q) m CL_Name_anonymous`
       (qspecl_then [`j`, `c`] (fn th =>
         qpat_assum `oEL j formers = SOME c` (assume_tac o MATCH_MP th))) >>
     qpat_x_assum `(c:CL_ConstantVal).name = CL_List_getD _ _ _` SUBST1_TAC >>
     qpat_assum `j < LENGTH (CL_BlockShape_memberNames q)`
       (fn th => simp_tac std_ss [th, CL_List_getD_def, oEL_THM, CL_Option_getD_def])) >>
  `!j j' (c:CL_ConstantVal) (c':CL_ConstantVal). oEL j formers = SOME c ==> oEL j' formers = SOME c' ==>
     j <> j' ==> c.name <> c'.name` by
    (rpt gen_tac >> ntac 3 disch_tac >>
     qpat_x_assum `!j (c:CL_ConstantVal). oEL j formers = SOME c ==> _ /\ c.name = EL _ _`
       (fn th =>
         qpat_assum `oEL j formers = SOME c`
           (strip_assume_tac o MATCH_MP (Q.SPECL [`j`, `c`] th)) >>
         qpat_assum `oEL j' formers = SOME c'`
           (strip_assume_tac o MATCH_MP (Q.SPECL [`j'`, `c'`] th))) >>
     simp [] >> irule CL_Model_nodup_getElem_ne >> simp []) >>
  `!j cvS. oEL j (MAP (\(x:CL_MemberShape). x.declared) p0.members) = SOME cvS ==>
     !env'. CL_EnvWF env' ==> CL_Expr_constsResolve env' cvS.type ==>
       CL_EnvWF <| consts := CL_ConstantInfo_indInfo cvS (CL_blockCapsAt q j isRec) :: env'.consts;
                   tables := env'.tables |>` by
    (mp_tac (Q.SPECL [`CL_CheckMode_verified`, `env`, `envI`, `p0`, `isRec`, `q`, `FF`]
       CL_checkBlockInds_cons_envWF) >> simp []) >>
  qspec_then `L` mp_tac CL_Model_stageBlockFormers >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then
    [`q`, `isRec`, `MAP (\(x:CL_MemberShape). x.declared) p0.members`,
     `formers`, `A`, `\j. q.nP + CL_List_getD (CL_BlockShape_nIdxs q) j 0`,
     `q.resSort`, `ppsOf`] mp_tac) >>
  simp [] >>
  ntac 3 (impl_tac >- first_assum ACCEPT_TAC) >>
  disch_then (qspecl_then
    [`MAP (\(x:CL_MemberShape). x.declared) p0.members`, `0`, `env`, `mp`] mp_tac) >>
  simp [] >>
  ntac 3 (impl_tac >- first_assum ACCEPT_TAC) >>
  disch_then (qx_choose_then `mpNew` strip_assume_tac) >>
  qexists_tac `mpNew` >> asm_rewrite_tac [] >>
  rpt strip_tac >>
  qpat_x_assum `!n. _ ==> FST mpNew n = FST mp n` match_mp_tac >>
  gen_tac >> disch_tac >>
  qpat_x_assum `!cvS. MEM cvS _ ==> ?cvTb. _` (drule_then (qx_choose_then `cvTa` strip_assume_tac)) >>
  qpat_x_assum `!cvTb. MEM cvTb formers ==> n <> cvTb.name`
    (qspecl_then [`cvTa`] mp_tac) >> simp []
QED
