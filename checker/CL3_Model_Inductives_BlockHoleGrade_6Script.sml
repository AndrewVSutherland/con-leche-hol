Theory CL3_Model_Inductives_BlockHoleGrade_6
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Prelude CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Inductives_BlockShape CLT_Kernel_Env CLT_Term_Syntax
  CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_Env CLT_Kernel_ExprOps CLT_Semantics_Tower_TowerKit
  CLT3_Kernel_Inductives_BlockInstall CLT_Semantics_Sat CLT_SetTheory_Core CLT_Model_Env_EnvModel
  CLT_Verify_Denote CLT3_Kernel_Error CLT_Kernel_Level CLT_Kernel_CoreDefs CL_Verify_Denote_IndFrame_1
  CLT3_Kernel_CheckerBase CL3_Model_Inductives_FormerInEnv_1 CL3_Model_Inductives_FormerInEnv_2
  CL3_Model_Inductives_BlockRep_1 CL3_Model_Inductives_BlockRep_2 CL3_Model_Inductives_BlockRep_3
  CL3_Model_Inductives_BlockRep_4 CL3_Model_Inductives_BlockRep_5 CL3_Model_Inductives_DeclaredShapes_1
  CL3_Model_Inductives_DeclaredShapes_2 CL3_Model_Inductives_DeclaredShapes_3
  CL3_Model_Inductives_DeclaredShapes_4 CL3_Kernel_Inductives_Positivity_1 CL3_Model_Reading_LpDefF_1
  CL3_Model_Reading_LpDefF_2 CL3_Verify_Denote_ConstsBound_1 CL3_Verify_Denote_ConstsBound_2
  CL3_Model_Inductives_BlockStageCtors_1 CL3_Model_Inductives_BlockStageCtors_2
  CL3_Model_Inductives_BlockStageCtors_3 CL3_Model_Inductives_BlockStageCtors_4
  CL3_Semantics_Inductives_FieldsEqOn_1 CL3_Model_Inductives_BlockAbsRead_1 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Model_Inductives_StructFrameKit_1 CL3_Model_Inductives_StructFrameKit_2
  CL3_Model_Inductives_StructFrameKit_3 CL3_Model_Inductives_StructFrameKit_4
  CL3_Model_Inductives_StructFrameKit_5 CL3_Model_Inductives_StructFrameKit_6
  CL3_Model_Inductives_StructFrameKit_7 CL3_Model_Inductives_StructFrameKit_8
  CL3_Model_Inductives_StructFrameKit_9 CL3_Model_Inductives_StructFrameKit_10 CL3_Kernel_CheckerBase_1
  CL3_Verify_Inductives_PositivityInv_1 CL3_Verify_Inductives_PositivityInv_2
  CL3_Verify_Inductives_PositivityInv_3 CL3_Model_Inductives_BlockPosRun_1 CL3_Model_Inductives_BlockPosRun_2
  CL3_Model_Inductives_BlockPosRun_3 CL3_Model_Inductives_BlockPosRun_4 CL3_Model_Inductives_BlockPosRun_5
  CL3_Model_Inductives_BlockPosRun_6 CL3_Model_Inductives_BlockPosRun_7 CL3_Verify_Inductives_NfMemberFree_1
  CL3_Verify_Inductives_NfMemberFree_2 CL3_Verify_Inductives_NfMemberFree_3
  CL3_Verify_Inductives_NfMemberFree_4 CL3_Verify_Inductives_NfMemberFree_5
  CL3_Verify_Inductives_NfMemberFree_6 CL3_Verify_Inductives_NfMemberFree_7
  CL3_Verify_Inductives_NfMemberFree_8 CL3_Verify_Inductives_NestScope_1 CL3_Verify_Inductives_NestScope_2
  CL3_Verify_Inductives_PosDeriv_1 CL3_Verify_Inductives_PosDeriv_2 CL3_Verify_Inductives_PosDeriv_3
  CL3_Verify_Inductives_PosDerivFun_1 CL3_Verify_Inductives_PosDerivFun_2 CL3_Verify_Inductives_PosDerivFun_3
  CL3_Verify_Inductives_DirectInv_1 CL3_Verify_Inductives_DirectInv_2 CL3_Verify_Inductives_DirectInv_3
  CL3_Verify_Inductives_PosDerivInv_1 CL3_Verify_Inductives_PosDerivInv_2 CL3_Verify_Inductives_PosDerivInv_3
  CL3_Verify_Inductives_PosDerivInv_4 CL3_Verify_Inductives_PosDerivInv_5 CL3_Verify_Inductives_PosDerivInv_6
  CL3_Verify_Inductives_PosDerivInv_7 CL3_Verify_Inductives_PosDerivInv_8 CL3_Model_Inductives_BlockData_1
  CL3_Model_Inductives_BlockData_2 CL3_Model_Inductives_BlockHoleGrade_1 CL3_Model_Inductives_BlockHoleGrade_2
  CL3_Model_Inductives_BlockHoleGrade_3 CL3_Model_Inductives_BlockHoleGrade_4
  CL3_Model_Inductives_BlockHoleGrade_5
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Discharge a prefix of explicitly specialized premises from the context. *)
fun block_link_tac k =
  qspec_then `L` mp_tac CL_Model_blockRunLink >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`env`, `mp`] mp_tac) >>
  impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qspecl_then [`FF`, `d`, `lps`, `p1`, `isRec`, `p`] mp_tac) >>
  ntac 2 (impl_tac >- first_assum ACCEPT_TAC) >>
  disch_then (qspec_then `posKs` mp_tac) >>
  ntac 13 (impl_tac >- first_assum ACCEPT_TAC) >>
  disch_then k;

fun block_link_at psi th =
  qspec_then psi mp_tac th >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`c`, `j`, `ctor`] mp_tac) >>
  ntac 3 (impl_tac >- first_assum ACCEPT_TAC) >>
  strip_tac;

(* Lean: ConLeche.Model.blockAbsRead_of_run  Model_Inductives_BlockHoleGrade.lean:486 *)
Theorem CL_Model_blockAbsRead_of_run:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(FF:num) (d:'V CL_Model_BlockData) (lps:CL_Name list) (p1:CL_BlockShape) (isRec:bool) (p:CL_BlockShape).
          CL_Model_BlockNamesOk d (CL_BlockShape_formers p) ==>
          (!(c:num) (cvTb:CL_ConstantVal).
             oEL c (CL_BlockShape_formers p) = SOME cvTb ==>
             CL_Model_FormerInEnv L env (FST mp) cvTb (CL_blockCapsAt p1 c isRec) /\
             CL_Model_FormerData L env (FST mp) cvTb (d.nP + CL_Model_BlockData_nIdxAt d c) d.resSort
               (d.ppsM c)) ==>
          (!(posKs:CL_NestFieldKind list list list # (CL_Expr list list # CL_NestState)).
             CL_PositivityRun (CL_fueledOps CL_CheckMode_verified FF) env (CL_Env_findQ env) p (FST posKs)
               (FST (SND posKs))
               (SND (SND posKs)) ==>
             CL_BlockShape_memberNames p = d.memberNames ==>
             CL_BlockShape_lps p = lps ==>
             MAP (\(x:CL_MemberShape). x.cvT) p.members = CL_BlockShape_formers p ==>
             p.nP = d.nP ==>
             CL_BlockShape_nIdxs p = d.nIdxs ==>
             d.k = LENGTH d.memberNames ==>
             ALL_DISTINCT d.memberNames ==>
             (!(c:num). c < d.k ==> oEL c (CL_BlockShape_memberCtors p) = SOME (d.ctorsM c)) ==>
             LENGTH (CL_BlockShape_memberCtors p) = d.k ==>
             (!(c:num) (j:num) (ctor:CL_ConstantVal # num).
                oEL j (d.ctorsM c) = SOME ctor ==>
                ~CL_Expr_hasFvar (FST ctor).type /\ CL_Expr_looseBVarsBounded 0 (FST ctor).type) ==>
             (!(c:num) (j:num) (ctor:CL_ConstantVal # num).
                oEL j (d.ctorsM c) = SOME ctor ==> (FST ctor).levelParams = lps) ==>
             (!(t:num).
                t < d.k ==>
                (!(psi:CL_Name -> num) (rho:num -> 'V).
                   CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_params d psi)) rho ==>
                   CL_Semantics_Sat L (REVERSE (TAKE d.nP (d.ppsM t psi))) rho)) ==>
             (!(t:num).
                t < d.k ==>
                (?(cv:CL_ConstantVal) (caps:CL_IndCaps).
                   CL_Env_findQ env (CL_Model_BlockData_memberName d t) =
                     SOME (CL_ConstantInfo_indInfo cv caps) /\
                   cv.levelParams = lps)) ==>
             (!(c:num) (j:num) (ctor:CL_ConstantVal # num).
                c < d.k ==>
                oEL j (d.ctorsM c) = SOME ctor ==>
                CL_Model_StoredCtorFacts L env (FST mp) (CL_Model_BlockData_memberName d c) lps (FST ctor)
                  d.nP
                  (SND ctor)
                  (d.fvsPF c j)
                  (d.xFvsF c j)
                  (d.xrestF c j)
                  (d.idxF c j)
                  (d.dsF c j)
                  (d.esF c j) ==>
                d.nfFF c j = CL_List_getD (CL_List_getD (FST (SND posKs)) c []) j CL_instInhabitedExpr ==>
                (!(psi:CL_Name -> num).
                   CL_Model_BlockData_absF d psi c j =
                     CL_Model_nfFieldsRead (FST mp) env (d.nP + d.k) (SND ctor) (d.nfFF c j) psi) ==>
                CL_Model_BlockAbsRead L env (FST mp) d lps c j ctor))))
Proof
  rpt gen_tac >> rpt (disch_tac >> rpt gen_tac) >>
  qpat_x_assum `CL_Model_EnvModel _ _ _ /\ _` strip_assume_tac >>
  block_link_tac (fn th =>
    block_link_at `\n:CL_Name. 0` th >>
    rewrite_tac [CL_Model_BlockAbsRead_def] >>
    conj_tac >- metis_tac [] >>
    qexists_tac `A` >> conj_tac >- first_assum ACCEPT_TAC >>
    gen_tac >> block_link_at `psi` th) >>
  `A' = A` by metis_tac [optionTheory.SOME_11] >>
  `abN' = CL_Model_BlockData_absF d psi c j` by
    metis_tac [CL_Model_nfFieldsRead_eq] >>
  qexistsl_tac [`abD'`, `abN'`] >> gvs []
QED

(* Lean: ConLeche.Model.blockRunNf_nestOcc  Model_Inductives_BlockHoleGrade.lean:519 *)
Theorem CL_Model_blockRunNf_nestOcc:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(FF:num) (d:'V CL_Model_BlockData) (lps:CL_Name list) (p1:CL_BlockShape) (isRec:bool) (p:CL_BlockShape).
          (!(c:num) (cvTb:CL_ConstantVal).
             oEL c (CL_BlockShape_formers p) = SOME cvTb ==>
             CL_Model_FormerInEnv L env (FST mp) cvTb (CL_blockCapsAt p1 c isRec) /\
             CL_Model_FormerData L env (FST mp) cvTb (d.nP + CL_Model_BlockData_nIdxAt d c) d.resSort
               (d.ppsM c)) ==>
          (!(posKs:CL_NestFieldKind list list list # (CL_Expr list list # CL_NestState)).
             CL_PositivityRun (CL_fueledOps CL_CheckMode_verified FF) env (CL_Env_findQ env) p (FST posKs)
               (FST (SND posKs))
               (SND (SND posKs)) ==>
             CL_BlockShape_memberNames p = d.memberNames ==>
             CL_BlockShape_lps p = lps ==>
             MAP (\(x:CL_MemberShape). x.cvT) p.members = CL_BlockShape_formers p ==>
             (!(c:num). c < d.k ==> oEL c (CL_BlockShape_memberCtors p) = SOME (d.ctorsM c)) ==>
             LENGTH (CL_BlockShape_memberCtors p) = d.k ==>
             (!(c:num) (j:num) (ctor:CL_ConstantVal # num).
                oEL j (d.ctorsM c) = SOME ctor ==>
                ~CL_Expr_hasFvar (FST ctor).type /\ CL_Expr_looseBVarsBounded 0 (FST ctor).type) ==>
             (!(c:num) (j:num) (ctor:CL_ConstantVal # num).
                oEL j (d.ctorsM c) = SOME ctor ==> (FST ctor).levelParams = lps) ==>
             CL_WhnfNamesFree env d.memberNames ==>
             (!(c:num) (cvTb:CL_ConstantVal).
                oEL c (CL_BlockShape_formers p) = SOME cvTb ==> ~CL_Expr_occDeep d.memberNames cvTb.type) ==>
             (!(c:num) (j:num) (ctor:CL_ConstantVal # num).
                c < d.k ==>
                oEL j (d.ctorsM c) = SOME ctor ==>
                ~CL_Expr_nestOcc d.memberNames 0 0
                   (CL_List_getD (CL_List_getD (FST (SND posKs)) c []) j CL_instInhabitedExpr)))))
Proof
  rpt gen_tac >> rpt (disch_tac >> rpt gen_tac) >>
  qpat_x_assum `CL_Model_EnvModel _ _ _ /\ _` strip_assume_tac >>
  `CL_EnvWF env` by fs [CL_Model_EnvModel_def] >>
  `!cv. MEM cv (CL_BlockShape_formers p) ==> ~CL_Expr_hasFvar cv.type` by
    (qspec_then `L` mp_tac CL_Model_formers_closed >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspecl_then [`env`, `FST mp`] mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspecl_then
       [`CL_BlockShape_formers p`, `\i. CL_blockCapsAt p1 i isRec`,
        `\i (cv:CL_ConstantVal). CL_Model_FormerData L env (FST mp) cv
          (d.nP + CL_Model_BlockData_nIdxAt d i) d.resSort (d.ppsM i)`] mp_tac) >>
     BETA_TAC >> impl_tac >- first_assum ACCEPT_TAC >> simp []) >>
  `!i cs. oEL i (CL_BlockShape_memberCtors p) = SOME cs ==>
     !jj co. oEL jj cs = SOME co ==> ~CL_Expr_hasFvar (FST co).type` by
    (rpt strip_tac >>
     `i < d.k` by metis_tac [oEL_EQ_EL] >>
     `cs = d.ctorsM i` by metis_tac [optionTheory.SOME_11] >>
     metis_tac []) >>
  `!i cs. oEL i (CL_BlockShape_memberCtors p) = SOME cs ==>
     !co. MEM co cs ==> (FST co).levelParams = CL_BlockShape_lps p` by
    (qspecl_then [`d`, `lps`] mp_tac CL_Model_ctorLps_of >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspec_then `p` mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspec_then `CL_BlockShape_memberCtors p` mp_tac) >>
     ntac 2 (impl_tac >- first_assum ACCEPT_TAC) >> simp []) >>
  qspec_then `env` mp_tac CL_Model_checkBlockPositivity_derivM >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`FF`, `p`, `FST posKs`, `FST (SND posKs)`, `SND (SND posKs)`] mp_tac) >>
  ntac 5 (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
  qpat_x_assum `!c cs. _ ==> !j ctor. _ ==> ?cr ks ts. _`
    (qspecl_then [`c`, `d.ctorsM c`] mp_tac) >>
  impl_tac >- metis_tac [] >>
  disch_then (qspecl_then [`j`, `ctor`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  qabbrev_tac `ctx = CL_BlockShape_nestCtx p fvsP (CL_Env_findQ env)` >>
  `ctx.names = d.memberNames /\ ctx.params = fvsP /\ ctx.formers = CL_BlockShape_formers p` by
    simp [Abbr `ctx`, CL_BlockShape_nestCtx_def] >>
  `oEL 0 (CL_BlockShape_formers p) = SOME cvTa0` by
    (Cases_on `CL_BlockShape_formers p` >> fs [CL_List_headQ_def, oEL_def]) >>
  `LENGTH fvsP = p.nP` by metis_tac [CL_Verify_openPisAtFvars_length] >>
  `!x. MEM x fvsP ==> ~CL_Expr_occDeep d.memberNames x` by
    (qspecl_then [`d.memberNames`, `p.nP`, `cvTa0.type`, `0`, `fvsP`, `rest`]
        mp_tac CL_Model_occDeep_openPisAtFvars >>
     impl_tac >- metis_tac [] >>
     impl_tac >- first_assum ACCEPT_TAC >> simp []) >>
  `!x. MEM x holes ==> ~CL_Expr_occDeep d.memberNames x` by
    (gen_tac >> disch_tac >>
     `?i. oEL i holes = SOME x` by metis_tac [oEL_EQ_EL, MEM_EL] >>
     `i < LENGTH ctx.names` by metis_tac [CL_nestHoles_length, oEL_EQ_EL] >>
     qspecl_then [`ctx`, `holes`] mp_tac CL_nestHoles_getElemQ >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspec_then `i` mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qx_choose_then `holeCv` (qx_choose_then `holeTy` strip_assume_tac)) >>
     `x = CL_Expr_fvar (ctx.nP + i) holeTy` by metis_tac [optionTheory.SOME_11] >>
     qpat_x_assum `x = CL_Expr_fvar _ _` SUBST1_TAC >>
     simp [CL_Expr_occDeep_def] >>
     qspecl_then [`d.memberNames`, `fvsP`, `holeCv.type`, `holeTy`] mp_tac CL_Model_occDeep_instPisWith >>
     impl_tac >- first_assum ACCEPT_TAC >>
     impl_tac >- metis_tac [] >>
     impl_tac >- metis_tac [] >> simp []) >>
  qspecl_then [`CL_CheckMode_verified`, `env`, `ctx`, `FF`, `SND ctor`, `crest`, `ks`,
    `CL_List_getD (CL_List_getD (FST (SND posKs)) c []) j CL_instInhabitedExpr`, `ts`]
    mp_tac CL_memberCtorD_nestOcc_zero >>
  impl_tac >- metis_tac [] >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac
  >- (qspecl_then [`ctx.names`, `MAP CL_Level_param (CL_BlockShape_lps p)`, `fvsP`, `holes`,
       `(FST ctor).type`, `crest`, `A`] mp_tac CL_nestCrest_occDeep >>
      impl_tac >- first_assum ACCEPT_TAC >>
      impl_tac >- metis_tac [] >>
      impl_tac >- metis_tac [] >>
      impl_tac >- first_assum ACCEPT_TAC >>
      ntac 2 (impl_tac >- metis_tac []) >>
      disch_then ACCEPT_TAC) >>
  asm_simp_tac bool_ss []
QED

(* Lean: ConLeche.Model.blockDeclaredShapes_of_run  Model_Inductives_BlockHoleGrade.lean:567 *)
Theorem CL_Model_blockDeclaredShapes_of_run:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(FF:num) (d:'V CL_Model_BlockData) (lps:CL_Name list) (p1:CL_BlockShape) (isRec:bool) (p:CL_BlockShape).
          CL_Model_BlockNamesOk d (CL_BlockShape_formers p) ==>
          CL_Model_BlockHoleCtxFacts L env (FST mp) d lps (CL_BlockShape_formers p) p1 isRec ==>
          (!(posKs:CL_NestFieldKind list list list # (CL_Expr list list # CL_NestState)).
             CL_PositivityRun (CL_fueledOps CL_CheckMode_verified FF) env (CL_Env_findQ env) p (FST posKs)
               (FST (SND posKs))
               (SND (SND posKs)) ==>
             CL_BlockShape_memberNames p = d.memberNames ==>
             CL_BlockShape_lps p = lps ==>
             MAP (\(x:CL_MemberShape). x.cvT) p.members = CL_BlockShape_formers p ==>
             p.nP = d.nP ==>
             CL_BlockShape_nIdxs p = d.nIdxs ==>
             d.k = LENGTH d.memberNames ==>
             ALL_DISTINCT d.memberNames ==>
             d.nInst = 0 ==>
             (!(c:num). c < d.k ==> oEL c (CL_BlockShape_memberCtors p) = SOME (d.ctorsM c)) ==>
             LENGTH (CL_BlockShape_memberCtors p) = d.k ==>
             (!(c:num) (j:num) (ctor:CL_ConstantVal # num).
                oEL j (d.ctorsM c) = SOME ctor ==>
                ~CL_Expr_hasFvar (FST ctor).type /\ CL_Expr_looseBVarsBounded 0 (FST ctor).type) ==>
             (!(c:num) (j:num) (ctor:CL_ConstantVal # num).
                oEL j (d.ctorsM c) = SOME ctor ==>
                d.nfFF c j = CL_List_getD (CL_List_getD (FST (SND posKs)) c []) j CL_instInhabitedExpr) ==>
             (!(psi:CL_Name -> num).
                (!(t:num).
                   t < d.k ==>
                   (?(cv:CL_ConstantVal) (caps:CL_IndCaps).
                      CL_Env_findQ env (CL_Model_BlockData_memberName d t) =
                        SOME (CL_ConstantInfo_indInfo cv caps) /\
                      cv.levelParams = lps)) ==>
                (!(c:num).
                   c < CL_Model_BlockData_N d ==>
                   (!(j:num).
                      j < LENGTH (d.ctorsM c) ==>
                      CL_Model_DeclaredFieldShapes L d.k d.nP (CL_Model_BlockData_w d psi)
                        (CL_Model_BlockData_nIdxAt d)
                        (\(t:num). FST mp (CL_Model_BlockData_memberName d t) psi)
                        (REVERSE (CL_Model_BlockData_params d psi))
                        (CL_Model_BlockData_absF d psi c j)
                        (CL_List_getD (CL_Model_BlockData_Fss d c psi) j [])))))))
Proof
  rpt gen_tac >> rpt (disch_tac >> rpt gen_tac) >>
  qpat_x_assum `CL_Model_EnvModel _ _ _ /\ _` strip_assume_tac >>
  qpat_x_assum `CL_Model_BlockHoleCtxFacts _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [CL_Model_BlockHoleCtxFacts_def]) >>
  `c < d.k` by fs [CL_Model_BlockData_N_def] >>
  `?ctor. oEL j (d.ctorsM c) = SOME ctor` by simp [oEL_EQ_EL] >>
  qpat_x_assum `!c j ctor. _ ==> CL_Model_BlockCtorRead _ _ _ _ _ _ _ _ /\ _`
    (qspecl_then [`c`, `j`, `ctor`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  `CL_Model_StoredCtorFacts L env (FST mp) (CL_Model_BlockData_memberName d c) lps
    (FST ctor) d.nP (SND ctor) (d.fvsPF c j) (d.xFvsF c j) (d.xrestF c j)
    (d.idxF c j) (d.dsF c j) (d.esF c j)` by
    (qspec_then `L` mp_tac CL_Model_BlockCtorDataI_storedCtorFacts >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspecl_then [`env`, `FST mp`] mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspecl_then [`CL_Model_BlockData_memberName d c`, `lps`, `FST ctor`,
       `d.nP`, `SND ctor`, `CL_Model_BlockData_nIdxAt d c`, `d.resSort`, `d.isProp`,
       `d.large`, `d.idxF c j`, `d.dsF c j`, `d.esF c j`, `d.srcsF c j`,
       `d.fvsPF c j`, `d.xFvsF c j`, `d.xrestF c j`] mp_tac) >>
     impl_tac >- fs [CL_Model_BlockCtorRead_def] >>
     ntac 2 (impl_tac >- metis_tac []) >> simp []) >>
  block_link_tac (block_link_at `psi`) >>
  qpat_x_assum `CL_Model_BlockAbsRead _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [CL_Model_BlockAbsRead_def]) >>
  qpat_x_assum `!psi. ?abD abN. _` (qspec_then `psi` strip_assume_tac) >>
  `d.nfFF c j = CL_List_getD (CL_List_getD (FST (SND posKs)) c []) j CL_instInhabitedExpr` by
    metis_tac [] >>
  `abN = abN'` by metis_tac [CL_Model_mkPisAV_inj, optionTheory.SOME_11] >>
  metis_tac []
QED
