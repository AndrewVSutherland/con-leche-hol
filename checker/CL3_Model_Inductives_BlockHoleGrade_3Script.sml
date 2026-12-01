Theory CL3_Model_Inductives_BlockHoleGrade_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_Kernel_CoreDefs CLT_Kernel_Expr CLT_Kernel_Name
  CLT_Semantics_Interp CLT_Semantics_Sat CLT_Semantics_Tower_TowerKit CLT_Semantics_WellDenoted
  CLT_SetTheory_Core CLT_SetTheory_Derive_TypeU CLT_SetTheory_Derive_Univ CLT_Term_Syntax
  CLT_Verify_Denote_VClosed CLT3_Kernel_Env CLT3_Kernel_Inductives_BlockInstall
  CLT3_Kernel_Inductives_BlockShape CLT3_Kernel_Inductives_Positivity CLT_Kernel_Env CLT_Kernel_ExprOps
  CLT_Kernel_Level CLT_Model_Env_EnvModel CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_Pt CLT_Verify_Denote
  CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT3_Kernel_Error CLT3_Kernel_CheckerBase
  CLT_Term_Subst CL3_Kernel_Inductives_Positivity_1 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2
  CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6
  CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Model_Env_LfpHoleOp_1 CL3_Model_Env_LfpHoleOp_2
  CL3_Model_Env_LfpHoleOp_3 CL3_Model_Env_LfpHoleOp_4 CL3_Model_Inductives_BlockRep_1
  CL3_Model_Inductives_BlockRep_2 CL3_Model_Inductives_BlockRep_3 CL3_Model_Inductives_BlockRep_4
  CL3_Model_Inductives_BlockRep_5 CL3_Semantics_SubstAV_1 CL3_Semantics_SubstAV_2
  CL3_Semantics_Tower_BlockTower_1 CL3_Semantics_Tower_BlockTower_2 CL3_Semantics_Tower_BlockTower_3
  CL3_Semantics_Tower_BlockTower_4 CL3_Semantics_Tower_BlockTower_5 CL3_Semantics_Tower_BlockTower_6
  CL3_Semantics_Tower_BlockTower_7 CL3_Semantics_Tower_BlockTower_8 CL3_Semantics_Tower_BlockTower_9
  CL3_Semantics_Tower_BlockTower_10 CL3_Semantics_Tower_BlockTower_11 CL3_Semantics_Tower_BlockTower_12
  CL3_Semantics_Tower_BlockTower_13 CL3_Semantics_Tower_BlockTower_14 CL3_Semantics_Tower_BlockTower_15
  CL3_Semantics_Tower_BlockTower_16 CL3_Semantics_Tower_BlockTower_17 CL3_Semantics_Tower_SumTower_1
  CL3_Semantics_Tower_SumTower_2 CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4
  CL3_Semantics_Tower_SumTower_5 CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7
  CL3_Semantics_Tower_SumTower_8 CL3_Semantics_Tower_SumTower_9 CL3_Semantics_Tower_SumTower_10
  CL3_Semantics_Tower_SumTower_11 CL3_Semantics_Tower_SumTower_12 CL3_Semantics_Tower_SumTower_13
  CL3_Semantics_Tower_SumTower_14 CL3_Semantics_Tower_SumTower_15 CL3_Semantics_Tower_SumTower_16
  CL3_Semantics_Tower_SumTower_17 CL3_Semantics_Tower_SumTower_18 CL3_Semantics_Tower_SumTower_19
  CL3_Semantics_Tower_SumTower_20 CL3_Semantics_Tower_SumTower_21 CL3_Semantics_Tower_SumTower_22
  CL3_Semantics_Tower_SumTower_23 CL3_Semantics_Tower_SumTower_24 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_Verify_Inductives_NfMemberFree_1 CL3_Verify_Inductives_NfMemberFree_2
  CL3_Verify_Inductives_NfMemberFree_3 CL3_Verify_Inductives_NfMemberFree_4
  CL3_Verify_Inductives_NfMemberFree_5 CL3_Verify_Inductives_NfMemberFree_6
  CL3_Verify_Inductives_NfMemberFree_7 CL3_Verify_Inductives_NfMemberFree_8 CL3_Kernel_CheckerBase_1
  CL3_Kernel_TypeChecker_1 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3
  CL3_Model_Env_EnvModelM_4 CL3_Model_Inductives_BlockAbsRead_1 CL3_Model_Inductives_BlockLfpHoles_1
  CL3_Model_Inductives_BlockLfpHoles_2 CL3_Model_Inductives_BlockPosRun_1 CL3_Model_Inductives_BlockPosRun_2
  CL3_Model_Inductives_BlockPosRun_3 CL3_Model_Inductives_BlockPosRun_4 CL3_Model_Inductives_BlockPosRun_5
  CL3_Model_Inductives_BlockPosRun_6 CL3_Model_Inductives_BlockPosRun_7 CL3_Model_Inductives_BlockStageCtors_1
  CL3_Model_Inductives_BlockStageCtors_2 CL3_Model_Inductives_BlockStageCtors_3
  CL3_Model_Inductives_BlockStageCtors_4 CL3_Model_Inductives_DeclaredShapes_1
  CL3_Model_Inductives_DeclaredShapes_2 CL3_Model_Inductives_DeclaredShapes_3
  CL3_Model_Inductives_DeclaredShapes_4 CL3_Model_Inductives_FormerInEnv_1 CL3_Model_Inductives_FormerInEnv_2
  CL3_Model_Inductives_StructFrameKit_1 CL3_Model_Inductives_StructFrameKit_2
  CL3_Model_Inductives_StructFrameKit_3 CL3_Model_Inductives_StructFrameKit_4
  CL3_Model_Inductives_StructFrameKit_5 CL3_Model_Inductives_StructFrameKit_6
  CL3_Model_Inductives_StructFrameKit_7 CL3_Model_Inductives_StructFrameKit_8
  CL3_Model_Inductives_StructFrameKit_9 CL3_Model_Inductives_StructFrameKit_10 CL3_Model_Reading_LpDefF_1
  CL3_Model_Reading_LpDefF_2 CL3_Semantics_Inductives_FieldsEqOn_1 CL3_Semantics_Tower_FixTower_1
  CL3_Semantics_Tower_FixTower_2 CL3_Semantics_Tower_FixTower_3 CL3_Semantics_Tower_FixTower_4
  CL3_Semantics_Tower_FixTower_5 CL3_Semantics_Tower_FixTower_6 CL3_Semantics_Tower_FixTower_7
  CL3_Semantics_Tower_FixTower_8 CL3_Semantics_Tower_FixTower_9 CL3_Semantics_Tower_FixTower_10
  CL3_SetTheory_Derive_LfpTuple_1 CL3_SetTheory_Derive_LfpTuple_2 CL3_Verify_Denote_ConstsBound_1
  CL3_Verify_Denote_ConstsBound_2 CL3_Verify_Inductives_DirectInv_1 CL3_Verify_Inductives_DirectInv_2
  CL3_Verify_Inductives_DirectInv_3 CL3_Verify_Inductives_PosDeriv_1 CL3_Verify_Inductives_PosDeriv_2
  CL3_Verify_Inductives_PosDeriv_3 CL3_Verify_Inductives_PositivityInv_1 CL3_Verify_Inductives_PositivityInv_2
  CL3_Verify_Inductives_PositivityInv_3 CL3_Verify_Inductives_PosDerivFun_1 CL3_Verify_Inductives_PosDerivFun_2
  CL3_Verify_Inductives_PosDerivFun_3 CL3_Verify_Inductives_PosDerivInv_1 CL3_Verify_Inductives_PosDerivInv_2
  CL3_Verify_Inductives_PosDerivInv_3 CL3_Verify_Inductives_PosDerivInv_4 CL3_Verify_Inductives_PosDerivInv_5
  CL3_Verify_Inductives_PosDerivInv_6 CL3_Verify_Inductives_PosDerivInv_7 CL3_Verify_Inductives_PosDerivInv_8
  CL3_Model_Inductives_BlockHoleGrade_1 CL3_Model_Inductives_BlockHoleGrade_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.blockHoleGrade_of_run  Model_Inductives_BlockHoleGrade.lean:206 *)
Theorem CL_Model_blockHoleGrade_of_run:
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
             p.resSort = d.resSort ==>
             d.k = LENGTH d.memberNames ==>
             d.nInst = 0 ==>
             (!(c:num). c < d.k ==> oEL c (CL_BlockShape_memberCtors p) = SOME (d.ctorsM c)) ==>
             LENGTH (CL_BlockShape_memberCtors p) = d.k ==>
             (!(c:num) (j:num) (ctor:CL_ConstantVal # num).
                oEL j (d.ctorsM c) = SOME ctor ==>
                ~CL_Expr_hasFvar (FST ctor).type /\ CL_Expr_looseBVarsBounded 0 (FST ctor).type) ==>
             (!(c:num) (j:num) (ctor:CL_ConstantVal # num).
                oEL j (d.ctorsM c) = SOME ctor ==>
                d.nfFF c j = CL_List_getD (CL_List_getD (FST (SND posKs)) c []) j CL_instInhabitedExpr) ==>
             (!(psi:CL_Name -> num) (c:num).
                c < CL_Model_BlockData_N d ==>
                (!(j:num).
                   j < LENGTH (d.ctorsM c) ==>
                   (CL_Semantics_DomsBelow (d.nP + d.k) (CL_Model_BlockData_absF d psi c j) /\
                    (!(e:CL_Term_Term).
                       MEM e (CL_Model_BlockData_absE d psi c j) ==>
                       CL_Term_Term_bvarsBelow (d.nP + d.k + LENGTH (CL_Model_BlockData_absF d psi c j)) e)) /\
                   (!(rhop:num -> 'V).
                      CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_params d psi)) rhop ==>
                      (!(X:num -> 'V).
                         CL_SetTheory_InTupleSpaceU L ((CL_Model_BlockData_toLfp d).w psi)
                           (CL_Model_BlockData_toLfp d).N
                           (CL_Model_LfpDatum_idx L (CL_Model_BlockData_toLfp d) psi rhop)
                           X ==>
                         CL_Semantics_FieldsOkB L (CL_Model_BlockData_w d psi)
                           (CL_Model_LfpDatum_frame L (CL_Model_BlockData_toLfp d) psi rhop X)
                           (CL_Model_BlockData_absF d psi c j) /\
                         (!(fs:'V list).
                            CL_Semantics_SpineFit L
                              (CL_Model_LfpDatum_frame L (CL_Model_BlockData_toLfp d) psi rhop X)
                              (CL_Model_BlockData_absF d psi c j)
                              fs ==>
                            (!(e:CL_Term_Term).
                               MEM e (CL_Model_BlockData_absE d psi c j) ==>
                               CL_Semantics_WellDenoted L
                                 (CL_Semantics_consList fs
                                    (CL_Model_LfpDatum_frame L (CL_Model_BlockData_toLfp d) psi rhop X))
                                 e)))))))))
Proof
  rpt (gen_tac ORELSE DISCH_THEN STRIP_ASSUME_TAC) >>
  ‘CL_EnvWF env’ by fs [CL_Model_EnvModel_def] >>
  ‘!c cs. oEL c (CL_BlockShape_memberCtors p) = SOME cs ==> cs = d.ctorsM c’ by
    (rpt strip_tac >>
     fs [oEL_EQ_EL] >> metis_tac []) >>
  ‘!cv. MEM cv (CL_BlockShape_formers p) ==> ~CL_Expr_hasFvar cv.type’ by
    (qspecl_then [‘L’] mp_tac CL_Model_formers_closed >>
     impl_tac >- (first_assum ACCEPT_TAC) >>
     disch_then (qspecl_then [‘env’, ‘FST mp’] mp_tac) >>
     impl_tac >- (first_assum ACCEPT_TAC) >>
     disch_then (qspecl_then [‘CL_BlockShape_formers p’, ‘\c. CL_blockCapsAt p1 c isRec’,
       ‘\c cv. CL_Model_FormerData L env (FST mp) cv (d.nP + CL_Model_BlockData_nIdxAt d c) d.resSort (d.ppsM c)’] mp_tac) >>
     simp [] >> metis_tac [CL_Model_BlockHoleCtxFacts_def]) >>
  ‘!c cs. oEL c (CL_BlockShape_memberCtors p) = SOME cs ==>
     !j ctor. oEL j cs = SOME ctor ==> ~CL_Expr_hasFvar (FST ctor).type’ by metis_tac [] >>
  ‘!c cs. oEL c (CL_BlockShape_memberCtors p) = SOME cs ==>
     !ctor. MEM ctor cs ==> (FST ctor).levelParams = CL_BlockShape_lps p’ by
    metis_tac [CL_Model_BlockHoleCtxFacts_ctorLps] >>
  qspec_then ‘env’ mp_tac CL_Model_checkBlockPositivity_derivM >>
  impl_tac >- (first_assum ACCEPT_TAC) >>
  disch_then (qspecl_then [‘FF’,‘p’,‘FST posKs’,‘FST (SND posKs)’,‘SND (SND posKs)’] mp_tac) >>
  ntac 5 (impl_tac >- (first_assum ACCEPT_TAC)) >>
  strip_tac >>
  ‘c < d.k’ by fs [CL_Model_BlockData_N_def] >>
  ‘oEL c (CL_BlockShape_memberCtors p) = SOME (d.ctorsM c)’ by metis_tac [] >>
  ‘oEL j (d.ctorsM c) = SOME (EL j (d.ctorsM c))’ by simp [oEL_EQ_EL] >>
  qpat_x_assum ‘!c cs. _ ==> !j ctor. _ ==> ?crest ks ts. _’
    (qspecl_then [‘c’,‘d.ctorsM c’] mp_tac) >>
  impl_tac >- (first_assum ACCEPT_TAC) >>
  disch_then (qspecl_then [‘j’,‘EL j (d.ctorsM c)’] mp_tac) >>
  impl_tac >- (first_assum ACCEPT_TAC) >> strip_tac >>
  irule CL_Model_blockCtorHoleGrade_of_walk >>
  rpt (FIRST [first_assum ACCEPT_TAC, conj_tac]) >>
  qexistsl_tac [‘FF’, ‘crest’, ‘EL j (d.ctorsM c)’, ‘cvTa0’, ‘env’, ‘CL_BlockShape_formers p’,
    ‘fvsP’, ‘holes’, ‘isRec’, ‘ks’, ‘lps’, ‘mp’, ‘p’, ‘p1’, ‘rest’, ‘sorts’, ‘ts’, ‘ty’,
    ‘CL_List_getD (CL_List_getD (FST (SND posKs)) c []) j CL_instInhabitedExpr’, ‘u’, ‘xq’] >>
  fs [CL_fueledOps_def] >> metis_tac []
QED

(* Lean: ConLeche.Model.blockHoleCtx_sat  Model_Inductives_BlockHoleGrade.lean:256 *)
Theorem CL_Model_blockHoleCtx_sat:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(d:'V CL_Model_BlockData) (formers:CL_ConstantVal list) (p1:CL_BlockShape) (isRec:bool).
          CL_Model_BlockNamesOk d formers ==>
          (!(c:num) (cvTb:CL_ConstantVal).
             oEL c formers = SOME cvTb ==>
             CL_Model_FormerInEnv L env (FST mp) cvTb (CL_blockCapsAt p1 c isRec) /\
             CL_Model_FormerData L env (FST mp) cvTb (d.nP + CL_Model_BlockData_nIdxAt d c) d.resSort
               (d.ppsM c)) ==>
          (!(t:num).
             t < d.k ==>
             (!(psi:CL_Name -> num) (rho:num -> 'V).
                CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_params d psi)) rho ==>
                CL_Semantics_Sat L (REVERSE (TAKE d.nP (d.ppsM t psi))) rho)) ==>
          (!(psi:CL_Name -> num) (rho:num -> 'V).
             CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_params d psi)) rho ==>
             (!(hs:'V list).
                LENGTH hs = d.k ==>
                (!(t:num).
                   t < d.k ==>
                   CL_List_getD hs t (CL_SetTheory_pt L) =
                     FOLDL (CL_SetTheory_app L)
                       (CL_Semantics_interp L rho (FST mp (CL_Model_BlockData_memberName d t) psi))
                       (CL_Semantics_frameIdx d.nP rho)) ==>
                CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_holeCtx d psi))
                  (CL_Semantics_consList hs rho)))))
Proof
  rpt (gen_tac ORELSE DISCH_THEN STRIP_ASSUME_TAC) >>
  ‘MAP (\t. CL_List_getD hs t (CL_SetTheory_pt L)) (COUNT_LIST d.k) = hs’ by
    (qpat_x_assum ‘!t. _ ==> CL_List_getD _ _ _ = _’ (K ALL_TAC) >>
     simp [LIST_EQ_REWRITE, LENGTH_COUNT_LIST, EL_MAP, EL_COUNT_LIST,
           CL_List_getD_def, CL_Option_getD_def, oEL_THM]) >>
  simp [CL_Model_BlockData_holeCtx_def, REVERSE_APPEND] >>
  irule CL_Model_sat_of_spineFit >>
  asm_rewrite_tac [] >>
  qpat_x_assum ‘MAP _ _ = hs’ (SUBST1_TAC o SYM) >>
  qspec_then ‘L’ mp_tac CL_Model_spineFit_range_lift >>
  impl_tac >- (first_assum ACCEPT_TAC) >>
  disch_then (qspecl_then
    [‘\t. CL_Semantics_mkPisAV (DROP d.nP (d.ppsM t psi)) (CL_Term_Term_sort (CL_Model_BlockData_w d psi))’,
     ‘\t. CL_List_getD hs t (CL_SetTheory_pt L)’, ‘rho’, ‘d.k’]
    (match_mp_tac o BETA_RULE)) >>
  simp [] >> rpt strip_tac >>
  fs [CL_Model_BlockNamesOk_def] >>
  ‘?cv. oEL t formers = SOME cv’ by simp [oEL_THM] >>
  ‘CL_Model_BlockData_memberName d t = cv.name’ by metis_tac [] >>
  ‘CL_Model_FormerInEnv L env (FST mp) cv (CL_blockCapsAt p1 t isRec) /\
   CL_Model_FormerData L env (FST mp) cv (d.nP + CL_Model_BlockData_nIdxAt d t) d.resSort (d.ppsM t)’ by metis_tac [] >>
  ‘CL_Semantics_Sat L (REVERSE (TAKE d.nP (d.ppsM t psi))) rho’ by metis_tac [] >>
  asm_simp_tac std_ss [CL_Model_BlockData_w_def] >>
  irule CL_Model_formerApp_mem >>
  metis_tac []
QED
