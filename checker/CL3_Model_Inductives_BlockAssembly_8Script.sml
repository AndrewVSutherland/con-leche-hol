Theory CL3_Model_Inductives_BlockAssembly_8
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Inductives_BlockShape CLT_Kernel_Env
  CLT_Kernel_Expr CLT_Kernel_Level CLT_Kernel_Name CLT_Model_Env_EnvModel CLT_SetTheory_Core CLT_Term_Syntax
  CLT3_Kernel_CoreDefs CLT3_Kernel_Env CLT3_Kernel_Inductives_BlockInstall CLT_Kernel_Basis_Names
  CLT_Kernel_CoreDefs CLT_Kernel_ExprOps CLT_Semantics_Interp CLT_Semantics_Sat CLT_Semantics_Tower_TowerKit
  CLT_Semantics_WellDenoted CLT_Verify_Denote_VClosed CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS
  CL_T3Triple CL3_Model_Inductives_StructFrameKit_1 CL3_Model_Inductives_StructFrameKit_2
  CL3_Model_Inductives_StructFrameKit_3 CL3_Model_Inductives_StructFrameKit_4
  CL3_Model_Inductives_StructFrameKit_5 CL3_Model_Inductives_StructFrameKit_6
  CL3_Model_Inductives_StructFrameKit_7 CL3_Model_Inductives_StructFrameKit_8
  CL3_Model_Inductives_StructFrameKit_9 CL3_Model_Inductives_StructFrameKit_10 CL3_Kernel_CheckerBase_1
  CL3_Kernel_Inductives_BlockInstall_1 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2
  CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6
  CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_Inductives_BlockData_1
  CL3_Model_Inductives_BlockData_2 CL3_Model_Inductives_FormerInEnv_1 CL3_Model_Inductives_FormerInEnv_2
  CL3_Semantics_Tower_BlockTower_1 CL3_Semantics_Tower_BlockTower_2 CL3_Semantics_Tower_BlockTower_3
  CL3_Semantics_Tower_BlockTower_4 CL3_Semantics_Tower_BlockTower_5 CL3_Semantics_Tower_BlockTower_6
  CL3_Semantics_Tower_BlockTower_7 CL3_Semantics_Tower_BlockTower_8 CL3_Semantics_Tower_BlockTower_9
  CL3_Semantics_Tower_BlockTower_10 CL3_Semantics_Tower_BlockTower_11 CL3_Semantics_Tower_BlockTower_12
  CL3_Semantics_Tower_BlockTower_13 CL3_Semantics_Tower_BlockTower_14 CL3_Semantics_Tower_BlockTower_15
  CL3_Semantics_Tower_BlockTower_16 CL3_Semantics_Tower_BlockTower_17 CL3_Semantics_Tower_FixTower_1
  CL3_Semantics_Tower_FixTower_2 CL3_Semantics_Tower_FixTower_3 CL3_Semantics_Tower_FixTower_4
  CL3_Semantics_Tower_FixTower_5 CL3_Semantics_Tower_FixTower_6 CL3_Semantics_Tower_FixTower_7
  CL3_Semantics_Tower_FixTower_8 CL3_Semantics_Tower_FixTower_9 CL3_Semantics_Tower_FixTower_10
  CL3_Semantics_Tower_SumTower_1 CL3_Semantics_Tower_SumTower_2 CL3_Semantics_Tower_SumTower_3
  CL3_Semantics_Tower_SumTower_4 CL3_Semantics_Tower_SumTower_5 CL3_Semantics_Tower_SumTower_6
  CL3_Semantics_Tower_SumTower_7 CL3_Semantics_Tower_SumTower_8 CL3_Semantics_Tower_SumTower_9
  CL3_Semantics_Tower_SumTower_10 CL3_Semantics_Tower_SumTower_11 CL3_Semantics_Tower_SumTower_12
  CL3_Semantics_Tower_SumTower_13 CL3_Semantics_Tower_SumTower_14 CL3_Semantics_Tower_SumTower_15
  CL3_Semantics_Tower_SumTower_16 CL3_Semantics_Tower_SumTower_17 CL3_Semantics_Tower_SumTower_18
  CL3_Semantics_Tower_SumTower_19 CL3_Semantics_Tower_SumTower_20 CL3_Semantics_Tower_SumTower_21
  CL3_Semantics_Tower_SumTower_22 CL3_Semantics_Tower_SumTower_23 CL3_Semantics_Tower_SumTower_24
  CL3_Verify_Inductives_BlockInv_1 CL3_Verify_Inductives_BlockInv_2 CL3_Verify_Inductives_BlockInv_3
  CL3_Verify_Inductives_BlockInv_4 CL3_Verify_Inductives_BlockWF_1 CL3_Verify_Inductives_BlockWF_2
  CL3_Verify_Inductives_BlockWF_3 CL3_Verify_Inductives_BlockWF_4 CL3_Verify_Inductives_DirectInv_1
  CL3_Verify_Inductives_DirectInv_2 CL3_Verify_Inductives_DirectInv_3 CL3_Model_Inductives_BlockCtorFuns_1
  CL3_Model_Inductives_BlockCtorFuns_2 CL3_Model_Inductives_BlockAssembly_1
  CL3_Model_Inductives_BlockAssembly_2 CL3_Model_Inductives_BlockAssembly_3
  CL3_Model_Inductives_BlockAssembly_4 CL3_Model_Inductives_BlockAssembly_5
  CL3_Model_Inductives_BlockAssembly_6 CL3_Model_Inductives_BlockAssembly_7
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.blockCtorFunsAt  Model_Inductives_BlockAssembly.lean:638 *)
Theorem CL_Model_blockCtorFunsAt:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(FF:num) (envI:CL_Env) (mpI:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envI (FST mpI) /\ CL_Model_EnvModelM L envI (FST mpI) (SND mpI) ==>
       (!(q:CL_BlockShape) (formers:CL_ConstantVal list) (isRec:bool) (m:num) (cvTa:CL_ConstantVal) (ctorList:(CL_ConstantVal # num) list).
          oEL m formers = SOME cvTa ==>
          (!(j:num) (cvTb:CL_ConstantVal).
             oEL j formers = SOME cvTb ==>
             cvTb.name = CL_List_getD (CL_BlockShape_memberNames q) j CL_Name_anonymous) ==>
          (!(j:num) (cvTb:CL_ConstantVal).
             oEL j formers = SOME cvTb ==> cvTb.levelParams = CL_BlockShape_lps q) ==>
          (!(j:num) (cvTb:CL_ConstantVal).
             oEL j formers = SOME cvTb ==>
             CL_Model_FormerInEnv L envI (FST mpI) cvTb (CL_blockCapsAt q j isRec)) ==>
          (!(j:num) (ctor:CL_ConstantVal # num).
             oEL j ctorList = SOME ctor ==>
             (?(c:CL_ConstantVal # num) (sorts:CL_Level list).
                CL_SumCtorRun CL_CheckMode_verified FF envI envI cvTa.name (CL_BlockShape_lps q) q.nP
                  (CL_List_getD (CL_BlockShape_nIdxs q) m 0)
                  q.resSort
                  q.isProp
                  q.large
                  (FST c)
                  (SND ctor)
                  cvTa
                  (FST ctor)
                  sorts)) ==>
          (?(pk:CL_Model_BlockMemberPick).
             !(j:num) (ctor:CL_ConstantVal # num).
               oEL j ctorList = SOME ctor ==>
               CL_Model_BlockCtorDataI L envI (FST mpI)
                 (CL_List_getD (CL_BlockShape_memberNames q) m CL_Name_anonymous)
                 (CL_BlockShape_lps q)
                 (FST ctor)
                 q.nP
                 (SND ctor)
                 (CL_List_getD (CL_BlockShape_nIdxs q) m 0)
                 q.resSort
                 q.isProp
                 q.large
                 (pk.idxF j)
                 (pk.dsF j)
                 (pk.esF j)
                 (pk.srcsF j)
                 (pk.fvsPF j)
                 (pk.xFvsF j)
                 (pk.xrestF j))))
Proof
  rpt strip_tac >>
  ‘CL_Model_FormerInEnv L envI (FST mpI) cvTa (CL_blockCapsAt q m isRec)’
    by metis_tac [] >>
  pop_assum (strip_assume_tac o REWRITE_RULE [CL_Model_FormerInEnv_def]) >>
  ‘cvS.levelParams = CL_BlockShape_lps q’
    by metis_tac [CL_Model_FormerDeclared_def] >>
  ‘cvTa.name = CL_List_getD (CL_BlockShape_memberNames q) m CL_Name_anonymous’
    by metis_tac [] >>
  drule_then (qspecl_then [‘envI’, ‘mpI’] (qspecl_then
    [‘FF’, ‘cvTa.name’, ‘CL_BlockShape_lps q’, ‘q.nP’,
     ‘CL_List_getD (CL_BlockShape_nIdxs q) m 0’, ‘q.resSort’,
     ‘q.isProp’, ‘q.large’, ‘cvS’, ‘cvTa’, ‘envI’, ‘CL_blockCapsAt q m isRec’,
     ‘ctorList’] mp_tac)) CL_Model_blockCtorFuns_of >>
  impl_tac >- metis_tac [] >>
  strip_tac >>
  qexists_tac ‘<| idxF := idxF; dsF := dsF; esF := esF; srcsF := srcsF;
                  fvsPF := fvsPF; xFvsF := xFvsF; xrestF := xrestF;
                  absF := (\j psi. []); nf := (\j. CL_Expr_bvar 0) |>’ >>
  simp [] >> metis_tac []
QED
