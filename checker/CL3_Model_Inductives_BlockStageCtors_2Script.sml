Theory CL3_Model_Inductives_BlockStageCtors_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Kernel_Name CLT3_Kernel_Env CLT_Kernel_Expr CLT_Semantics_Sat CLT_Kernel_Env CLT_SetTheory_Core
  CLT_Kernel_Basis_Names CLT3_Kernel_Inductives_BlockShape CLT_SetTheory_Derive_Tg CLT_Kernel_CoreDefs
  CLT3_Kernel_Inductives_BlockInstall CLT_Model_Env_EnvModel CL3_SetModel_Access_1 CL3_SetModel_Access_3
  CL3_SetModel_Access_5 CL3_SetModel_Access_7 CL3_SetModel_Access_9 CL3_Model_Env_BlockLfp_1
  CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5
  CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Semantics_Tower_SumTower_1
  CL3_Semantics_Tower_SumTower_2 CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4
  CL3_Semantics_Tower_SumTower_5 CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7
  CL3_Semantics_Tower_SumTower_8 CL3_Semantics_Tower_SumTower_9 CL3_Semantics_Tower_SumTower_10
  CL3_Semantics_Tower_SumTower_11 CL3_Semantics_Tower_SumTower_12 CL3_Semantics_Tower_SumTower_13
  CL3_Semantics_Tower_SumTower_14 CL3_Semantics_Tower_SumTower_15 CL3_Semantics_Tower_SumTower_16
  CL3_Semantics_Tower_SumTower_17 CL3_Semantics_Tower_SumTower_18 CL3_Semantics_Tower_SumTower_19
  CL3_Semantics_Tower_SumTower_20 CL3_Semantics_Tower_SumTower_21 CL3_Semantics_Tower_SumTower_22
  CL3_Semantics_Tower_SumTower_23 CL3_Semantics_Tower_SumTower_24 CL3_Semantics_Tower_BlockTower_1
  CL3_Semantics_Tower_BlockTower_2 CL3_Semantics_Tower_BlockTower_3 CL3_Semantics_Tower_BlockTower_4
  CL3_Semantics_Tower_BlockTower_5 CL3_Semantics_Tower_BlockTower_6 CL3_Semantics_Tower_BlockTower_7
  CL3_Semantics_Tower_BlockTower_8 CL3_Semantics_Tower_BlockTower_9 CL3_Semantics_Tower_BlockTower_10
  CL3_Semantics_Tower_BlockTower_11 CL3_Semantics_Tower_BlockTower_12 CL3_Semantics_Tower_BlockTower_13
  CL3_Semantics_Tower_BlockTower_14 CL3_Semantics_Tower_BlockTower_15 CL3_Semantics_Tower_BlockTower_16
  CL3_Semantics_Tower_BlockTower_17 CL3_Model_Inductives_BlockRep_1 CL3_Model_Inductives_BlockRep_2
  CL3_Model_Inductives_BlockRep_3 CL3_Model_Inductives_BlockRep_4 CL3_Model_Inductives_BlockRep_5
  CL3_Verify_Inductives_DirectInv_1 CL3_Verify_Inductives_DirectInv_2 CL3_Verify_Inductives_DirectInv_3
  CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3
  CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6
  CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9
  CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12
  CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14 CL3_Model_Inductives_DeclaredShapes_1
  CL3_Model_Inductives_DeclaredShapes_2 CL3_Model_Inductives_DeclaredShapes_3
  CL3_Model_Inductives_DeclaredShapes_4 CL3_Model_Env_LfpHoleOp_1 CL3_Model_Env_LfpHoleOp_2
  CL3_Model_Env_LfpHoleOp_3 CL3_Model_Env_LfpHoleOp_4 CL3_Model_Inductives_FormerInEnv_1
  CL3_Model_Inductives_FormerInEnv_2 CL3_Model_Inductives_FixKit_1 CL3_Model_Inductives_FixKit_2
  CL3_Model_Inductives_FixKit_3 CL3_Model_Inductives_FixKit_5 CL3_Model_Inductives_FixKit_6
  CL3_Model_Inductives_FixKit_7 CL3_Model_Inductives_FixKit_8 CL3_Model_Inductives_FixKit_9
  CL3_Model_Inductives_FixKit_10 CL3_Model_Inductives_FixKit_11 CL3_Model_Inductives_FixKit_12
  CL3_Model_Inductives_FixKit_13 CL3_Model_Inductives_FixKit_14 CL3_Model_Inductives_FixKit_15
  CL3_Model_Inductives_FixKit_16 CL3_Model_Inductives_FixKit_17 CL3_Model_Inductives_FixKit_18
  CL3_Model_Inductives_BlockLfpHoles_1 CL3_Model_Inductives_BlockLfpHoles_2 CL3_Kernel_Inductives_FieldTele_1
  CL3_Kernel_Inductives_FieldTele_2 CL3_Kernel_Inductives_FieldTele_3 CL3_Model_Inductives_BlockAbsRead_1
  CL3_Model_Inductives_SumKit_1 CL3_Model_Inductives_SumKit_2 CL3_Model_Inductives_SumKit_3
  CL3_Model_Inductives_SumKit_4 CL3_Model_Inductives_SumKit_5 CL3_Model_Inductives_SumKit_6
  CL3_Model_Inductives_SumKit_7 CL3_Model_Inductives_SumKit_8 CL3_Model_Inductives_SumKit_9
  CL3_Model_Inductives_StructFrameKit_1 CL3_Model_Inductives_StructFrameKit_2
  CL3_Model_Inductives_StructFrameKit_3 CL3_Model_Inductives_StructFrameKit_4
  CL3_Model_Inductives_StructFrameKit_5 CL3_Model_Inductives_StructFrameKit_6
  CL3_Model_Inductives_StructFrameKit_7 CL3_Model_Inductives_StructFrameKit_8
  CL3_Model_Inductives_StructFrameKit_9 CL3_Model_Inductives_StructFrameKit_10 CL3_Model_Inductives_BlockData_1
  CL3_Model_Inductives_BlockData_2 CL3_Model_Inductives_BlockStageCtors_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.BlockCtorsStage  Model_Inductives_BlockStageCtors.lean:136 *)
Definition CL_Model_BlockCtorsStage_def:
  CL_Model_BlockCtorsStage (L:'V CL_SetTheory_ops) (FF:num) (d:'V CL_Model_BlockData) (lps:CL_Name list)
    (formersAll:CL_ConstantVal list)
    (p1:CL_BlockShape)
    (isRec:bool)
    (A:num -> (CL_Name -> num) -> CL_Term_Term)
    (envI:CL_Env) <=>
    (!(c:num) (psi:CL_Name -> num).
       A c psi =
         CL_Semantics_blockTyG d.k (CL_Model_BlockData_w d psi) (\(c':num). d.uM c' psi)
           (\(c':num). CL_Model_BlockData_IdsM d c' psi)
           (CL_Model_LfpDatum_holeChains (CL_Model_BlockData_toLfp d) psi)
           (d.ppsM c psi)
           c) /\
    (!(psi:CL_Name -> num) (rhop:num -> 'V).
       CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_params d psi)) rhop ==>
       CL_Semantics_BlockChainsOkG L d.k (CL_Model_BlockData_w d psi) rhop (\(c:num). d.uM c psi)
         (\(c:num). CL_Model_BlockData_IdsM d c psi)
         (CL_Model_LfpDatum_holeChains (CL_Model_BlockData_toLfp d) psi)) /\
    (!(psi:CL_Name -> num) (rhop:num -> 'V).
       CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_params d psi)) rhop ==>
       CL_SetTheory_AccW L (CL_Model_BlockData_w d psi) d.k
         (CL_Semantics_blockIdx L (\(c:num). d.uM c psi) rhop (\(c:num). CL_Model_BlockData_IdsM d c psi))
         (CL_Semantics_blockPhiG L d.k (CL_Model_BlockData_w d psi) rhop (\(c:num). d.uM c psi)
            (\(c:num). CL_Model_BlockData_IdsM d c psi)
            (CL_Model_LfpDatum_holeChains (CL_Model_BlockData_toLfp d) psi)) /\
       (?(A1:'V).
          (CL_Model_BlockData_w d psi <> 0 ==> L.Mem A1 (CL_SetTheory_tg L (CL_Model_BlockData_w d psi))) /\
          CL_Model_LfpDatum_FitAcc L (CL_Model_BlockData_toLfp d) psi rhop A1)) /\
    d.nInst = 0 /\
    (!(psi:CL_Name -> num) (c:num).
       c < d.k ==>
       (!(j:num).
          j < LENGTH (d.ctorsM c) ==>
          CL_Model_DeclaredFieldShapes L d.k d.nP (CL_Model_BlockData_w d psi) (CL_Model_BlockData_nIdxAt d)
            (\(t:num). A t psi)
            (REVERSE (CL_Model_BlockData_params d psi))
            (CL_Model_BlockData_absF d psi c j)
            (CL_List_getD (CL_Model_BlockData_Fss d c psi) j []))) /\
    (!(m:num) (cvTa:CL_ConstantVal).
       m < d.k ==>
       oEL m formersAll = SOME cvTa ==>
       (?(cs:(CL_ConstantVal # num) list) (sortss:CL_Level list list).
          CL_SumCtorsRun CL_CheckMode_verified FF envI envI cvTa.name lps d.nP
            (CL_Model_BlockData_nIdxAt d m)
            d.resSort
            d.isProp
            d.large
            cvTa
            cs
            (d.ctorsM m)
            sortss)) /\
    (!(m:num). m < d.k ==> ALL_DISTINCT (MAP (\(x:CL_ConstantVal # num). (FST x).name) (d.ctorsM m))) /\
    (!(m:num) (cvTa:CL_ConstantVal). m < d.k ==> oEL m formersAll = SOME cvTa ==> cvTa.levelParams = lps) /\
    (!(m:num).
       m < d.k ==> (!(ctor:CL_ConstantVal # num). MEM ctor (d.ctorsM m) ==> (FST ctor).levelParams = lps)) /\
    (!(m:num).
       m < d.k ==>
       (!(ctor:CL_ConstantVal # num). MEM ctor (d.ctorsM m) ==> ~MEM (FST ctor).name CL_reservedBasisNames)) /\
    (!(m:num).
       m < d.k ==>
       (!(c:num).
          c <> m ==>
          (!(j:num) (cB:CL_ConstantVal # num).
             oEL j (d.ctorsM c) = SOME cB ==>
             ~MEM (FST cB).name (MAP (\(x:CL_ConstantVal # num). (FST x).name) (d.ctorsM m))))) /\
    (!(m:num).
       m < d.k ==>
       (!(psi:CL_Name -> num) (rhop:num -> 'V).
          CL_Semantics_Sat L (REVERSE (TAKE d.nP (d.ppsM m psi))) rhop ==>
          (!(c:num). c < d.k ==> CL_Semantics_Sat L (REVERSE (TAKE d.nP (d.ppsM c psi))) rhop))) /\
    (!(c:num) (psi:CL_Name -> num).
       c < d.k ==> LENGTH (d.ppsM c psi) = d.nP + LENGTH (CL_Model_BlockData_IdsM d c psi)) /\
    (!(m:num).
       m < d.k ==>
       (!(psi:CL_Name -> num). LENGTH (CL_Model_BlockData_IdsM d m psi) = CL_Model_BlockData_nIdxAt d m)) /\
    (!(m:num).
       m < d.k ==>
       (!(psi:CL_Name -> num) (rhop:num -> 'V).
          CL_Semantics_Sat L (REVERSE (TAKE d.nP (d.ppsM m psi))) rhop ==>
          CL_Semantics_BlockIdxOk L d.k (\(c:num). d.uM c psi) rhop
            (\(c:num). CL_Model_BlockData_IdsM d c psi))) /\
    (!(m:num).
       m < d.k ==>
       (!(j:num) (ctor:CL_ConstantVal # num).
          oEL j (d.ctorsM m) = SOME ctor ==>
          (!(psi:CL_Name -> num) (rho:num -> 'V).
             CL_Semantics_Sat L (REVERSE (TAKE d.nP (d.ppsM m psi))) rho <=>
               CL_Semantics_Sat L (REVERSE (TAKE d.nP (d.dsF m j psi))) rho) /\
          (!(psi:CL_Name -> num) (rho:num -> 'V).
             CL_Semantics_Sat L (REVERSE (TAKE d.nP (d.dsF m j psi))) rho ==>
             CL_Semantics_FieldsOkB L (CL_Model_BlockData_w d psi) rho (DROP d.nP (d.dsF m j psi)) /\
             (!(bs:'V list).
                CL_Semantics_SpineFit L rho (DROP d.nP (d.dsF m j psi)) bs ==>
                CL_Semantics_SpineFit L rho (CL_Model_BlockData_IdsM d m psi)
                  (CL_Semantics_idxValsAt L rho (d.esF m j psi) bs))))) /\
    (!(m:num) (cvTa:CL_ConstantVal). oEL m formersAll = SOME cvTa ==> d.telescope m = SOME cvTa)
End

(* Lean: ConLeche.Model.blockHoleFacts_of_stage  Model_Inductives_BlockStageCtors.lean:200 *)
Theorem CL_Model_blockHoleFacts_of_stage:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(FF:num) (envC:CL_Env) (envI:CL_Env) (mo:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L envC mo ==>
       (!(d:'V CL_Model_BlockData) (lps:CL_Name list) (formers:CL_ConstantVal list) (p1:CL_BlockShape) (isRec:bool) (A:num -> (CL_Name -> num) -> CL_Term_Term) (nc:num).
          CL_Model_BlockNamesOk d formers ==>
          CL_Model_BlockCtorsStage L FF d lps formers p1 isRec A envI ==>
          CL_Model_BlockCtorsCore L envC mo d lps formers p1 isRec A nc ==>
          0 < d.k ==>
          CL_Model_BlockHoleFacts L envC mo d lps))
Proof
  rpt strip_tac >>
  gvs [CL_Model_BlockNamesOk_def, CL_Model_BlockCtorsStage_def, CL_Model_BlockCtorsCore_def] >>
  simp [CL_Model_BlockHoleFacts_def, CL_Model_BlockData_N_def, CL_Model_BlockData_params_def, CL_Model_BlockData_toLfp_def] >>
  fs [CL_Model_BlockData_params_def] >>
  rpt conj_tac
  >- (rpt strip_tac >> first_x_assum drule >> simp [CL_Model_BlockCtorRead_def])
  >- (rpt strip_tac >> first_x_assum (qspecl_then [`psi`,`c`] mp_tac) >> simp [] >>
      disch_then (qspec_then `j` mp_tac) >> simp [] >> strip_tac >>
      drule_at_then (Pos (el 2)) irule CL_Model_DeclaredFieldShapes_congr_leaf >> simp [] >>
      rpt strip_tac >>
      `oEL t formers = SOME (EL t formers)` by simp [oEL_THM] >>
      res_tac >> simp [])
  >- (rpt strip_tac >> first_x_assum (qspec_then `0` mp_tac) >> simp [] >> metis_tac [])
  >- (rpt strip_tac >>
      qpat_x_assum `!m. m < d.k ==> !psi rhop. CL_Semantics_Sat _ _ rhop ==> !c. _` (qspec_then `m1` mp_tac) >>
      simp [] >> metis_tac [])
  >- (rpt strip_tac >>
      `oEL j (d.ctorsM c) = SOME (EL j (d.ctorsM c))` by simp [oEL_THM] >>
      `CL_List_getD (CL_Model_BlockData_Ess d c psi) j [] = d.esF c j psi` by (
         simp [CL_Model_BlockData_Ess_def, CL_Model_BlockData_cds_def] >>
         irule CL_Model_essOfR_fixCtorDataList_getD >> metis_tac []) >>
      simp [] >>
      qpat_x_assum `!c j ctor. oEL j (d.ctorsM c) = SOME ctor ==> CL_Expr_constsResolve _ _ /\ _` drule >>
      simp [CL_Model_BlockCtorDataI_def, CL_Model_CtorDataI_def] >> rpt strip_tac >> simp [])
QED
