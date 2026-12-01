Theory CL3_Model_Inductives_BlockStageTables_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Inductives_BlockInstall
  CLT3_Kernel_Inductives_BlockShape CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Name CLT_Model_Env_EnvModel
  CLT_Semantics_Tower_TowerKit CLT_SetTheory_Core CLT_Term_Syntax CLT_Verify_Denote CLT_Kernel_Basis_Names
  CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Semantics_Interp CLT_Semantics_Sat
  CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_Univ CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS
  CL_T3Triple CL3_Model_Inductives_BlockRep_1 CL3_Model_Inductives_BlockRep_2 CL3_Model_Inductives_BlockRep_3
  CL3_Model_Inductives_BlockRep_4 CL3_Model_Inductives_BlockRep_5 CL3_Model_Inductives_BlockStageCtors_1
  CL3_Model_Inductives_BlockStageCtors_2 CL3_Model_Inductives_BlockStageCtors_3
  CL3_Model_Inductives_BlockStageCtors_4 CL3_Model_Inductives_FormerInEnv_1 CL3_Model_Inductives_FormerInEnv_2
  CL3_Model_Inductives_StructFrameKit_1 CL3_Model_Inductives_StructFrameKit_2
  CL3_Model_Inductives_StructFrameKit_3 CL3_Model_Inductives_StructFrameKit_4
  CL3_Model_Inductives_StructFrameKit_5 CL3_Model_Inductives_StructFrameKit_6
  CL3_Model_Inductives_StructFrameKit_7 CL3_Model_Inductives_StructFrameKit_8
  CL3_Model_Inductives_StructFrameKit_9 CL3_Model_Inductives_StructFrameKit_10
  CL3_Model_Inductives_StructRecKit_1 CL3_Model_Inductives_StructRecKit_2 CL3_Semantics_Tower_SumTower_1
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
  CL3_Semantics_Tower_TowerKit_14 CL3_SetModel_TaggedSum_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.BlockTablesStage  Model_Inductives_BlockStageTables.lean:42 *)
Definition CL_Model_BlockTablesStage_def:
  CL_Model_BlockTablesStage (L:'V CL_SetTheory_ops) (FF:num) (d:'V CL_Model_BlockData) (lps:CL_Name list)
    (formersAll:CL_ConstantVal list)
    (p1:CL_BlockShape)
    (isRec:bool)
    (A:num -> (CL_Name -> num) -> CL_Term_Term)
    (envI:CL_Env)
    (sortsOf:num -> CL_Level list) <=>
    CL_Model_BlockCtorsStage L FF d lps formersAll p1 isRec A envI /\
    (!(m:num) (ctor:CL_ConstantVal # num).
       m < d.k ==> d.ctorsM m = [ctor] ==> IS_SOME (CL_Expr_stripPis (d.nP + SND ctor) (FST ctor).type)) /\
    (d.isProp <=> CL_Level_isEquiv d.resSort CL_Level_zero = SOME T) /\
    (d.isProp ==>
     (!(m:num) (cvTa:CL_ConstantVal).
        oEL m formersAll = SOME cvTa ==>
        (!(s:CL_Level). CL_formerResSort cvTa.type = SOME s ==> CL_Level_isAlwaysZero s))) /\
    (!(m:num).
       m < d.k ==>
       d.nP + CL_Model_BlockData_nIdxAt d m =
         (CL_blockCapsAt p1 m isRec).nparams + (CL_blockCapsAt p1 m isRec).nIdx) /\
    (!(m:num). m < d.k ==> ~MEM (CL_Model_BlockData_memberName d m) CL_reservedBasisNames) /\
    (!(m:num).
       m < d.k ==>
       ~MEM (CL_Name_str (CL_Model_BlockData_memberName d m) (CL_Str "rec")) CL_reservedBasisNames) /\
    (!(m:num) (ctor:CL_ConstantVal # num).
       m < d.k ==> d.ctorsM m = [ctor] ==> ~MEM (FST ctor).name CL_reservedBasisNames) /\
    (!(m:num) (ctor:CL_ConstantVal # num).
       m < d.k ==>
       d.ctorsM m = [ctor] ==>
       (!(i:num).
          i < SND ctor ==>
          ~d.isProp ==>
          CL_Level_leq (CL_List_getD (sortsOf m) i CL_Level_zero) d.resSort = SOME T)) /\
    (!(m:num) (ctor:CL_ConstantVal # num).
       m < d.k ==>
       d.ctorsM m = [ctor] ==>
       (!(psi:CL_Name -> num) (rho:num -> 'V).
          CL_Semantics_Sat L (REVERSE (TAKE d.nP (d.dsF m 0 psi))) rho ==>
          ~d.isProp ==>
          CL_Semantics_FieldsBound L (CL_Model_BlockData_w d psi) rho (DROP d.nP (d.dsF m 0 psi)))) /\
    (!(m:num) (j:num) (ctor:CL_ConstantVal # num).
       m < d.k ==>
       oEL j (d.ctorsM m) = SOME ctor ==>
       (!(psi:CL_Name -> num). LENGTH (d.dsF m j psi) = d.nP + SND ctor)) /\
    (!(m:num) (j:num) (ctor:CL_ConstantVal # num).
       m < d.k ==>
       oEL j (d.ctorsM m) = SOME ctor ==>
       (!(psi:CL_Name -> num). CL_Semantics_DomsBelow 0 (d.dsF m j psi))) /\
    (!(m:num) (ctor:CL_ConstantVal # num).
       m < d.k ==>
       d.ctorsM m = [ctor] ==>
       CL_Model_BlockData_nIdxAt d m = 0 ==>
       (!(psi:CL_Name -> num) (rho:num -> 'V) (ts:'V list).
          CL_Semantics_SpineFit L rho (d.ppsM m psi) ts ==>
          FOLDL (CL_SetTheory_app L) (CL_Semantics_interp L rho (A m psi)) ts =
            CL_SetTheory_Tower_sumSet L (CL_Model_BlockData_w d psi)
              (CL_Semantics_sumFibre L (CL_Model_BlockData_w d psi) (CL_Semantics_consList ts rho)
                 [DROP d.nP (d.dsF m 0 psi) ++ [CL_Semantics_idxEqAV []]]))) /\
    (!(m:num) (ctor:CL_ConstantVal # num).
       m < d.k ==>
       d.ctorsM m = [ctor] ==>
       (!(psi:CL_Name -> num) (rho:num -> 'V).
          CL_Semantics_Sat L (REVERSE (TAKE d.nP (d.dsF m 0 psi))) rho ==>
          (!(j:num).
             j < SND ctor ==>
             (!(ass:'V list).
                CL_Semantics_SpineFit L rho (TAKE j (DROP d.nP (d.dsF m 0 psi))) ass ==>
                L.Mem
                  (CL_Semantics_interp L (CL_Semantics_consList ass rho)
                     (CL_List_getD (DROP d.nP (d.dsF m 0 psi)) j CL_Term_instInhabitedTerm))
                  (CL_SetTheory_univ L (CL_Level_eval psi (CL_List_getD (sortsOf m) j CL_Level_zero)))))))
End
