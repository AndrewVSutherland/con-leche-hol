Theory CL3_Model_Inductives_BlockRuleFit_6
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr
  CLT_Kernel_Name CLT_Semantics_Interp CLT_Semantics_Sat CLT_Semantics_Tower_TowerKit CLT_SetTheory_Core
  CLT_Term_Syntax CLT_Verify_Denote_VClosed CLT_Verify_Level CLT_Model_Env_EnvModel CLT_Model_Env_Laws
  CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_Pt CLT_Verify_Denote CL_T3FEnvOk CL_T3InstancesPairM
  CL_T3PairM CL_T3TeleS CL_T3Triple CL3_Model_Inductives_BlockRep_1 CL3_Model_Inductives_BlockRep_2
  CL3_Model_Inductives_BlockRep_3 CL3_Model_Inductives_BlockRep_4 CL3_Model_Inductives_BlockRep_5
  CL3_Semantics_Tower_SumTower_1 CL3_Semantics_Tower_SumTower_2 CL3_Semantics_Tower_SumTower_3
  CL3_Semantics_Tower_SumTower_4 CL3_Semantics_Tower_SumTower_5 CL3_Semantics_Tower_SumTower_6
  CL3_Semantics_Tower_SumTower_7 CL3_Semantics_Tower_SumTower_8 CL3_Semantics_Tower_SumTower_9
  CL3_Semantics_Tower_SumTower_10 CL3_Semantics_Tower_SumTower_11 CL3_Semantics_Tower_SumTower_12
  CL3_Semantics_Tower_SumTower_13 CL3_Semantics_Tower_SumTower_14 CL3_Semantics_Tower_SumTower_15
  CL3_Semantics_Tower_SumTower_16 CL3_Semantics_Tower_SumTower_17 CL3_Semantics_Tower_SumTower_18
  CL3_Semantics_Tower_SumTower_19 CL3_Semantics_Tower_SumTower_20 CL3_Semantics_Tower_SumTower_21
  CL3_Semantics_Tower_SumTower_22 CL3_Semantics_Tower_SumTower_23 CL3_Semantics_Tower_SumTower_24
  CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3
  CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6
  CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9
  CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12
  CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14 CL3_Model_Env_BlockLfp_1
  CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5
  CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Semantics_Tower_FixTower_1
  CL3_Semantics_Tower_FixTower_2 CL3_Semantics_Tower_FixTower_3 CL3_Semantics_Tower_FixTower_4
  CL3_Semantics_Tower_FixTower_5 CL3_Semantics_Tower_FixTower_6 CL3_Semantics_Tower_FixTower_7
  CL3_Semantics_Tower_FixTower_8 CL3_Semantics_Tower_FixTower_9 CL3_Semantics_Tower_FixTower_10
  CL3_Model_Inductives_BlockRecLaw_1 CL3_Model_Inductives_BlockRecLaw_2 CL3_Model_Inductives_BlockRecLaw_3
  CL3_Model_Inductives_BlockRecLaw_4 CL3_Model_Inductives_BlockRecLaw_5 CL3_Model_Inductives_BlockRecLaw_6
  CL3_Model_Inductives_BlockRecLaw_7 CL3_Model_Inductives_BlockRecLaw_8 CL3_Model_Inductives_BlockRecLaw_9
  CL3_Model_Inductives_BlockRecLaw_10 CL3_Model_Inductives_SumKit_1 CL3_Model_Inductives_SumKit_2
  CL3_Model_Inductives_SumKit_3 CL3_Model_Inductives_SumKit_4 CL3_Model_Inductives_SumKit_5
  CL3_Model_Inductives_SumKit_6 CL3_Model_Inductives_SumKit_7 CL3_Model_Inductives_SumKit_8
  CL3_Model_Inductives_SumKit_9 CL3_Model_Inductives_BlockData_1 CL3_Model_Inductives_BlockData_2
  CL3_Model_Inductives_BlockRuleFit_1 CL3_Model_Inductives_BlockRuleFit_2 CL3_Model_Inductives_BlockRuleFit_3
  CL3_Model_Inductives_BlockRuleFit_4 CL3_Model_Inductives_BlockRuleFit_5
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.blockRuleCtorFit_run  Model_Inductives_BlockRuleFit.lean:585 *)
Theorem CL_Model_blockRuleCtorFit_run:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envC:CL_Env) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       (!(lps:CL_Name list) (d:'V CL_Model_BlockData) (mm:num) (j:num) (ctor:CL_ConstantVal # num).
          oEL j (d.ctorsM mm) = SOME ctor ==>
          CL_Model_BlockCtorFacts L envC (FST mpC) d lps mm j ctor ==>
          (!(psi:CL_Name -> num) (psij:CL_Name -> num).
             (!(q:CL_Name). MEM q (FST ctor).levelParams ==> psij q = psi q) ==>
             LENGTH (CL_Model_BlockData_params d psi) = d.nP ==>
             (!(sigma:num -> 'V).
                CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_params d psi)) sigma <=>
                  CL_Semantics_Sat L (REVERSE (TAKE d.nP (d.dsF mm j psi))) sigma) ==>
             (!(rho:num -> 'V) (ys:CL_Term_Term list) (ctorTy:CL_Term_Term) (restC:CL_Term_Term).
                LENGTH ys = d.nP + SND ctor ==>
                CL_Verify_denote (FST mpC) envC psij 0 (FST ctor).type = SOME ctorTy ==>
                CL_Model_TeleFitPA L rho ctorTy ys restC ==>
                CL_Semantics_SpineFit L rho (CL_Model_BlockData_params d psi)
                  (MAP (CL_Semantics_interp L rho) (TAKE d.nP ys)) /\
                CL_Semantics_SpineFit L
                  (CL_Semantics_consList (MAP (CL_Semantics_interp L rho) (TAKE d.nP ys)) rho)
                  (CL_List_getD (CL_Model_BlockData_Fss d mm psi) j [])
                  (MAP (CL_Semantics_interp L rho) (DROP d.nP ys))))))
Proof
  rpt strip_tac
  >> qpat_x_assum `CL_Model_BlockCtorFacts _ _ _ _ _ _ _ _`
       (strip_assume_tac o SIMP_RULE std_ss
          [CL_Model_BlockCtorFacts_def, CL_Model_BlockCtorDataI_def,
           CL_Model_CtorDataI_def])
  >> `LENGTH (d.dsF mm j psi) = d.nP + SND ctor` by metis_tac []
  >> `LENGTH ys = LENGTH (d.dsF mm j psij)` by metis_tac []
  >> qpat_x_assum `!p. CL_Verify_denote _ _ p 0 _ = SOME _`
       (qspec_then `psij` assume_tac)
  >> `CL_Semantics_SpineFit L rho (d.dsF mm j psij)
        (MAP (CL_Semantics_interp L rho) ys)` by
       metis_tac [CL_Model_spineFit_of_teleFitPA, optionTheory.SOME_11]
  >> `d.dsF mm j psij = d.dsF mm j psi` by metis_tac []
  >> metis_tac [CL_Model_blockCtorSpine_split]
QED
