Theory CL3_Model_Inductives_GenRecPins_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Env CLT_Kernel_Env CLT_Kernel_Expr
  CLT_Kernel_ExprOps CLT_Verify_Shift CLT3_Kernel_ExprOps CLT3_Kernel_Inductives_BlockShape
  CLT3_Kernel_Inductives_RecCheck CLT_Kernel_CoreDefs CLT_Kernel_Name CLT_Model_Currency CLT_Model_Env_EnvModel
  CLT_Model_Rules_Motive CLT_Semantics_Sat CLT_Semantics_WellDenoted CLT_SetTheory_Core CLT_Term_Syntax
  CLT_Verify_Denote CLT_Verify_Inductives_NestedRead CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS
  CL_T3Triple CLT3_Kernel_Error CLT_Semantics_Interp CL_Model_Rules_Sound_1 CL_Kernel_ExprOps_1
  CL_Model_Rules_Sound_2 CLT_Rules_Rel CLT_Verify_InferLeaves CL3_Kernel_ExprOps_1 CL3_Kernel_ExprOps_2
  CL3_Kernel_TypeChecker_1 CL3_Kernel_Inductives_RecCheck_1 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2
  CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6
  CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_Inductives_BlockRecAssembly_1
  CL3_Model_Inductives_BlockRecAssembly_2 CL3_Model_Inductives_BlockRecAssembly_3
  CL3_Model_Inductives_BlockRecAssembly_4 CL3_Model_Inductives_BlockRecAssembly_5
  CL3_Model_Inductives_BlockRecAssembly_6 CL3_Model_Inductives_BlockRecData_1
  CL3_Model_Inductives_BlockRecData_2 CL3_Model_Inductives_BlockRecData_3 CL3_Model_Inductives_BlockRecData_4
  CL3_Model_Inductives_BlockRecData_5 CL3_Model_Inductives_BlockRecData_7 CL3_Model_Inductives_BlockRecData_8
  CL3_Model_Inductives_BlockRecData_9 CL3_Model_Inductives_BlockRecData_10 CL3_Model_Inductives_BlockRecData_11
  CL3_Model_Inductives_BlockRecData_12 CL3_Model_Inductives_BlockRecData_13
  CL3_Model_Inductives_BlockRecData_14 CL3_Model_Inductives_BlockRecData_15
  CL3_Model_Inductives_BlockRecData_16 CL3_Model_Inductives_BlockRecData_17 CL3_Model_Inductives_BlockRecLaw_1
  CL3_Model_Inductives_BlockRecLaw_2 CL3_Model_Inductives_BlockRecLaw_3 CL3_Model_Inductives_BlockRecLaw_4
  CL3_Model_Inductives_BlockRecLaw_5 CL3_Model_Inductives_BlockRecLaw_6 CL3_Model_Inductives_BlockRecLaw_7
  CL3_Model_Inductives_BlockRecLaw_8 CL3_Model_Inductives_BlockRecLaw_9 CL3_Model_Inductives_BlockRecLaw_10
  CL3_Verify_Inductives_BlockWF_1 CL3_Verify_Inductives_BlockWF_2 CL3_Verify_Inductives_BlockWF_3
  CL3_Verify_Inductives_BlockWF_4 CL3_Verify_Inductives_RecStage_1 CL3_Verify_Inductives_RecStage_2
  CL3_Verify_Inductives_RecStage_3 CL3_Model_Capstone_1 CL3_Model_Tiers_1 CL3_Model_Tiers_2 CL3_Model_Tiers_3
  CL3_Verify_Rules_Bridge_1 CL3_Model_Inductives_GenRecPins_1 CL3_Model_Inductives_GenRecPins_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.storedMajorSub_graded  Model_Inductives_GenRecPins.lean:336 *)
Theorem CL_Model_storedMajorSub_graded:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(FF:num) (envC:CL_Env) (pp:CL_BlockShape) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       CL_RecStageG CL_CheckMode_verified FF envC pp rs ==>
       (!(j:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
          oEL j rs = SOME r ==>
          (!(psi:CL_Name -> num) (fvs:CL_Expr list) (concl:CL_Expr) (maj:CL_Expr).
             CL_openPisAtFvars (CL_BlockShape_majorIdxAt pp j + 1) (FST r).type 0 = SOME (fvs, concl) ==>
             oEL (CL_BlockShape_majorIdxAt pp j) fvs = SOME maj ==>
             (!(x:CL_Expr).
                MEM x (CL_Expr_getAppArgs (CL_Expr_fvarTypeD maj)) \/
                (?(args:CL_Expr list). CL_Expr_fvarTypeD maj = CL_Expr_mkAppN x args) ==>
                (!(l:num # CL_Expr).
                   MEM l (CL_Expr_fvarLeaves x) ==> FST l < CL_BlockShape_rulePrefixAt pp j) ==>
                (?(w:CL_Term_Term).
                   CL_Verify_denote (FST mpC) envC psi (CL_BlockShape_rulePrefixAt pp j) x = SOME w /\
                   (!(sigma:num -> 'V).
                      CL_Semantics_Sat L (REVERSE (CL_Model_blockRulePdomsAV (FST mpC) envC pp rs psi j))
                        sigma ==>
                      CL_Semantics_WellDenoted L sigma w))))))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  `(?(tx:CL_Expr).
        CL_inferTypeCore CL_CheckMode_verified F envC FF (CL_BlockShape_rulePrefixAt pp j) x =
        CL_Except_ok tx) /\
   CL_Model_Rules_Frame (CL_BlockShape_rulePrefixAt pp j) x /\
   CL_Model_CtxOk L envC (FST mpC) psi (CL_BlockShape_rulePrefixAt pp j)
     (REVERSE (CL_Model_blockRulePdomsAV (FST mpC) envC pp rs psi j)) x` by
    metis_tac [CL_Model_storedMajorSub_ctx] >>
  `?wa. CL_Verify_denote (FST mpC) envC psi (CL_BlockShape_rulePrefixAt pp j) x = SOME wa` by
    (fs [CL_Model_Rules_Frame_def] >> metis_tac [CL_Model_acceptedReads_of]) >>
  qexists_tac `wa` >> simp [] >>
  `CL_Model_Rules_RulesInputs L envC (FST mpC) psi` by
    metis_tac [CL_Model_Rules_RulesInputs_ofSem] >>
  `CL_Rules_Infer envC CL_Rules_Grade_full (CL_BlockShape_rulePrefixAt pp j) x tx` by
    metis_tac [CL_Rules_inferTypeCore_bridge] >>
  `CL_Model_Rules_InferSemFull L envC (FST mpC) psi (CL_BlockShape_rulePrefixAt pp j) x tx` by
    metis_tac [CL_Model_Rules_infer_sound, CL_Model_Rules_InferSem_def] >>
  `CL_Model_Rules_Graded L (REVERSE (CL_Model_blockRulePdomsAV (FST mpC) envC pp rs psi j)) wa` by
    metis_tac [CL_Model_Rules_InferSemFull_global] >>
  fs [CL_Model_Rules_Graded_def]
QED

(* Lean: ConLeche.Model.storedMajorArg_graded  Model_Inductives_GenRecPins.lean:360 *)
Theorem CL_Model_storedMajorArg_graded:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(FF:num) (envC:CL_Env) (pp:CL_BlockShape) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       CL_RecStageG CL_CheckMode_verified FF envC pp rs ==>
       (!(j:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
          oEL j rs = SOME r ==>
          (!(psi:CL_Name -> num) (fvs:CL_Expr list) (concl:CL_Expr) (maj:CL_Expr).
             CL_openPisAtFvars (CL_BlockShape_majorIdxAt pp j + 1) (FST r).type 0 = SOME (fvs, concl) ==>
             oEL (CL_BlockShape_majorIdxAt pp j) fvs = SOME maj ==>
             (!(x:CL_Expr).
                MEM x (CL_Expr_getAppArgs (CL_Expr_fvarTypeD maj)) ==>
                (!(l:num # CL_Expr).
                   MEM l (CL_Expr_fvarLeaves x) ==> FST l < CL_BlockShape_rulePrefixAt pp j) ==>
                (?(w:CL_Term_Term).
                   CL_Verify_denote (FST mpC) envC psi (CL_BlockShape_rulePrefixAt pp j) x = SOME w /\
                   (!(sigma:num -> 'V).
                      CL_Semantics_Sat L (REVERSE (CL_Model_blockRulePdomsAV (FST mpC) envC pp rs psi j))
                        sigma ==>
                      CL_Semantics_WellDenoted L sigma w))))))
Proof
  metis_tac [CL_Model_storedMajorSub_graded]
QED
