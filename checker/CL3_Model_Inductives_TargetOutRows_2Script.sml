Theory CL3_Model_Inductives_TargetOutRows_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_CheckerBase CLT3_Kernel_FEnv
  CLT3_Kernel_Inductives_BlockShape CLT3_Kernel_Inductives_FieldTele CLT3_Kernel_Inductives_RecCheck
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Level CLT_Kernel_Name CLT_Term_Syntax CLT_Verify_Denote
  CLT_Verify_Denote_Lemmas CLT3_Kernel_Env CLT_Model_Env_EnvModel CLT_SetTheory_Core CL_T3FEnvOk
  CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT3_Kernel_Error CL3_Kernel_Inductives_Positivity_1
  CL3_Kernel_Inductives_RecCheck_1 CL3_Model_Inductives_TargetRuleData_1 CL3_Kernel_CheckerBase_1
  CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4
  CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8
  CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Model_Inductives_FamilyRun_1 CL3_Model_Inductives_FamilyRun_2 CL3_Model_Inductives_TargetClass_1
  CL3_Model_Inductives_TargetClass_2 CL3_Verify_EnvBound_1 CL3_Model_Inductives_TargetOutRows_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.TgtOutCls.outsideInst  Model_Inductives_TargetOutRows.lean:100 *)
Theorem CL_Model_TgtOutCls_outsideInst:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(M:CL_TargetMajor) (D:'V CL_Model_LfpDatum) (mm:num) (cvI:CL_ConstantVal).
          CL_Model_TgtOutCls L env (SND mp) M D mm cvI ==>
          (!(FF:num) (us:CL_Level list) (ds:CL_Expr list) (r:num # CL_Level).
             CL_targetOutsideInst_CheckM (CL_fueledOps CL_CheckMode_verified FF) (CL_mkFEnv env) M.ind us ds =
               CL_Except_ok r ==>
             (?(caps:CL_IndCaps) (tyI:CL_Expr) (ty:CL_Expr) (s:CL_Level).
                CL_Env_findQ env M.ind = SOME (CL_ConstantInfo_indInfo cvI caps) /\
                CL_familyTelescope_CheckM (CL_fueledOps CL_CheckMode_verified FF) env cvI caps =
                  CL_Except_ok tyI /\
                CL_Model_FormerRead L env mp D mm tyI /\
                CL_instPisWith ds (CL_Expr_instantiateLevelParams cvI.levelParams us tyI) = SOME ty /\
                SND (CL_Expr_piBinders ty) = CL_Expr_sort s /\
                r = (LENGTH (FST (CL_Expr_piBinders ty)), s)))))
Proof
  rpt strip_tac >>
  fs [CL_Model_TgtOutCls_def] >>
  `(CL_mkFEnv env).env = env` by simp [CL_mkFEnv_def, CL_FEnv_ofParts_def] >>
  mp_tac (MP (Q.SPECL [`CL_fueledOps CL_CheckMode_verified FF`,
                        `CL_mkFEnv env`] CL_Model_targetOutsideInst_inv)
             (Q.INST [`env` |-> `env`] CL_FEnv_ok_mkFEnv)) >>
  asm_simp_tac bool_ss [CL_mkFEnv_findQ] >>
  disch_then (qspecl_then [`M.ind`, `us`, `ds`, `r`] mp_tac) >>
  fs [] >> strip_tac >> gvs [] >>
  ((irule CL_Model_familyRead >> metis_tac []) ORELSE
   metis_tac [CL_Model_familyRead])
QED
