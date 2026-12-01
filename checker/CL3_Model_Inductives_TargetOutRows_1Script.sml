Theory CL3_Model_Inductives_TargetOutRows_1
Ancestors
  CLT_Prelude list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_Inductives_RecCheck CLT_Kernel_Env
  CLT3_Kernel_Inductives_BlockShape CLT_Verify_Denote CLT_Verify_Denote_Lemmas CLT3_Kernel_Error
  CLT3_Kernel_Inductives_FieldTele CLT_Kernel_Level CLT3_Kernel_FEnv CLT3_Kernel_CheckerBase
  CL3_Model_Inductives_TargetRuleData_1 CL3_Kernel_Inductives_Positivity_1 CL3_Kernel_Inductives_RecCheck_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.tgtOutDsa  Model_Inductives_TargetOutRows.lean:50 *)
Definition CL_Model_tgtOutDsa_def:
  (CL_Model_tgtOutDsa : (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> CL_Env -> CL_BlockShape -> (CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list -> (CL_Name -> num) -> num -> CL_Term_Term list)
    (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (envC:CL_Env)
    (p:CL_BlockShape)
    (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list)
    (psi:CL_Name -> num)
    (j:num) =
    MAP
      (\(x:CL_Expr).
         CL_Option_getD (CL_Verify_denote acval envC psi (CL_Model_tgtRP p j) x) CL_Term_instInhabitedTerm)
      (CL_Model_tgtMajor out j).ds
End

(* Lean: ConLeche.Model.denoteSpine_eq_map  Model_Inductives_TargetOutRows.lean:58 *)
Theorem CL_Model_denoteSpine_eq_map:
  !(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (env:CL_Env) (phi:CL_Name -> num) (d:num) (ass:CL_Expr list) (vs:CL_Term_Term list).
    CL_Verify_DenoteSpine acval env phi d ass vs ==>
    vs =
      MAP (\(x:CL_Expr). CL_Option_getD (CL_Verify_denote acval env phi d x) CL_Term_instInhabitedTerm) ass
Proof
  ntac 4 gen_tac >> Induct_on ‘ass’ >>
  rw [Once CL_Verify_DenoteSpine_cases, CL_Option_getD_def]
QED

(* Lean: ConLeche.Model.targetOutsideInst_inv  Model_Inductives_TargetOutRows.lean:73 *)
Theorem CL_Model_targetOutsideInst_inv:
  !(ops:CL_CheckerOps_CheckM) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(II:CL_Name) (us:CL_Level list) (ds:CL_Expr list) (r:num # CL_Level).
       CL_targetOutsideInst_CheckM ops fe II us ds = CL_Except_ok r ==>
       (?(cvI:CL_ConstantVal) (caps:CL_IndCaps) (tyI:CL_Expr) (ty:CL_Expr) (s:CL_Level).
          CL_FEnv_findQ fe II = SOME (CL_ConstantInfo_indInfo cvI caps) /\
          CL_familyTelescope_CheckM ops fe.env cvI caps = CL_Except_ok tyI /\
          CL_instPisWith ds (CL_Expr_instantiateLevelParams cvI.levelParams us tyI) = SOME ty /\
          SND (CL_Expr_piBinders ty) = CL_Expr_sort s /\
          r = (LENGTH (FST (CL_Expr_piBinders ty)), s)))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >>
  Cases_on ‘CL_FEnv_findQ fe II’ >> simp [CL_targetOutsideInst_CheckM_def] >>
  Cases_on ‘x’ >> simp [CL_Except_bind_ok] >> strip_tac >>
  rename1 ‘CL_FEnv_findQ fe II = SOME (CL_ConstantInfo_indInfo cvI caps)’ >>
  rename1 ‘CL_familyTelescope_CheckM ops fe.env cvI caps = CL_Except_ok tyI’ >>
  Cases_on ‘CL_instPisWith ds (CL_Expr_instantiateLevelParams cvI.levelParams us tyI)’ >>
  fs [] >>
  rename1 ‘CL_instPisWith ds (CL_Expr_instantiateLevelParams cvI.levelParams us tyI) = SOME ty’ >>
  Cases_on ‘CL_Expr_piBinders ty’ >>
  rename1 ‘CL_Expr_piBinders ty = (ibs, tail)’ >>
  Cases_on ‘tail’ >> gvs []
QED
