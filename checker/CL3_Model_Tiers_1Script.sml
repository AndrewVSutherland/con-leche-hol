Theory CL3_Model_Tiers_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Term_Syntax CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_Env CLT_Kernel_ExprOps
  CLT_Kernel_Env CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_Model_Currency CLT_Verify_Shift
  CLT_Verify_Denote CLT_Verify_InferLeaves CLT_Model_Rules_Inputs CLT_Semantics_Interp CL_Model_Rules_Sound_1
  CLT_Semantics_WellDenoted CLT_Model_Rules_Motive CL_Model_CtxOkKit_1 CLT_Semantics_Sat CLT_Rules_Rel
  CLT_SetTheory_Derive_Univ CLT_Kernel_Level CLT_SetTheory_Derive_Pt CL_Semantics_Interp_1
  CLT3_Prelude CL_SetTheory_Derive_TypeU_1 CL_Verify_Denote_1 CLT_SetTheory_Derive_TypeU CLT3_Kernel_Name CLT3_Kernel_Core
  CLT_Kernel_Basis_Names CLT_Kernel_CoreDefs CL3_Kernel_TypeChecker_1 CL3_Verify_Rules_Bridge_1
  CL3_Model_Claims_1 CL3_Verify_InferLeaves_1 CL3_Verify_InferLeaves_2 CL3_Verify_InferLeaves_3
  CL3_Verify_InferLeaves_4 CL3_Verify_InferLeaves_5 CL3_Verify_InferLeaves_6 CL3_Verify_InferLeaves_7
  CL3_Model_CtxOkKit_1 CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Verify_Knot_1 CL3_Verify_Knot_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.InferReads  Model_Tiers.lean:52 *)
Definition CL_Model_InferReads_def:
  (CL_Model_InferReads : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> (CL_Name -> num) -> num -> bool)
    (L:'V CL_SetTheory_ops)
    (env:CL_Env)
    (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (phi:CL_Name -> num)
    (fuel:num) <=>
    !(d:num) (e:CL_Expr) (t:CL_Expr) (Deltaa:CL_Term_Term list) (ea:CL_Term_Term).
      CL_inferTypeCore CL_CheckMode_verified F env fuel d e = CL_Except_ok t ==>
      CL_Expr_WScoped d e ==>
      CL_Expr_looseBVarsBounded 0 e ==>
      CL_Expr_LeavesBounded e ==>
      CL_Model_CtxOk L env m phi d Deltaa e ==>
      CL_Verify_denote m env phi d e = SOME ea ==>
      (?(ta:CL_Term_Term). CL_Verify_denote m env phi d t = SOME ta)
End

(* Lean: ConLeche.Model.inferReads_of  Model_Tiers.lean:71 *)
Theorem CL_Model_inferReads_of:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (fuel:num) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       CL_Model_Rules_RulesInputs L env m phi ==>
       CL_Model_InferReads L env m phi fuel)
Proof
  rw [CL_Model_InferReads_def] >>
  imp_res_tac CL_Rules_inferTypeCore_bridge >>
  `CL_Model_CtxOkS L env m phi d Deltaa e` by metis_tac [CL_Model_CtxOk_toS] >>
  `CL_Model_Rules_InferSem L env m phi CL_Rules_Grade_full d e t` by
    metis_tac [CL_Model_Rules_infer_sound] >>
  fs [CL_Model_Rules_InferSem_def, CL_Model_Rules_InferSemFull_def,
      CL_Model_Rules_Frame_def] >> metis_tac []
QED

(* Lean: ConLeche.Model.SortSemAt  Model_Tiers.lean:86 *)
Definition CL_Model_SortSemAt_def:
  (CL_Model_SortSemAt : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> (CL_Name -> num) -> num -> bool)
    (L:'V CL_SetTheory_ops)
    (env:CL_Env)
    (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (phi:CL_Name -> num)
    (fuel:num) <=>
    !(d:num) (e:CL_Expr) (t:CL_Expr) (u:CL_Level) (Deltaa:CL_Term_Term list) (ea:CL_Term_Term).
      CL_Model_CtxOk L env m phi d Deltaa e ==>
      CL_Expr_WScoped d e ==>
      CL_Expr_looseBVarsBounded 0 e ==>
      CL_Expr_LeavesBounded e ==>
      CL_inferTypeCore CL_CheckMode_verified F env fuel d e = CL_Except_ok t ==>
      CL_whnf CL_CheckMode_verified F env fuel d t = CL_Except_ok (CL_Expr_sort u) ==>
      CL_Verify_denote m env phi d e = SOME ea ==>
      (!(rho:num -> 'V).
         CL_Semantics_Sat L Deltaa rho ==>
         CL_Semantics_WellDenoted L rho ea /\
         L.Mem (CL_Semantics_interp L rho ea) (CL_SetTheory_univ L (CL_Level_eval phi u)))
End

(* Lean: ConLeche.Model.sortSemAt_of_claims  Model_Tiers.lean:103 *)
Theorem CL_Model_sortSemAt_of_claims:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(phi:CL_Name -> num) (env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(fuel:num).
          CL_Model_WhnfClaim L env m phi fuel ==>
          CL_Model_InferClaim L env m phi fuel ==>
          CL_Model_InferReads L env m phi fuel ==>
          CL_Model_SortSemAt L env m phi fuel))
Proof
  rw [CL_Model_SortSemAt_def] >>
  `CL_EnvWF env` by fs [CL_Model_EnvModel_def] >>
  `?ta. CL_Verify_denote m env phi d t = SOME ta` by
    (qpat_x_assum `CL_Model_InferReads _ _ _ _ _` mp_tac >>
     REWRITE_TAC [CL_Model_InferReads_def] >>
     disch_then (qspecl_then [`d`, `e`, `t`, `Deltaa`, `ea`] mp_tac) >>
     asm_rewrite_tac []) >>
  `(!r. CL_Semantics_Sat L Deltaa r ==> CL_Semantics_WellDenoted L r ea) /\
   (!r. CL_Semantics_Sat L Deltaa r ==> CL_Model_WellDenotedTy L r ta) /\
   (!r. CL_Semantics_Sat L Deltaa r ==>
        L.Mem (CL_Semantics_interp L r ea) (CL_Semantics_interp L r ta))` by
    (qpat_x_assum `CL_Model_InferClaim _ _ _ _ _` mp_tac >>
     simp [CL_Model_InferClaim_def] >>
     disch_then (qspecl_then [`d`, `e`, `t`, `Deltaa`] mp_tac) >>
     asm_rewrite_tac [] >>
     disch_then (qspecl_then [`ea`, `ta`] mp_tac) >> asm_rewrite_tac []) >>
  `CL_Expr_WScoped d t` by metis_tac [CL_inferTypeCore_WScoped] >>
  `CL_Expr_looseBVarsBounded 0 t` by metis_tac [CL_inferTypeCore_looseBVars] >>
  `!l. MEM l (CL_Expr_fvarLeaves t) ==> MEM l (CL_Expr_fvarLeaves e)` by
    metis_tac [CL_inferTypeCore_fvarLeaves] >>
  `CL_Expr_LeavesBounded t` by metis_tac [CL_Expr_LeavesBounded_def] >>
  `CL_Model_CtxOk L env m phi d Deltaa t` by metis_tac [CL_Model_CtxOk_of_subset] >>
  `!r. CL_Semantics_Sat L Deltaa r ==> CL_Semantics_WellDenoted L r ta` by
    metis_tac [CL_Model_WellDenotedTy_def] >>
  `CL_Semantics_interp L rho ta <> CL_SetTheory_pt L` by
    metis_tac [CL_Model_WellDenotedTy_def, CL_SetTheory_IsTy_ne_pt] >>
  qpat_x_assum `CL_Model_WhnfClaim _ _ _ _ _` mp_tac >>
  simp [CL_Model_WhnfClaim_def] >>
  disch_then (qspecl_then [`d`, `t`, `CL_Expr_sort u`, `Deltaa`] mp_tac) >>
  asm_rewrite_tac [] >>
  disch_then (qspecl_then [`ta`, `CL_Term_Term_sort (CL_Level_eval phi u)`] mp_tac) >>
  simp [CL_Verify_denote_sort] >>
  asm_rewrite_tac [] >>
  metis_tac [CL_Semantics_interp_sort]
QED

(* Lean: ConLeche.Model.inferTypeCore_const_inv_len  Model_Tiers.lean:171 *)
Theorem CL_Model_inferTypeCore_const_inv_len:
  !(env:CL_Env) (fuel:num) (d:num) (n:CL_Name) (us:CL_Level list) (t:CL_Expr).
    CL_inferTypeCore CL_CheckMode_verified F env fuel d (CL_Expr_const n us) = CL_Except_ok t ==>
    (?(ci:CL_ConstantInfo).
       CL_Env_findQ env n = SOME ci /\ LENGTH us = LENGTH (CL_ConstantInfo_toConstantVal ci).levelParams)
Proof
  rpt gen_tac >> Cases_on `fuel` >>
  simp [CL_inferTypeCore_zero, ADD1, CL_inferTypeCore_succ, CL_inferBody_CheckM_def] >>
  Cases_on `CL_Env_findQ env n` >> simp [CL_Except_bind_def] >>
  IF_CASES_TAC >> simp [CL_Except_bind_def]
QED

(* Lean: ConLeche.Model.inferTypeCore_natLit_inv  Model_Tiers.lean:197 *)
Theorem CL_Model_inferTypeCore_natLit_inv:
  !(env:CL_Env) (fuel:num) (d:num) (k:num) (t:CL_Expr).
    CL_inferTypeCore CL_CheckMode_verified F env fuel d (CL_Expr_lit (CL_Literal_natVal k)) = CL_Except_ok t ==>
    CL_natLitStored env
Proof
  rpt gen_tac >> Cases_on `fuel` >>
  simp [CL_inferTypeCore_zero, ADD1, CL_inferTypeCore_succ, CL_inferBody_CheckM_def] >>
  IF_CASES_TAC >> simp []
QED

(* Lean: ConLeche.Model.inferTypeCore_strLit_inv  Model_Tiers.lean:212 *)
Theorem CL_Model_inferTypeCore_strLit_inv:
  !(env:CL_Env) (fuel:num) (d:num) (s:CL_String) (t:CL_Expr).
    CL_inferTypeCore CL_CheckMode_verified F env fuel d (CL_Expr_lit (CL_Literal_strVal s)) = CL_Except_ok t ==>
    CL_strLitStored env
Proof
  rpt gen_tac >> Cases_on `fuel` >>
  simp [CL_inferTypeCore_zero, ADD1, CL_inferTypeCore_succ, CL_inferBody_CheckM_def] >>
  IF_CASES_TAC >> simp []
QED
