Theory CL3_Model_Tiers_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT3_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL_Verify_Denote_1 CLT3_Kernel_Error CL_Verify_Shift_1 CLT_Kernel_Env CLT_Kernel_Basis_Names CLT_Term_Syntax
  CL_Verify_EnvGuards_1 CLT_Verify_Denote CL_Verify_Denote_Lemmas_2 CL_Verify_Subst_2 CL_Verify_Leaves_1
  CL_Verify_Denote_Pinned_1 CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_ExprOps CLT3_Kernel_Env
  CL_Verify_Shift_2 CLT_Kernel_Level CL_Verify_Subst_1 CLT_Term_Subst CLT_SetTheory_Core CLT_Model_Env_EnvModel
  CL_Model_Env_EnvModel_1 CL_Verify_Denote_Inst_2 CL_Model_WellDenotedTransport_1 CL_Semantics_Frame_1
  CLT_Kernel_CoreDefs CLT_Verify_Level CLT_Verify_Shift CLT_Verify_InferLeaves CL3_Kernel_TypeChecker_1
  CL3_Verify_Knot_1 CL3_Verify_Knot_2 CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Verify_InferLemmas_1
  CL3_Verify_InferLemmas_2 CL3_Verify_InferLemmas_3 CL3_Verify_InferLemmas_4 CL3_Verify_InferLemmas_5
  CL3_Verify_InferLemmas_6 CL3_Verify_InferLemmas_7 CL3_Verify_InferLemmas_8 CL3_Verify_InferLemmas_9
  CL3_Verify_InferLemmas_10 CL3_Verify_InferLemmas_11 CL3_Verify_InferLemmas_12 CL3_Verify_InferLemmas_13
  CL3_Verify_InferLemmas_14 CL3_Verify_InferLemmas_15 CL3_Verify_InferLemmas_16 CL3_Verify_InferLemmas_17
  CL3_Verify_InferLemmas_18 CL3_Verify_InferLemmas_19 CL3_Verify_InferLemmas_20 CL3_Model_Tiers_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem accepted_reads_leaves[local]:
  (CL_Expr_LeavesBounded (CL_Expr_app f a) <=>
    CL_Expr_LeavesBounded f /\ CL_Expr_LeavesBounded a) /\
  (CL_Expr_LeavesBounded (CL_Expr_lam ty b) <=>
    CL_Expr_LeavesBounded ty /\ CL_Expr_LeavesBounded b) /\
  (CL_Expr_LeavesBounded (CL_Expr_forallE ty b) <=>
    CL_Expr_LeavesBounded ty /\ CL_Expr_LeavesBounded b) /\
  (CL_Expr_LeavesBounded (CL_Expr_letE ty v b) <=>
    CL_Expr_LeavesBounded ty /\ CL_Expr_LeavesBounded v /\ CL_Expr_LeavesBounded b) /\
  (CL_Expr_LeavesBounded (CL_Expr_proj sn i e) <=> CL_Expr_LeavesBounded e)
Proof
  simp [CL_Expr_LeavesBounded_def, CL_Expr_fvarLeaves_def, MEM_APPEND] >>
  metis_tac []
QED

Theorem accepted_reads_inst_leaves[local]:
  CL_Expr_LeavesBounded b /\ CL_Expr_LeavesBounded v ==>
  CL_Expr_LeavesBounded (CL_Expr_instantiate1 b v 0)
Proof
  metis_tac [CL_Expr_LeavesBounded_def, CL_Expr_fvarLeaves_instantiate1]
QED

(* Lean: ConLeche.Model.acceptedReads_aux  Model_Tiers.lean:228 *)
Theorem CL_Model_acceptedReads_aux:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(phi:CL_Name -> num) (FF:num) (d:num) (e:CL_Expr) (t:CL_Expr).
          CL_inferTypeCore CL_CheckMode_verified F env FF d e = CL_Except_ok t ==>
          CL_Expr_WScoped d e ==>
          CL_Expr_looseBVarsBounded 0 e ==>
          CL_Expr_LeavesBounded e ==>
          (?(ea:CL_Term_Term). CL_Verify_denote m env phi d e = SOME ea)))
Proof
  ntac 5 (gen_tac ORELSE disch_tac) >> gen_tac >>
  `CL_EnvWF env /\ CL_NatKinds env` by
    (fs [CL_Model_EnvModel_def] >> metis_tac [CL_Verify_BasisPinnedTT_natKinds]) >>
  Induct_on `FF`
  >- simp [CL_inferTypeCore_zero] >>
  rpt gen_tac >> Cases_on `e` >>
  simp [CL_Expr_WScoped_def, CL_Expr_looseBVarsBounded_def, accepted_reads_leaves,
        CL_Verify_denote_fvar, CL_Verify_denote_sort, ADD1] >>
  rpt strip_tac
  >~ [‘CL_Verify_denote _ _ _ _ (CL_Expr_const _ _)’] >-
    (drule_then strip_assume_tac CL_Model_inferTypeCore_const_inv_len >>
     metis_tac [CL_Verify_denote_const])
  >~ [‘CL_Verify_denote _ _ _ _ (CL_Expr_app _ _)’] >-
    (rename1 `CL_Verify_denote _ _ _ _ (CL_Expr_app c c0)` >>
     drule_then strip_assume_tac CL_inferTypeCore_app_inv >>
     `?fa. CL_Verify_denote m env phi d c = SOME fa` by metis_tac [] >>
     `?aa. CL_Verify_denote m env phi d c0 = SOME aa` by metis_tac [] >>
     simp [CL_Verify_denote_app])
  >~ [‘CL_Verify_denote _ _ _ _ (CL_Expr_lam _ _)’] >-
    (drule_then strip_assume_tac CL_inferTypeCore_lam_inv >>
     rename1 `CL_Verify_denote _ _ _ _ (CL_Expr_lam ty b)` >>
     mp_tac (Q.SPECL [`d`, `ty`, `b`] CL_Semantics_frame_open2) >> simp [] >> strip_tac >>
     `?ta. CL_Verify_denote m env phi d ty = SOME ta` by metis_tac [] >>
     `?ba. CL_Verify_denote m env phi (d + 1)
             (CL_Expr_instantiate1 b (CL_Expr_fvar d ty) 0) = SOME ba` by metis_tac [] >>
     simp [CL_Verify_denote_lam])
  >~ [‘CL_Verify_denote _ _ _ _ (CL_Expr_forallE _ _)’] >-
    (drule_then strip_assume_tac CL_inferTypeCore_forall_inv >>
     rename1 `CL_Verify_denote _ _ _ _ (CL_Expr_forallE ty b)` >>
     mp_tac (Q.SPECL [`d`, `ty`, `b`] CL_Semantics_frame_open2) >> simp [] >> strip_tac >>
     `?ta. CL_Verify_denote m env phi d ty = SOME ta` by metis_tac [] >>
     `?ba. CL_Verify_denote m env phi (d + 1)
             (CL_Expr_instantiate1 b (CL_Expr_fvar d ty) 0) = SOME ba` by metis_tac [] >>
     simp [CL_Verify_denote_forallE])
  >~ [‘CL_Verify_denote _ _ _ _ (CL_Expr_letE _ _ _)’] >-
    (rename1 `CL_Verify_denote _ _ _ _ (CL_Expr_letE ty v b)` >>
     drule_then strip_assume_tac CL_inferTypeCore_letE_inv >>
     `?ta. CL_Verify_denote m env phi d ty = SOME ta` by metis_tac [] >>
     `?va. CL_Verify_denote m env phi d v = SOME va` by metis_tac [] >>
     `CL_Expr_WScoped d (CL_Expr_instantiate1 b v 0)` by
       metis_tac [CL_Expr_WScoped_instantiate1_gen] >>
     `CL_Expr_looseBVarsBounded 0 (CL_Expr_instantiate1 b v 0)` by
       (irule CL_Expr_looseBVarsBounded_instantiate1_gen >> simp []) >>
     `CL_Expr_LeavesBounded (CL_Expr_instantiate1 b v 0)` by
       metis_tac [accepted_reads_inst_leaves] >>
     `?ia. CL_Verify_denote m env phi d (CL_Expr_instantiate1 b v 0) = SOME ia` by
       metis_tac [] >>
     `CL_Expr_WScoped (d + 1) (CL_Expr_instantiate1 b (CL_Expr_fvar d ty) 0)` by
       metis_tac [CL_Semantics_frame_open2] >>
     `CL_Expr_fvarsBelow d b` by metis_tac [CL_Expr_WScoped_fvarsBelow] >>
     `CL_Expr_fvarsBelow (d + 1) (CL_Expr_instantiate1 b (CL_Expr_fvar d ty) 0)` by
       metis_tac [CL_Expr_WScoped_fvarsBelow] >>
     mp_tac (Q.SPECL [`env`, `phi`, `m`] CL_Verify_denote_substFvarAt) >>
     impl_tac >- metis_tac [CL_Model_EnvModel_acval_closed] >>
     impl_tac >- metis_tac [CL_Model_acval_inst_self] >>
     disch_then (qspecl_then [`d`, `v`, `va`] mp_tac) >>
     simp [] >>
     disch_then (qspecl_then [`CL_Expr_instantiate1 b (CL_Expr_fvar d ty) 0`, `d`] mp_tac) >>
     simp [CL_Expr_substFvarAt_instantiate1_self, CL_Verify_denote_letE] >>
     Cases_on `CL_Verify_denote m env phi (d + 1) (CL_Expr_instantiate1 b (CL_Expr_fvar d ty) 0)` >>
     simp [])
  >~ [‘CL_Verify_denote _ _ _ _ (CL_Expr_lit _)’] >-
    (rename1 `CL_Verify_denote _ _ _ _ (CL_Expr_lit lit)` >>
     Cases_on `lit`
     >- (drule CL_Model_inferTypeCore_natLit_inv >>
         strip_tac >> `CL_natLitSupported env` by metis_tac [CL_natLitSupported_of_stored] >>
         simp [CL_Verify_denote_natLit]) >>
     drule CL_Model_inferTypeCore_strLit_inv >>
     strip_tac >> `CL_strLitSupported env` by metis_tac [CL_strLitSupported_of_stored] >>
     simp [Once CL_Verify_denote_def])
  >~ [‘CL_Verify_denote _ _ _ _ (CL_Expr_proj _ _ _)’] >-
    (drule_then strip_assume_tac CL_inferTypeCore_proj_inv >>
     metis_tac [CL_Verify_denote_proj_tower])
QED
