Theory CL3_Model_Inductives_ContLeaf_5
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Expr CLT_Kernel_ExprOps CLT3_Kernel_Env CLT_Rules_Rel CLT_Kernel_Env
  CLT3_Kernel_CheckerBase CLT_Term_Syntax CLT_Kernel_Name CLT_SetTheory_Core CLT_Model_Env_EnvModel
  CLT_Verify_Shift CLT_Verify_Denote_Lemmas CLT_Verify_Denote CLT_Verify_InferLeaves CLT_Kernel_Level
  CL3_Kernel_Inductives_Positivity_1 CL3_Verify_ExceptBind_1 CL3_Kernel_CheckerBase_1 CL3_Verify_Rules_Bridge_1
  CL3_Model_Tiers_1 CL3_Model_Tiers_2 CL3_Model_Tiers_3 CL3_Model_Inductives_ContLeaf_1
  CL3_Model_Inductives_ContLeaf_2 CL3_Model_Inductives_ContLeaf_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem checkSpineAt_cons_ok:
  CL_checkSpineAt_CheckM (CL_fueledOps CL_CheckMode_verified FF) env d TT (a::rest) = CL_Except_ok () ==>
  ?ty body ta.
    TT = CL_Expr_forallE ty body /\
    CL_inferTypeCore CL_CheckMode_verified F env FF d a = CL_Except_ok ta /\
    CL_isDefEqCore CL_CheckMode_verified F env FF d ta ty = CL_Except_ok T /\
    CL_checkSpineAt_CheckM (CL_fueledOps CL_CheckMode_verified FF) env d
      (CL_Expr_instantiate1 body a 0) rest = CL_Except_ok ()
Proof
  Cases_on `TT` >>
  simp [CL_checkSpineAt_CheckM_def, CL_Except_bind_ok, CL_fueledOps_def] >>
  rpt strip_tac >> gvs [AllCaseEqs(), CL_Except_bind_ok]
QED

(* Lean: ConLeche.Model.checkSpineAt_certs  Model_Inductives_ContLeaf.lean:240 *)
Theorem CL_Model_checkSpineAt_certs:
  !(env:CL_Env) (FF:num) (d:num) (ds:CL_Expr list) (TT:CL_Expr).
    CL_checkSpineAt_CheckM (CL_fueledOps CL_CheckMode_verified FF) env d TT ds = CL_Except_ok () ==>
    CL_Rules_CertsF env d TT ds
Proof
  Induct_on `ds` >> simp [CL_Rules_CertsF_nil] >> rpt strip_tac >>
  drule checkSpineAt_cons_ok >> rpt strip_tac >> gvs [] >>
  irule CL_Rules_CertsF_cert >>
  metis_tac [CL_Rules_inferTypeCore_bridge, CL_Rules_isDefEqCore_bridge]
QED

(* Lean: ConLeche.Model.checkSpineAt_reads  Model_Inductives_ContLeaf.lean:259 *)
Theorem CL_Model_checkSpineAt_reads:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(phi:CL_Name -> num) (FF:num) (d:num) (ds:CL_Expr list) (TT:CL_Expr).
          CL_checkSpineAt_CheckM (CL_fueledOps CL_CheckMode_verified FF) env d TT ds = CL_Except_ok () ==>
          (!(x:CL_Expr). MEM x ds ==> CL_Expr_WScoped d x) ==>
          (!(x:CL_Expr). MEM x ds ==> CL_Expr_looseBVarsBounded 0 x) ==>
          (!(x:CL_Expr). MEM x ds ==> CL_Expr_LeavesBounded x) ==>
          (?(dsa:CL_Term_Term list). CL_Verify_DenoteSpine m env phi d ds dsa)))
Proof
  gen_tac >> disch_tac >> rpt gen_tac >> disch_tac >>
  Induct_on `ds`
  >- (rpt strip_tac >> qexists_tac `[]` >> simp [CL_Verify_DenoteSpine_nil]) >>
  simp [] >> rpt strip_tac >> drule checkSpineAt_cons_ok >> rpt strip_tac >>
  `?ea. CL_Verify_denote m env phi d h = SOME ea` by
    metis_tac [CL_Model_acceptedReads_of] >>
  `?vs. CL_Verify_DenoteSpine m env phi d ds vs` by metis_tac [] >>
  qexists_tac `ea::vs` >> irule CL_Verify_DenoteSpine_cons >> simp []
QED

(* Lean: ConLeche.Model.familyKeyCheck_inv  Model_Inductives_ContLeaf.lean:285 *)
Theorem CL_Model_familyKeyCheck_inv:
  !(env:CL_Env) (findQ:CL_Name -> CL_ConstantInfo option) (FF:num) (d:num) (c:CL_Name) (cv:CL_ConstantVal) (caps:CL_IndCaps).
    findQ c = SOME (CL_ConstantInfo_indInfo cv caps) ==>
    (!(us:CL_Level list) (ds:CL_Expr list).
       CL_familyKeyCheck_CheckM (CL_fueledOps CL_CheckMode_verified FF) env findQ d c us ds =
         CL_Except_ok () ==>
       (?(tyC:CL_Expr).
          LENGTH us = LENGTH cv.levelParams /\
          CL_familyTelescope_CheckM (CL_fueledOps CL_CheckMode_verified FF) env cv caps = CL_Except_ok tyC /\
          CL_checkSpineAt_CheckM (CL_fueledOps CL_CheckMode_verified FF) env d
            (CL_Expr_instantiateLevelParams cv.levelParams us tyC)
            ds =
            CL_Except_ok ()))
Proof
  rpt strip_tac >>
  gvs [CL_familyKeyCheck_CheckM_def, AllCaseEqs(), CL_Except_bind_ok] >>
  metis_tac []
QED

(* Lean: ConLeche.Model.familyKey_reads  Model_Inductives_ContLeaf.lean:305 *)
Theorem CL_Model_familyKey_reads:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(phi:CL_Name -> num) (findQ:CL_Name -> CL_ConstantInfo option) (FF:num) (d:num) (c:CL_Name) (us:CL_Level list) (ds:CL_Expr list).
          CL_familyKeyCheck_CheckM (CL_fueledOps CL_CheckMode_verified FF) env findQ d c us ds =
            CL_Except_ok () ==>
          (!(x:CL_Expr). MEM x ds ==> CL_Expr_WScoped d x) ==>
          (!(x:CL_Expr). MEM x ds ==> CL_Expr_looseBVarsBounded 0 x) ==>
          (!(x:CL_Expr). MEM x ds ==> CL_Expr_LeavesBounded x) ==>
          (?(dsa:CL_Term_Term list). CL_Verify_DenoteSpine m env phi d ds dsa)))
Proof
  rpt strip_tac >> Cases_on `findQ c` >>
  TRY (fs [CL_familyKeyCheck_CheckM_def] >> NO_TAC) >> Cases_on `x` >>
  TRY (fs [CL_familyKeyCheck_CheckM_def] >> NO_TAC) >>
  metis_tac [CL_Model_familyKeyCheck_inv, CL_Model_checkSpineAt_reads]
QED
