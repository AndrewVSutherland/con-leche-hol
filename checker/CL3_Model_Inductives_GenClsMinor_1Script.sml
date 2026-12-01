Theory CL3_Model_Inductives_GenClsMinor_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CL_Verify_Denote_Lemmas_1 CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_ExprOps CL_Verify_Denote_ErasedEq_1
  CLT_Semantics_Tower_TowerKit CLT_Kernel_Env CL_Verify_Subst_1 CLT_Verify_Denote CL3_Verify_Subst_1
  CL3_Verify_Subst_2 CL3_Verify_Subst_3 CL3_Verify_Subst_4 CL3_Verify_Subst_5 CL3_Verify_Subst_6
  CL3_Verify_Inductives_NestCallSyn_1 CL3_Verify_Inductives_NestCallSyn_2 CL3_Model_Inductives_NestPosOut_1
  CL3_Kernel_Inductives_Positivity_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.denote_closeTelescope_read  Model_Inductives_GenClsMinor.lean:61 *)
Theorem CL_Model_denote_closeTelescope_read:
  !(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (env:CL_Env) (phi:CL_Name -> num) (nds:CL_Expr list) (d:num) (body:CL_Expr) (Y:CL_Expr) (A:CL_Term_Term).
    (!(p:CL_Expr). MEM p nds ==> CL_Expr_looseBVarsBounded 0 p) ==>
    CL_Expr_looseBVarsBounded 0 body ==>
    CL_Expr_ErasedEq Y (CL_closeTelescope nds d body) ==>
    CL_Verify_denote acval env phi d Y = SOME A ==>
    (?(bs:CL_Term_Term list) (b:CL_Term_Term).
       A = CL_Semantics_mkPisAV bs b /\
       LENGTH bs = LENGTH nds /\
       (!(k:num) (nd:CL_Expr).
          oEL k nds = SOME nd ==>
          (?(a:CL_Term_Term). oEL k bs = SOME a /\ CL_Verify_denote acval env phi (d + k) nd = SOME a)) /\
       CL_Verify_denote acval env phi (d + LENGTH nds) body = SOME b)
Proof
  ntac 3 gen_tac >> Induct_on `nds`
  >- (rpt strip_tac >> qexistsl_tac [`[]`, `A`] >>
      fs [CL_closeTelescope_def, CL_Semantics_mkPisAV_def, oEL_def] >>
      metis_tac [CL_Verify_denote_erasedEq]) >>
  rpt gen_tac >>
  Cases_on `Y` >> simp [CL_closeTelescope_def, CL_Expr_ErasedEq_def] >>
  rename1 `CL_Verify_denote _ _ _ _ (CL_Expr_forallE ty bd)` >>
  rpt strip_tac >>
  `CL_Expr_looseBVarsBounded 0 (CL_closeTelescope nds (d+1) body)` by
    (irule CL_closeTelescope_bounded >> simp []) >>
  `CL_Expr_ErasedEq
     (CL_Expr_instantiate1 bd (CL_Expr_fvar d ty) 0)
     (CL_closeTelescope nds (d+1) body)` by
    (irule CL_Expr_ErasedEq_trans >>
     qexists_tac `CL_Expr_instantiate1
       (CL_Expr_abstract1 (CL_closeTelescope nds (d+1) body) d 0)
       (CL_Expr_fvar d h) 0` >>
     simp [CL_Model_erasedEq_abstract1_instantiate1] >>
     irule CL_Expr_ErasedEq_instantiate1 >> simp [CL_Expr_ErasedEq_def]) >>
  qpat_x_assum `CL_Verify_denote _ _ _ _ (CL_Expr_forallE ty bd) = SOME A`
    (qx_choose_then `ta` (qx_choose_then `ba` strip_assume_tac) o
     MATCH_MP CL_Verify_denote_forallE_inv) >>
  qpat_x_assum `!d body Y A. _` (qspecl_then
    [`d+1`, `body`, `CL_Expr_instantiate1 bd (CL_Expr_fvar d ty) 0`, `ba`]
    mp_tac) >>
  simp [] >>
  disch_then (qx_choose_then `bs` (qx_choose_then `b` strip_assume_tac)) >>
  qexistsl_tac [`ta::bs`, `b`] >>
  fs [CL_Semantics_mkPisAV_def, GSYM ADD1, ADD_CLAUSES] >>
  rpt gen_tac >> Cases_on `k` >> simp [oEL_def, GSYM ADD1, ADD_CLAUSES] >>
  metis_tac [CL_Verify_denote_erasedEq]
QED
