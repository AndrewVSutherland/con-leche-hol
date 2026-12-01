Theory CL3_Model_ReduceOps_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Kernel_Name CLT3_Kernel_TrustAxioms CLT_Kernel_Env CLT_SetTheory_Core CLT_Model_Env_EnvModel
  CLT_Semantics_Interp CLT_Semantics_Sat CLT_Kernel_Expr CLT_Kernel_Basis_Names CLT_Kernel_CoreDefs
  CLT_Kernel_Basis_Builder CLT_Kernel_ExprOps CL3_Model_NatEqs_1 CL3_Model_NatEqs_2 CL3_Model_NatEqs_3 CL3_Model_NatEqs_4
  CL3_Model_NatEqs_5 CL3_Model_NatEqs_6 CL3_Model_NatEqs_7 CL3_Model_NatEqs_8 CL3_Model_NatEqs_9
  CL3_Model_NatEqs_10 CL3_Model_NatEqs_11
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.elemA  Model_ReduceOps.lean:75 *)
Definition CL_Model_elemA_def:
  (CL_Model_elemA : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (L:'V CL_SetTheory_ops)
    (env:CL_Env)
    (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (c:CL_Name)
    (psi:CL_Name -> num) =
    m (CL_reduceElemName c) psi
End

(* Lean: ConLeche.Model.elemCtx  Model_ReduceOps.lean:82 *)
Definition CL_Model_elemCtx_def:
  (CL_Model_elemCtx : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> CL_Name -> (CL_Name -> num) -> CL_Term_Term list)
    (L:'V CL_SetTheory_ops)
    (env:CL_Env)
    (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (c:CL_Name)
    (psi:CL_Name -> num) =
    [CL_Model_elemA L env m c psi]
End

(* Lean: ConLeche.Model.sat_elemCtx  Model_ReduceOps.lean:87 *)
Theorem CL_Model_sat_elemCtx:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(c:CL_Name) (psi:CL_Name -> num) (rho:num -> 'V) (x:'V).
          L.Mem x (CL_Semantics_interp L rho (CL_Model_elemA L env m c psi)) ==>
          CL_Semantics_Sat L (CL_Model_elemCtx L env m c psi) (CL_Semantics_cons x rho)))
Proof
  rw [CL_Semantics_Sat_def, CL_Model_elemCtx_def, CL_Model_elemA_def] >>
  Cases_on `i` >>
  gvs [oEL_def, CL_Semantics_cons_def, GSYM ADD1, ADD_CLAUSES, ETA_AX]
QED

(* Lean: ConLeche.Model.reduceElemTy_constS  Model_ReduceOps.lean:102 *)
Theorem CL_Model_reduceElemTy_constS:
  !(c:CL_Name). CL_reduceElemTy c = CL_Expr_const (CL_reduceElemName c) []
Proof
  simp [CL_reduceElemTy_def, CL_reduceElemName_def] >>
  rw []
QED

(* Lean: ConLeche.Model.reduceOp_shapeS  Model_ReduceOps.lean:109 *)
Theorem CL_Model_reduceOp_shapeS:
  !(c:CL_Name) (type':CL_Expr).
    MEM c CL_reduceOpNames ==>
    type' = (CL_reduceOpCvA c).type ==>
    type' = CL_Expr_forallE (CL_reduceElemTy c) (CL_reduceElemTy c)
Proof
  rw [CL_reduceOpNames_def] >>
  fs [CL_reduceOpCvA_def, CL_reduceNatCvA_def, CL_reduceBoolCvA_def,
      CL_reduceOpRaw_def, CL_BasisDSL_pi_def] >>
  rw []
QED

(* Lean: ConLeche.Model.reduceCertVar_fvarLeaves  Model_ReduceOps.lean:134 *)
Theorem CL_Model_reduceCertVar_fvarLeaves:
  !(c:CL_Name). CL_Expr_fvarLeaves (CL_reduceCertVar c) = [(0, CL_reduceElemTy c)]
Proof
  simp [CL_reduceCertVar_def, CL_Model_reduceElemTy_constS, CL_Expr_fvarLeaves_def]
QED
