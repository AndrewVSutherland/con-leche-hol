Theory CL3_Model_Env_LeafInterp_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Kernel_Name CLT_Semantics_Interp CLT_SetTheory_Core CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Basis_Names
  CLT3_Kernel_CoreDefs CLT_Model_Env_EnvModel CLT_Verify_Denote CLT_Kernel_CoreDefs CLT3_Kernel_TrustAxioms
  CLT_SetTheory_Derive_Graphs CLT3_Kernel_StdAxioms CL3_Verify_Denote_Install_1 CL3_Verify_Denote_Install_2
  CL3_Verify_EnvGuards_1 CL3_Model_Env_Laws_1 CL3_Kernel_CoreDefs_1 CL3_Semantics_DivModEval_1
  CL3_Model_Env_LeafInterp_1 CL3_Model_Env_LeafInterp_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.leavesAlike_acvalWith  Model_Env_LeafInterp.lean:148 *)
Theorem CL_Model_leavesAlike_acvalWith:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(a:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (n:CL_Name) (A:(CL_Name -> num) -> CL_Term_Term) (B:(CL_Name -> num) -> CL_Term_Term).
       (!(psi:CL_Name -> num) (rho:num -> 'V).
          CL_Semantics_interp L rho (A psi) = CL_Semantics_interp L rho (B psi)) ==>
       CL_Model_LeavesAlike L (CL_Verify_acvalWith a n A) (CL_Verify_acvalWith a n B))
Proof
  rw [CL_Model_LeavesAlike_def, CL_Verify_acvalWith_def] >>
  IF_CASES_TAC >> simp []
QED

(* Lean: ConLeche.Model.NatOps.of_alike  Model_Env_LeafInterp.lean:163 *)
Theorem CL_Model_NatOps_of_alike:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(m':CL_Name -> (CL_Name -> num) -> CL_Term_Term).
          CL_Model_EnvModel L env m' ==>
          CL_Model_LeavesAlike L m m' ==>
          (!(phi:CL_Name -> num). CL_Model_NatOps L env m phi ==> CL_Model_NatOps L env m' phi)))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  qpat_x_assum `CL_Model_NatOps L env m phi` mp_tac >>
  PURE_REWRITE_TAC [CL_Model_NatOps_def] >>
  disch_tac >> rpt (gen_tac ORELSE disch_tac) >>
  qpat_x_assum `!c. MEM c CL_natOpNames ==> _` (qspec_then `c` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspec_then `ci` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  strip_tac >> asm_rewrite_tac [] >>
  rpt (gen_tac ORELSE disch_tac) >>
  qpat_x_assum `!eq. MEM eq (CL_natOpEquations 0 c) ==> _`
    (qspec_then `eq` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qx_choose_then `l` (qx_choose_then `r` strip_assume_tac)) >>
  `?l'. CL_Verify_denote m' env phi 2 (FST eq) = SOME l' /\
        !rho. CL_Semantics_interp L rho l = CL_Semantics_interp L rho l'`
    by metis_tac [CL_Model_denote_leavesAlike] >>
  `?r'. CL_Verify_denote m' env phi 2 (SND eq) = SOME r' /\
        !rho. CL_Semantics_interp L rho r = CL_Semantics_interp L rho r'`
    by metis_tac [CL_Model_denote_leavesAlike] >>
  qexistsl_tac [`l'`, `r'`] >> fs [CL_Model_LeavesAlike_def] >> metis_tac []
QED

(* Lean: ConLeche.Model.DivMod.of_alike  Model_Env_LeafInterp.lean:176 *)
Theorem CL_Model_DivMod_of_alike:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(m':CL_Name -> (CL_Name -> num) -> CL_Term_Term).
          CL_Model_EnvModel L env m' ==>
          CL_Model_LeavesAlike L m m' ==>
          (!(phi:CL_Name -> num). CL_Model_DivMod L env m phi ==> CL_Model_DivMod L env m' phi)))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  qpat_x_assum `CL_Model_LeavesAlike _ _ _`
    (fn h => PURE_REWRITE_TAC
       [CL_Model_DivMod_def, GSYM (REWRITE_RULE [CL_Model_LeavesAlike_def] h)]) >>
  first_assum (ACCEPT_TAC o REWRITE_RULE [CL_Model_DivMod_def])
QED

(* Lean: ConLeche.Model.ReduceOps.of_alike  Model_Env_LeafInterp.lean:187 *)
Theorem CL_Model_ReduceOps_of_alike:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(m':CL_Name -> (CL_Name -> num) -> CL_Term_Term).
          CL_Model_EnvModel L env m' ==>
          CL_Model_LeavesAlike L m m' ==>
          CL_Model_ReduceOps L env m ==>
          CL_Model_ReduceOps L env m'))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  qpat_x_assum `CL_Model_LeavesAlike _ _ _`
    (fn h => PURE_REWRITE_TAC
       [CL_Model_ReduceOps_def, GSYM (REWRITE_RULE [CL_Model_LeavesAlike_def] h)]) >>
  first_assum (ACCEPT_TAC o REWRITE_RULE [CL_Model_ReduceOps_def])
QED
