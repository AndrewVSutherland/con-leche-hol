Theory CL3_Model_DivModCert_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_CoreDefs CLT_Kernel_Basis_Names
  CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Name CLT_Model_Currency
  CLT_Model_Env_EnvModel CLT_Semantics_Interp CLT_Semantics_Sat CLT_Semantics_WellDenoted CLT_SetModel_Ops
  CLT_SetTheory_Core CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_Pt CLT_SetTheory_Derive_TypeU
  CLT_Term_Subst CLT_Term_Syntax CLT_Verify_Denote CLT_Verify_Level CLT_Verify_Shift CLT3_Kernel_Checker
  CLT3_Kernel_Env CLT3_Kernel_NatOpPinSet CLT_SetTheory_Derive_Univ CLT_Verify_InferLeaves CL_T3FEnvOk
  CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CL_SetModel_Ops_1 CL_SetModel_Ops_2
  CLT_Verify_Denote_VClosed CL_Semantics_Kit_1
  CL_Semantics_WellDenoted_1 CL_Semantics_Interp_1 CL3_Semantics_DivModEval_1 CL3_Verify_Denote_Install_1
  CL3_Verify_Denote_Install_2 CL3_Verify_Denote_Pinned_1 CL3_Kernel_Checker_1 CL3_Kernel_CheckerBase_1
  CL3_Kernel_TypeChecker_1 CL3_Model_Claims_1 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2
  CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6
  CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_Env_Laws_1 CL3_Model_Tiers_1 CL3_Model_Tiers_2
  CL3_Model_Tiers_3 CL3_Verify_DivModInv_1 CL3_Verify_EnvGuards_1 CL3_Model_NatEqs_1 CL3_Model_NatEqs_2
  CL3_Model_NatEqs_3 CL3_Model_NatEqs_4 CL3_Model_NatEqs_5 CL3_Model_NatEqs_6 CL3_Model_NatEqs_7
  CL3_Model_NatEqs_8 CL3_Model_NatEqs_9 CL3_Model_NatEqs_10 CL3_Model_NatEqs_11
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.DmBinV  Model_DivModCert.lean:54 *)
Definition CL_Model_DmBinV_def:
  (CL_Model_DmBinV : 'V CL_SetTheory_ops -> 'V -> 'V -> 'V -> bool) (L:'V CL_SetTheory_ops) (natS:'V)
    (codS:'V)
    (f:'V) <=>
    ?(b1:num) (b2:num).
      L.Mem f (CL_SetModel_piR L b1 natS (\(x:'V). CL_SetModel_piR L b2 natS (\(x1:'V). codS))) /\
      (b1 = 0 ==>
       (!(x:'V).
          L.Mem x natS ==> L.Mem (CL_SetModel_piR L b2 natS (\(x1:'V). codS)) (CL_SetTheory_univZero L))) /\
      (b2 = 0 ==> (!(x:'V). L.Mem x natS ==> L.Mem codS (CL_SetTheory_univZero L))) /\
      CL_SetTheory_IsTy L natS
End

(* Lean: ConLeche.Model.DmUnV  Model_DivModCert.lean:62 *)
Definition CL_Model_DmUnV_def:
  (CL_Model_DmUnV : 'V CL_SetTheory_ops -> 'V -> 'V -> 'V -> bool) (L:'V CL_SetTheory_ops) (natS:'V)
    (codS:'V)
    (f:'V) <=>
    ?(b1:num).
      L.Mem f (CL_SetModel_piR L b1 natS (\(x:'V). codS)) /\
      (b1 = 0 ==> (!(x:'V). L.Mem x natS ==> L.Mem codS (CL_SetTheory_univZero L))) /\
      CL_SetTheory_IsTy L natS
End

Theorem dm_app_mem_const_piR[local]:
  !L v A CC f a.
    CL_SetTheory L /\ L.Mem f (CL_SetModel_piR L v A (\x. CC)) /\ L.Mem a A /\
    (v = 0 ==> !x. L.Mem x A ==> L.Mem CC (CL_SetTheory_univZero L)) ==>
    L.Mem (CL_SetTheory_app L f a) CC
Proof
  rpt gen_tac >> strip_tac >>
  metis_tac [GEN_ALL (BETA_RULE (Q.SPECL [`L`, `v`, `A`, `f`, `a`, `\x. CC`] CL_SetModel_app_mem_piR))]
QED

(* Lean: ConLeche.Model.DmBinV.app  Model_DivModCert.lean:67 *)
Theorem CL_Model_DmBinV_app:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(natS:'V) (codS:'V) (f:'V) (x:'V) (y:'V).
       CL_Model_DmBinV L natS codS f ==>
       L.Mem x natS ==>
       L.Mem y natS ==>
       L.Mem (CL_SetTheory_app L (CL_SetTheory_app L f x) y) codS)
Proof
  rw [CL_Model_DmBinV_def] >>
  `L.Mem (CL_SetTheory_app L f x) (CL_SetModel_piR L b2 natS (\z. codS))`
    by (irule dm_app_mem_const_piR >> metis_tac []) >>
  irule dm_app_mem_const_piR >> metis_tac []
QED

(* Lean: ConLeche.Model.DmUnV.app  Model_DivModCert.lean:76 *)
Theorem CL_Model_DmUnV_app:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(natS:'V) (codS:'V) (f:'V) (x:'V).
       CL_Model_DmUnV L natS codS f ==> L.Mem x natS ==> L.Mem (CL_SetTheory_app L f x) codS)
Proof
  rw [CL_Model_DmUnV_def] >> irule dm_app_mem_const_piR >> metis_tac []
QED

Theorem dm_appliesTo_const_piR[local]:
  !L v A CC f a.
    CL_SetTheory L /\ L.Mem f (CL_SetModel_piR L v A (\x. CC)) /\
    CL_SetTheory_IsTy L A /\ L.Mem a A ==>
    CL_SetModel_AppliesTo L f a
Proof
  rpt gen_tac >> strip_tac >>
  metis_tac [GEN_ALL (BETA_RULE (Q.SPECL [`L`, `v`, `A`, `f`, `a`, `\x. CC`] CL_SetModel_appliesTo_of_mem_piR))]
QED

(* Lean: ConLeche.Model.DmBinV.ok1  Model_DivModCert.lean:82 *)
Theorem CL_Model_DmBinV_ok1:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(natS:'V) (codS:'V) (f:'V) (x:'V).
       CL_Model_DmBinV L natS codS f ==>
       L.Mem x natS ==>
       (!(rho:num -> 'V) (fa:CL_Term_Term) (xa:CL_Term_Term).
          CL_Semantics_WellDenoted L rho fa ==>
          CL_Semantics_WellDenoted L rho xa ==>
          CL_Semantics_interp L rho fa = f ==>
          CL_Semantics_interp L rho xa = x ==>
          CL_Semantics_WellDenoted L rho (CL_Term_Term_app fa xa)))
Proof
  rpt strip_tac >> fs [CL_Model_DmBinV_def, Once CL_Semantics_WellDenoted_app] >>
  irule dm_appliesTo_const_piR >> metis_tac []
QED

(* Lean: ConLeche.Model.DmBinV.wellDenoted  Model_DivModCert.lean:92 *)
Theorem CL_Model_DmBinV_wellDenoted:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(natS:'V) (codS:'V) (f:'V) (x:'V) (y:'V).
       CL_Model_DmBinV L natS codS f ==>
       L.Mem x natS ==>
       L.Mem y natS ==>
       (!(rho:num -> 'V) (fa:CL_Term_Term) (xa:CL_Term_Term) (ya:CL_Term_Term).
          CL_Semantics_WellDenoted L rho fa ==>
          CL_Semantics_WellDenoted L rho xa ==>
          CL_Semantics_WellDenoted L rho ya ==>
          CL_Semantics_interp L rho fa = f ==>
          CL_Semantics_interp L rho xa = x ==>
          CL_Semantics_interp L rho ya = y ==>
          CL_Semantics_WellDenoted L rho (CL_Term_Term_app (CL_Term_Term_app fa xa) ya)))
Proof
  rpt strip_tac >>
  `CL_Semantics_WellDenoted L rho (CL_Term_Term_app fa xa)`
    by (irule CL_Model_DmBinV_ok1 >> metis_tac []) >>
  fs [CL_Model_DmBinV_def, Once CL_Semantics_WellDenoted_app, CL_Semantics_interp_app] >>
  `L.Mem (CL_SetTheory_app L f x) (CL_SetModel_piR L b2 natS (\z. codS))`
    by (irule dm_app_mem_const_piR >> metis_tac []) >>
  irule dm_appliesTo_const_piR >> metis_tac []
QED

(* Lean: ConLeche.Model.DmUnV.ok1  Model_DivModCert.lean:110 *)
Theorem CL_Model_DmUnV_ok1:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(natS:'V) (codS:'V) (f:'V) (x:'V).
       CL_Model_DmUnV L natS codS f ==>
       L.Mem x natS ==>
       (!(rho:num -> 'V) (fa:CL_Term_Term) (xa:CL_Term_Term).
          CL_Semantics_WellDenoted L rho fa ==>
          CL_Semantics_WellDenoted L rho xa ==>
          CL_Semantics_interp L rho fa = f ==>
          CL_Semantics_interp L rho xa = x ==>
          CL_Semantics_WellDenoted L rho (CL_Term_Term_app fa xa)))
Proof
  rpt strip_tac >> fs [CL_Model_DmUnV_def, Once CL_Semantics_WellDenoted_app] >>
  irule dm_appliesTo_const_piR >> metis_tac []
QED

Theorem dm_interp_acval_closed[local]:
  !L env m n psi rho rho1.
    CL_SetTheory L /\ CL_Model_EnvModel L env m ==>
    CL_Semantics_interp L rho (m n psi) = CL_Semantics_interp L rho1 (m n psi)
Proof
  rw [CL_Model_EnvModel_def, CL_Term_Term_Closed_def] >>
  irule CL_Semantics_interp_closed >> simp []
QED

Theorem dm_interp_pi_const[local]:
  !L env m rho0 rho n codN psi.
    CL_SetTheory L /\ CL_Model_EnvModel L env m ==>
    CL_Semantics_interp L rho0 (CL_Term_Term_pi (m n psi) (m codN psi)) =
    CL_SetModel_piV L (CL_Semantics_interp L rho (m n psi))
      (\x. CL_Semantics_interp L rho (m codN psi))
Proof
  rpt strip_tac >> fs [CL_Semantics_interp_pi] >>
  `CL_Semantics_interp L rho0 (m n psi) = CL_Semantics_interp L rho (m n psi)`
    by metis_tac [dm_interp_acval_closed] >>
  `(\x. CL_Semantics_interp L (CL_Semantics_cons x rho0) (m codN psi)) =
    (\x. CL_Semantics_interp L rho (m codN psi))`
    by (rw [FUN_EQ_THM] >> metis_tac [dm_interp_acval_closed]) >>
  fs []
QED

(* Lean: ConLeche.Model.dmBinV_of_parts  Model_DivModCert.lean:129 *)
Theorem CL_Model_dmBinV_of_parts:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(psi:CL_Name -> num) (codN:CL_Name) (fa:CL_Term_Term) (rho:num -> 'V).
          L.Mem (CL_Semantics_interp L rho fa)
            (CL_Semantics_interp L rho
               (CL_Term_Term_pi (m CL_natName psi) (CL_Term_Term_pi (m CL_natName psi) (m codN psi)))) ==>
          CL_Semantics_WellDenoted L rho
            (CL_Term_Term_pi (m CL_natName psi) (CL_Term_Term_pi (m CL_natName psi) (m codN psi))) ==>
          CL_Model_DmBinV L (CL_Semantics_interp L rho (m CL_natName psi))
            (CL_Semantics_interp L rho (m codN psi))
            (CL_Semantics_interp L rho fa)))
Proof
  rpt strip_tac >>
  `(\x. CL_Semantics_interp L (CL_Semantics_cons x rho)
          (CL_Term_Term_pi (m CL_natName psi) (m codN psi))) =
    (\x. CL_SetModel_piV L (CL_Semantics_interp L rho (m CL_natName psi))
          (\y. CL_Semantics_interp L rho (m codN psi)))`
    by (rw [FUN_EQ_THM] >> irule dm_interp_pi_const >> metis_tac []) >>
  qpat_x_assum `CL_SetTheory L` (fn h =>
    assume_tac h >>
    qpat_x_assum `L.Mem _ (CL_Semantics_interp _ _ (CL_Term_Term_pi _ _))`
      (assume_tac o ONCE_REWRITE_RULE [MATCH_MP CL_Semantics_interp_pi h]) >>
    qpat_x_assum `CL_Semantics_WellDenoted _ _ (CL_Term_Term_pi _ _)`
      (strip_assume_tac o ONCE_REWRITE_RULE [MATCH_MP CL_Semantics_WellDenoted_pi h])) >>
  qpat_x_assum `(\x. CL_Semantics_interp _ _ _) = _` (fn h =>
    qpat_x_assum `L.Mem _ (CL_SetModel_piV _ _ _)` (assume_tac o REWRITE_RULE [h])) >>
  qabbrev_tac `N = CL_Semantics_interp L rho (m CL_natName psi)` >>
  qabbrev_tac `CC = CL_Semantics_interp L rho (m codN psi)` >>
  rewrite_tac [CL_Model_DmBinV_def] >>
  qexistsl_tac [`CL_SetModel_propN L N (\x. CL_SetModel_piV L N (\y. CC))`,
                `CL_SetModel_propN L N (\y. CC)`] >>
  fs [CL_SetModel_piV_def, CL_SetModel_propN_eq_zero]
QED

(* Lean: ConLeche.Model.dmUnV_of_parts  Model_DivModCert.lean:164 *)
Theorem CL_Model_dmUnV_of_parts:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(psi:CL_Name -> num) (codN:CL_Name) (fa:CL_Term_Term) (rho:num -> 'V).
          L.Mem (CL_Semantics_interp L rho fa)
            (CL_Semantics_interp L rho (CL_Term_Term_pi (m CL_natName psi) (m codN psi))) ==>
          CL_Semantics_WellDenoted L rho (CL_Term_Term_pi (m CL_natName psi) (m codN psi)) ==>
          CL_Model_DmUnV L (CL_Semantics_interp L rho (m CL_natName psi))
            (CL_Semantics_interp L rho (m codN psi))
            (CL_Semantics_interp L rho fa)))
Proof
  rpt strip_tac >>
  `CL_Semantics_interp L rho (CL_Term_Term_pi (m CL_natName psi) (m codN psi)) =
   CL_SetModel_piV L (CL_Semantics_interp L rho (m CL_natName psi))
     (\x. CL_Semantics_interp L rho (m codN psi))`
    by (irule dm_interp_pi_const >> metis_tac []) >>
  qpat_x_assum `CL_SetTheory L` (fn h =>
    assume_tac h >>
    qpat_x_assum `CL_Semantics_WellDenoted _ _ (CL_Term_Term_pi _ _)`
      (strip_assume_tac o ONCE_REWRITE_RULE [MATCH_MP CL_Semantics_WellDenoted_pi h])) >>
  qpat_x_assum `CL_Semantics_interp _ _ (CL_Term_Term_pi _ _) = _` (fn h =>
    qpat_x_assum `L.Mem _ (CL_Semantics_interp _ _ (CL_Term_Term_pi _ _))`
      (assume_tac o REWRITE_RULE [h])) >>
  rewrite_tac [CL_Model_DmUnV_def] >>
  qexists_tac `CL_SetModel_propN L (CL_Semantics_interp L rho (m CL_natName psi))
                 (\x. CL_Semantics_interp L rho (m codN psi))` >>
  fs [CL_SetModel_piV_def, CL_SetModel_propN_eq_zero]
QED
