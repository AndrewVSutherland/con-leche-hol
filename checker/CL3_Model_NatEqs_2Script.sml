Theory CL3_Model_NatEqs_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_Basis_Names CLT_Kernel_CoreDefs CL_Kernel_Expr_2 CLT_Term_Syntax
  CL_Verify_Denote_1 CLT_Verify_Level CLT_Verify_Denote CLT_Kernel_ExprOps CLT_SetTheory_Core
  CLT_Model_Env_EnvModel CL_Kernel_ExprOps_1 CLT_Semantics_Interp CL_Semantics_WellDenoted_1
  CLT_Semantics_WellDenoted CLT_Semantics_Sat CLT_SetModel_Ops CL_SetModel_Ops_2 CLT_SetTheory_Derive_Pt
  CL_Semantics_Interp_1 CLT_SetTheory_Derive_TypeU CL3_Kernel_CoreDefs_1 CL3_Model_NatEqs_1 CL_Semantics_Kit_1 CLT_Verify_Denote_VClosed
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.natOpTyPinned_shape_un  Model_NatEqs.lean:352 *)
Theorem CL_Model_natOpTyPinned_shape_un:
  !(env':CL_Env) (c:CL_Name) (ty:CL_Expr).
    c = CL_natPredName ==>
    CL_natOpTyPinned env' c ty ==>
    ty = CL_Expr_forallE (CL_Expr_const CL_natName []) (CL_Expr_const CL_natName [])
Proof
  rpt gen_tac >> disch_then SUBST1_TAC >> Cases_on `ty` >>
  simp [CL_natOpTyPinned_def, CL_natOpCod_def,
        EVAL ``CL_natPredName = CL_natBeqName``,
        EVAL ``CL_natPredName = CL_natBleName``]
QED

(* Lean: ConLeche.Model.denote_levelless_const  Model_NatEqs.lean:375 *)
Theorem CL_Model_denote_levelless_const:
  !(env:CL_Env) (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (psi:CL_Name -> num) (d:num) (n:CL_Name) (ci:CL_ConstantInfo).
    CL_Env_findQ env n = SOME ci ==>
    (CL_ConstantInfo_toConstantVal ci).levelParams = [] ==>
    CL_Verify_denote acval env psi d (CL_Expr_const n []) = SOME (acval n psi)
Proof
  rpt strip_tac >>
  `CL_Level_substFn psi [] [] = psi` by simp [FUN_EQ_THM, CL_Level_substFn_def] >>
  simp [Once CL_Verify_denote_def]
QED

(* Lean: ConLeche.Model.denote_pinnedBinTy  Model_NatEqs.lean:388 *)
Theorem CL_Model_denote_pinnedBinTy:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(psi:CL_Name -> num) (codN:CL_Name) (ciN:CL_ConstantInfo) (codCi:CL_ConstantInfo).
          CL_Env_findQ env CL_natName = SOME ciN ==>
          (CL_ConstantInfo_toConstantVal ciN).levelParams = [] ==>
          CL_Env_findQ env codN = SOME codCi ==>
          (CL_ConstantInfo_toConstantVal codCi).levelParams = [] ==>
          CL_Verify_denote m env psi 0
            (CL_Expr_forallE (CL_Expr_const CL_natName [])
               (CL_Expr_forallE (CL_Expr_const CL_natName []) (CL_Expr_const codN []))) =
            SOME (CL_Term_Term_pi (m CL_natName psi) (CL_Term_Term_pi (m CL_natName psi) (m codN psi)))))
Proof
  rpt strip_tac >>
  `!d. CL_Verify_denote m env psi d (CL_Expr_const CL_natName []) =
       SOME (m CL_natName psi)` by metis_tac [CL_Model_denote_levelless_const] >>
  `!d. CL_Verify_denote m env psi d (CL_Expr_const codN []) =
       SOME (m codN psi)` by metis_tac [CL_Model_denote_levelless_const] >>
  simp [CL_Verify_denote_forallE, CL_Expr_instantiate1_def]
QED

(* Lean: ConLeche.Model.denote_pinnedUnTy  Model_NatEqs.lean:418 *)
Theorem CL_Model_denote_pinnedUnTy:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(psi:CL_Name -> num) (ciN:CL_ConstantInfo).
          CL_Env_findQ env CL_natName = SOME ciN ==>
          (CL_ConstantInfo_toConstantVal ciN).levelParams = [] ==>
          CL_Verify_denote m env psi 0
            (CL_Expr_forallE (CL_Expr_const CL_natName []) (CL_Expr_const CL_natName [])) =
            SOME (CL_Term_Term_pi (m CL_natName psi) (m CL_natName psi))))
Proof
  rpt strip_tac >>
  `!d. CL_Verify_denote m env psi d (CL_Expr_const CL_natName []) =
       SOME (m CL_natName psi)` by metis_tac [CL_Model_denote_levelless_const] >>
  simp [CL_Verify_denote_forallE, CL_Expr_instantiate1_def]
QED

Theorem nat_head_leaf_cons[local]:
  CL_SetTheory L /\ CL_Model_EnvModel L env m ==>
  !n psi x rho.
    CL_Semantics_interp L (CL_Semantics_cons x rho) (m n psi) =
    CL_Semantics_interp L rho (m n psi)
Proof
  rpt strip_tac >>
  irule CL_Semantics_interp_closed >>
  fs [CL_Model_EnvModel_def, CL_Term_Term_Closed_def]
QED

(* Lean: ConLeche.Model.natBinHead_of_parts  Model_NatEqs.lean:439 *)
Theorem CL_Model_natBinHead_of_parts:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(psi:CL_Name -> num) (f:CL_Expr) (fa:CL_Term_Term) (codN:CL_Name).
          CL_Verify_denote m env psi 2 f = SOME fa ==>
          (!(rho:num -> 'V). CL_Semantics_WellDenoted L rho fa) ==>
          (!(rho:num -> 'V).
             L.Mem (CL_Semantics_interp L rho fa)
               (CL_Semantics_interp L rho
                  (CL_Term_Term_pi (m CL_natName psi) (CL_Term_Term_pi (m CL_natName psi) (m codN psi))))) ==>
          (!(rho:num -> 'V).
             CL_Semantics_WellDenoted L rho
               (CL_Term_Term_pi (m CL_natName psi) (CL_Term_Term_pi (m CL_natName psi) (m codN psi)))) ==>
          CL_Model_NatBinHead L env m psi f (\(rho:num -> 'V). CL_Semantics_interp L rho (m codN psi))))
Proof
  rpt strip_tac >>
  `!n x rho. CL_Semantics_interp L (CL_Semantics_cons x rho) (m n psi) =
             CL_Semantics_interp L rho (m n psi)` by metis_tac [nat_head_leaf_cons] >>
  PURE_REWRITE_TAC [CL_Model_NatBinHead_def, CL_Model_natLeafV_def, CL_Model_natLeafAV_def] >>
  qexists_tac `fa` >> simp [] >> rpt strip_tac >>
  TRY (qpat_x_assum `!r. CL_Semantics_WellDenoted L r (CL_Term_Term_pi _ _)`
        (qspec_then `rho` mp_tac) >>
       simp [CL_Semantics_WellDenoted_pi] >> NO_TAC) >>
  qpat_x_assum `!r. L.Mem _ _` (qspec_then `rho` assume_tac) >>
  qabbrev_tac `A = CL_Semantics_interp L rho (m CL_natName psi)` >>
  qabbrev_tac `B = CL_Semantics_interp L rho (m codN psi)` >>
  qexistsl_tac [`CL_SetModel_propN L A (\x. CL_SetModel_piV L A (\y. B))`,
                `CL_SetModel_propN L A (\y. B)`] >>
  simp [GSYM CL_SetModel_piV_def, CL_SetModel_propN_eq_zero] >>
  unabbrev_all_tac >>
  qpat_x_assum `L.Mem _ _` mp_tac >> simp [CL_Semantics_interp_pi]
QED

(* Lean: ConLeche.Model.natUnHead_of_parts  Model_NatEqs.lean:478 *)
Theorem CL_Model_natUnHead_of_parts:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(psi:CL_Name -> num) (f:CL_Expr) (fa:CL_Term_Term) (codN:CL_Name).
          CL_Verify_denote m env psi 2 f = SOME fa ==>
          (!(rho:num -> 'V). CL_Semantics_WellDenoted L rho fa) ==>
          (!(rho:num -> 'V).
             L.Mem (CL_Semantics_interp L rho fa)
               (CL_Semantics_interp L rho (CL_Term_Term_pi (m CL_natName psi) (m codN psi)))) ==>
          (!(rho:num -> 'V).
             CL_Semantics_WellDenoted L rho (CL_Term_Term_pi (m CL_natName psi) (m codN psi))) ==>
          CL_Model_NatUnHead L env m psi f (\(rho:num -> 'V). CL_Semantics_interp L rho (m codN psi))))
Proof
  rpt strip_tac >>
  `!n x rho. CL_Semantics_interp L (CL_Semantics_cons x rho) (m n psi) =
             CL_Semantics_interp L rho (m n psi)` by metis_tac [nat_head_leaf_cons] >>
  PURE_REWRITE_TAC [CL_Model_NatUnHead_def, CL_Model_natLeafV_def, CL_Model_natLeafAV_def] >>
  qexists_tac `fa` >> simp [] >> rpt strip_tac >>
  TRY (qpat_x_assum `!r. CL_Semantics_WellDenoted L r (CL_Term_Term_pi _ _)`
        (qspec_then `rho` mp_tac) >>
       simp [CL_Semantics_WellDenoted_pi] >> NO_TAC) >>
  qpat_x_assum `!r. L.Mem _ _` (qspec_then `rho` assume_tac) >>
  qabbrev_tac `A = CL_Semantics_interp L rho (m CL_natName psi)` >>
  qabbrev_tac `B = CL_Semantics_interp L rho (m codN psi)` >>
  qexists_tac `CL_SetModel_propN L A (\x. B)` >>
  simp [GSYM CL_SetModel_piV_def, CL_SetModel_propN_eq_zero] >>
  unabbrev_all_tac >>
  qpat_x_assum `L.Mem _ _` mp_tac >> simp [CL_Semantics_interp_pi]
QED
