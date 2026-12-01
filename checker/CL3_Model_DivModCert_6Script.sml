Theory CL3_Model_DivModCert_6
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_CoreDefs CLT_Kernel_Basis_Names
  CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Name CLT_Model_Currency
  CLT_Model_Env_EnvModel CLT_Semantics_Interp CLT_Semantics_Sat CLT_Semantics_WellDenoted CLT_SetModel_Ops
  CLT_SetTheory_Core CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_Pt CLT_SetTheory_Derive_TypeU
  CLT_Term_Subst CLT_Term_Syntax CLT_Verify_Denote CLT_Verify_Level CLT_Verify_Shift CLT3_Kernel_Checker
  CLT3_Kernel_Env CLT3_Kernel_NatOpPinSet CLT_SetTheory_Derive_Univ CLT_Verify_InferLeaves CL_T3FEnvOk
  CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Verify_Denote_VClosed CL_Verify_Denote_VClosed_1 CL_SetTheory_Derive_Univ_1
  CL3_Semantics_DivModEval_1 CL3_Verify_Denote_Install_1 CL3_Verify_Denote_Install_2 CL3_Verify_Denote_Pinned_1
  CL3_Kernel_Checker_1 CL3_Kernel_CheckerBase_1 CL3_Kernel_TypeChecker_1 CL3_Model_Claims_1
  CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4
  CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8
  CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Model_Env_Laws_1 CL3_Model_Tiers_1 CL3_Model_Tiers_2 CL3_Model_Tiers_3 CL3_Verify_DivModInv_1
  CL3_Verify_EnvGuards_1 CL3_Model_NatEqs_1 CL3_Model_NatEqs_2 CL3_Model_NatEqs_3 CL3_Model_NatEqs_4
  CL3_Model_NatEqs_5 CL3_Model_NatEqs_6 CL3_Model_NatEqs_7 CL3_Model_NatEqs_8 CL3_Model_NatEqs_9
  CL3_Model_NatEqs_10 CL3_Model_NatEqs_11 CL3_Model_DivModCert_1 CL3_Model_DivModCert_2 CL3_Model_DivModCert_3
  CL3_Model_DivModCert_4 CL3_Model_DivModCert_5
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.DmFrame  Model_DivModCert.lean:665 *)
Definition CL_Model_DmFrame_def:
  CL_Model_DmFrame (L:'V CL_SetTheory_ops) (env:CL_Env) mp (c:CL_Name) (A:(CL_Name -> num) -> CL_Term_Term)
    (value':CL_Expr)
    (psi:CL_Name -> num) <=>
    CL_Verify_EqStored env /\
    CL_natName <> c /\
    CL_boolName <> c /\
    (!(d:num). CL_Verify_denote mp env psi d value' = SOME (A psi)) /\
    ~CL_Expr_hasFvar value' /\
    CL_Expr_looseBVarsBounded 0 value' /\
    (!(n:CL_Name).
       MEM n (CL_Model_dmHeadNames c) ==>
       n = c \/
       n <> c /\
       (?(ci:CL_ConstantInfo).
          CL_Env_findQ env n = SOME ci /\ (CL_ConstantInfo_toConstantVal ci).levelParams = [])) /\
    (!(n:CL_Name) (rho:num -> 'V). CL_Semantics_WellDenoted L rho (CL_Model_dmLeaf L env mp c A psi n)) /\
    (!(n:CL_Name) (rho:num -> 'V) (rho':num -> 'V).
       CL_Semantics_interp L rho (CL_Model_dmLeaf L env mp c A psi n) =
         CL_Semantics_interp L rho' (CL_Model_dmLeaf L env mp c A psi n)) /\
    (!(rho:num -> 'V). L.Mem (CL_Semantics_interp L rho (mp CL_natName psi)) (CL_SetTheory_univ L 1)) /\
    (!(rho:num -> 'V). L.Mem (CL_Semantics_interp L rho (mp CL_boolName psi)) (CL_SetTheory_univ L 1)) /\
    (!(n:CL_Name).
       MEM n (CL_Model_dmBinNames c) ==>
       (!(rho:num -> 'V).
          CL_Model_DmBinV L (CL_Semantics_interp L rho (mp CL_natName psi))
            (CL_Semantics_interp L rho (mp CL_natName psi))
            (CL_Semantics_interp L rho (CL_Model_dmLeaf L env mp c A psi n)))) /\
    (!(n:CL_Name).
       MEM n (CL_Model_dmUnNames c) ==>
       (!(rho:num -> 'V).
          CL_Model_DmUnV L (CL_Semantics_interp L rho (mp CL_natName psi))
            (CL_Semantics_interp L rho (mp CL_natName psi))
            (CL_Semantics_interp L rho (CL_Model_dmLeaf L env mp c A psi n)))) /\
    (!(rho:num -> 'V).
       CL_Model_DmBinV L (CL_Semantics_interp L rho (mp CL_natName psi))
         (CL_Semantics_interp L rho (mp CL_boolName psi))
         (CL_Semantics_interp L rho (CL_Model_dmLeaf L env mp c A psi CL_natBleName))) /\
    (!(rho:num -> 'V).
       L.Mem (CL_Semantics_interp L rho (CL_Model_dmLeaf L env mp c A psi CL_natZeroName))
         (CL_Semantics_interp L rho (mp CL_natName psi))) /\
    (!(bn:CL_Name).
       bn = CL_boolTrueName \/ bn = CL_boolFalseName ==>
       (!(rho:num -> 'V).
          L.Mem (CL_Semantics_interp L rho (CL_Model_dmLeaf L env mp c A psi bn))
            (CL_Semantics_interp L rho (mp CL_boolName psi))))
End

(* Lean: ConLeche.Model.DmFrame.read  Model_DivModCert.lean:723 *)
Theorem CL_Model_DmFrame_read:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(c:CL_Name) (A:(CL_Name -> num) -> CL_Term_Term) (value':CL_Expr) (psi:CL_Name -> num).
          CL_Model_DmFrame L env (FST mp) c A value' psi ==>
          (!(n:CL_Name).
             MEM n (CL_Model_dmHeadNames c) ==>
             (!(d:num).
                CL_Verify_denote (FST mp) env psi d (CL_Expr_substConst0 c value' (CL_Expr_const n [])) =
                  SOME (CL_Model_dmLeaf L env (FST mp) c A psi n)))))
Proof
  rw [CL_Model_DmFrame_def, CL_Model_dmLeaf_def, CL_Verify_acvalWith_def,
      CL_Expr_substConst0_def] >>
  first_x_assum (qspec_then `n` mp_tac) >> simp [] >>
  strip_tac >> gvs [] >> metis_tac [CL_Model_denote_levelless_const]
QED

(* Lean: ConLeche.Model.DmFrame.natLeaf  Model_DivModCert.lean:742 *)
Theorem CL_Model_DmFrame_natLeaf:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(c:CL_Name) (A:(CL_Name -> num) -> CL_Term_Term) (value':CL_Expr) (psi:CL_Name -> num).
          CL_Model_DmFrame L env (FST mp) c A value' psi ==>
          CL_Model_dmLeaf L env (FST mp) c A psi CL_natName = FST mp CL_natName psi))
Proof
  simp [CL_Model_DmFrame_def, CL_Model_dmLeaf_def, CL_Verify_acvalWith_def]
QED

(* Lean: ConLeche.Model.DmFrame.boolLeaf  Model_DivModCert.lean:749 *)
Theorem CL_Model_DmFrame_boolLeaf:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(c:CL_Name) (A:(CL_Name -> num) -> CL_Term_Term) (value':CL_Expr) (psi:CL_Name -> num).
          CL_Model_DmFrame L env (FST mp) c A value' psi ==>
          CL_Model_dmLeaf L env (FST mp) c A psi CL_boolName = FST mp CL_boolName psi))
Proof
  simp [CL_Model_DmFrame_def, CL_Model_dmLeaf_def, CL_Verify_acvalWith_def]
QED

(* Lean: ConLeche.Model.DmFrame.readNat  Model_DivModCert.lean:767 *)
Theorem CL_Model_DmFrame_readNat:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(c:CL_Name) (A:(CL_Name -> num) -> CL_Term_Term) (value':CL_Expr) (psi:CL_Name -> num).
          CL_Model_DmFrame L env (FST mp) c A value' psi ==>
          (!(d:num).
             CL_Verify_denote (FST mp) env psi d (CL_Expr_const CL_natName []) =
               SOME (FST mp CL_natName psi))))
Proof
  rw [CL_Model_DmFrame_def] >>
  qpat_x_assum `!n. MEM n (CL_Model_dmHeadNames c) ==> _`
    (qspec_then `CL_natName` mp_tac) >>
  simp [CL_Model_dmHeadNames_def] >>
  strip_tac >> metis_tac [CL_Model_denote_levelless_const]
QED

(* Lean: ConLeche.Model.dmCtxOk_natLeaves  Model_DivModCert.lean:778 *)
Theorem CL_Model_dmCtxOk_natLeaves:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(c:CL_Name) (A:(CL_Name -> num) -> CL_Term_Term) (value':CL_Expr) (psi:CL_Name -> num).
          CL_Model_DmFrame L env (FST mp) c A value' psi ==>
          (!(Deltaa:CL_Term_Term list).
             LENGTH Deltaa = 4 ==>
             CL_List_getD Deltaa 3 CL_Term_instInhabitedTerm = FST mp CL_natName psi ==>
             CL_List_getD Deltaa 2 CL_Term_instInhabitedTerm = FST mp CL_natName psi ==>
             (!(e:CL_Expr).
                CL_Semantics_dmLeavesOk e ==>
                CL_Model_CtxOk L env (FST mp) psi 4 Deltaa (CL_Expr_substConst0 c value' e)))))
Proof
  rpt strip_tac >>
  `CL_Verify_denote (FST mp) env psi 4 (CL_Expr_const CL_natName []) =
     SOME (FST mp CL_natName psi)` by metis_tac [CL_Model_DmFrame_readNat] >>
  `!k. CL_Term_Term_liftN k (FST mp CL_natName psi) 0 = FST mp CL_natName psi` by
    (fs [CL_Model_EnvModel_def, CL_Term_Term_Closed_def] >>
     irule CL_Term_Term_liftN_eq_self >> simp []) >>
  `!rho. CL_Model_WellDenotedTy L rho (FST mp CL_natName psi)` by
    (rw [CL_Model_WellDenotedTy_def]
     >- fs [CL_Model_EnvModel_def] >>
     metis_tac [CL_Model_DmFrame_def, CL_SetTheory_IsTy_of_mem_univ]) >>
  `CL_Expr_fvarLeaves (CL_Expr_substConst0 c value' e) = CL_Expr_fvarLeaves e` by
    (irule CL_Semantics_fvarLeaves_substConst0 >> fs [CL_Model_DmFrame_def]) >>
  irule CL_Model_ctxOk_pinnedLift >> simp [] >>
  rpt strip_tac >>
  drule_then (drule_then strip_assume_tac) CL_Semantics_dmLeavesOk_mem >>
  simp [CL_Expr_fvarsBelow_def]
QED

(* Lean: ConLeche.Model.dmSat_slots  Model_DivModCert.lean:810 *)
Theorem CL_Model_dmSat_slots:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(psi:CL_Name -> num) (Deltaa:CL_Term_Term list).
          LENGTH Deltaa = 4 ==>
          CL_List_getD Deltaa 3 CL_Term_instInhabitedTerm = FST mp CL_natName psi ==>
          CL_List_getD Deltaa 2 CL_Term_instInhabitedTerm = FST mp CL_natName psi ==>
          (!(rho:num -> 'V).
             CL_Semantics_Sat L Deltaa rho ==>
             (!(rho0:num -> 'V).
                L.Mem (rho 3) (CL_Semantics_interp L rho0 (FST mp CL_natName psi)) /\
                L.Mem (rho 2) (CL_Semantics_interp L rho0 (FST mp CL_natName psi))))))
Proof
  rpt strip_tac >>
  `!i. i < 4 ==> oEL i Deltaa = SOME (CL_List_getD Deltaa i CL_Term_instInhabitedTerm)` by
    simp [oEL_THM, CL_List_getD_def, CL_Option_getD_def] >>
  `oEL 3 Deltaa = SOME (FST mp CL_natName psi) /\
   oEL 2 Deltaa = SOME (FST mp CL_natName psi)` by
    (conj_tac >| [first_x_assum (qspec_then `3` mp_tac),
                 first_x_assum (qspec_then `2` mp_tac)] >> simp []) >>
  fs [CL_Semantics_Sat_def] >>
  imp_res_tac CL_Model_acval_interp_closed >> metis_tac []
QED
