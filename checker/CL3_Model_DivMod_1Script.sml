Theory CL3_Model_DivMod_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_EvalLemmas CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Kernel_Basis_Names CLT_Kernel_Name CLT_Kernel_CoreDefs CLT3_Kernel_CoreDefs CLT_SetTheory_Derive_Graphs
  CLT_SetTheory_Core CL_Kernel_Name_1 CLT_Kernel_Env CLT_Kernel_Expr CL_Verify_EnvGuards_1 CLT_Term_Syntax
  CLT_Semantics_Interp CLT_Model_Env_EnvModel CLT_SetTheory_Derive_Univ CLT_Semantics_WellDenoted
  CLT_SetTheory_Derive_Pt CLT_Kernel_Basis CLT_Verify_EnvPreds CLT_Verify_Denote_Pinned CLT_Kernel_Basis_Eq
  CL3_Semantics_DivModEval_1 CL3_Verify_EnvGuards_1 CL3_Kernel_CoreDefs_1 CL3_Verify_Denote_Install_1
  CL3_Verify_Denote_Install_2 CL3_Model_Env_Laws_1 CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.dmValNames  Model_DivMod.lean:45 *)
Definition CL_Model_dmValNames_def:
  (CL_Model_dmValNames : CL_Name -> CL_Name list) (c:CL_Name) =
    CL_natName ::
      CL_boolTrueName ::
        CL_boolFalseName :: CL_natZeroName :: CL_natSuccName :: CL_natBleName :: c :: CL_natOpDeps c
End

val dm_name_simps = [CL_natPredName_def, CL_natAddName_def, CL_natSubName_def, CL_natMulName_def, CL_natPowName_def, CL_natBeqName_def, CL_natBleName_def, CL_natDivName_def, CL_natModName_def, CL_natGcdName_def, CL_natLandName_def, CL_natLorName_def, CL_natXorName_def, CL_natShiftLeftName_def, CL_natShiftRightName_def, CL_Str_11];

(* Lean: ConLeche.Model.divModClausesV_congr  Model_DivMod.lean:59 *)
Theorem CL_Model_divModClausesV_congr:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(vall:CL_Name -> 'V) (val':CL_Name -> 'V) (c:CL_Name) (x:'V) (y:'V).
       MEM c CL_natDivModNames ==>
       (!(n:CL_Name). MEM n (CL_Model_dmValNames c) ==> vall n = val' n) ==>
       (CL_Semantics_DivModClausesV L vall c x y <=> CL_Semantics_DivModClausesV L val' c x y))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >>
  simp [CL_natDivModNames_def] >> strip_tac >> gvs [] >>
  simp ([CL_Model_dmValNames_def, CL_natOpDeps_def, DISJ_IMP_THM,
         FORALL_AND_THM, CL_Semantics_DivModClausesV_def] @ dm_name_simps) >>
  strip_tac >> simp []
QED

(* Lean: ConLeche.Model.dmValNames_stored  Model_DivMod.lean:122 *)
Theorem CL_Model_dmValNames_stored:
  !(env:CL_Env) (c:CL_Name).
    MEM c CL_natDivModNames ==>
    CL_natOpGuard env c ==>
    IS_SOME (CL_Env_findQ env c) ==>
    (!(n:CL_Name). MEM n (CL_Model_dmValNames c) ==> IS_SOME (CL_Env_findQ env n))
Proof
  rpt gen_tac >> strip_tac >> strip_tac >> strip_tac >>
  drule CL_natOpGuard_inv >> strip_tac >>
  drule CL_natLitSupported_inv >> strip_tac >>
  `MEM CL_natBleName (CL_natOpDeps c)` by
    (fs [CL_natDivModNames_def] >> gvs [] >> simp (CL_natOpDeps_def :: dm_name_simps)) >>
  simp [CL_Model_dmValNames_def] >> metis_tac [optionTheory.IS_SOME_DEF]
QED

Theorem dm_env_eta[local]:
  !env:CL_Env. <| consts := env.consts; tables := env.tables |> = env
Proof
  simp [CL_Env_component_equality]
QED

(* Lean: ConLeche.Model.divMod_entry_cons  Model_DivMod.lean:157 *)
Theorem CL_Model_divMod_entry_cons:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(phi:CL_Name -> num).
          CL_Model_DivMod L env m phi ==>
          (!(c0:CL_ConstantInfo) (A:(CL_Name -> num) -> CL_Term_Term).
             CL_Env_findQ env (CL_ConstantInfo_name c0) = NONE ==>
             (!(m2:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
                CL_Model_EnvModel L <| consts := (c0 :: env.consts) ; tables := env.tables |> m2 ==>
                m2 = CL_Verify_acvalWith m (CL_ConstantInfo_name c0) A ==>
                (!(c:CL_Name).
                   MEM c CL_natDivModNames ==>
                   c <> CL_ConstantInfo_name c0 ==>
                   (!(ci:CL_ConstantInfo).
                      CL_Env_findQ <| consts := (c0 :: env.consts) ; tables := env.tables |> c = SOME ci ==>
                      CL_natOpGuard <| consts := (c0 :: env.consts) ; tables := env.tables |> c /\
                      EVERY (CL_natOpPinnedOk <| consts := (c0 :: env.consts) ; tables := env.tables |>)
                        (CL_natOpDeps c) /\
                      (!(rho:num -> 'V) (x:'V) (y:'V).
                         L.Mem x (CL_Semantics_interp L rho (m2 CL_natName phi)) ==>
                         L.Mem y (CL_Semantics_interp L rho (m2 CL_natName phi)) ==>
                         CL_Semantics_DivModClausesV L (\(n:CL_Name). CL_Semantics_interp L rho (m2 n phi))
                           c
                           x
                           y)))))))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  `CL_ConstantInfo_name c0 <> c` by (strip_tac >> gvs []) >>
  `CL_Env_findQ env c = SOME ci` by fs [CL_Env_findQ_cons, dm_env_eta] >>
  qpat_x_assum `CL_Model_DivMod L env m phi`
    (mp_tac o Q.SPEC `c` o REWRITE_RULE [CL_Model_DivMod_def]) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspec_then `ci` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  sg `!n. MEM n (CL_Model_dmValNames c) ==> m2 n phi = m n phi`
  >- (rpt strip_tac >>
      sg `IS_SOME (CL_Env_findQ env n)`
      >- (mp_tac (Q.SPECL [`env`, `c`] CL_Model_dmValNames_stored) >> simp []) >>
      sg `n <> CL_ConstantInfo_name c0` >- (strip_tac >> gvs []) >>
      gvs [CL_Verify_acvalWith_def]) >>
  `m2 CL_natName phi = m CL_natName phi` by
    (first_x_assum irule >> simp [CL_Model_dmValNames_def]) >>
  conj_tac >- (irule CL_Verify_natOpGuard_cons >> simp []) >>
  conj_tac >- (irule CL_Verify_natOpDepsOk_cons >> simp []) >>
  rpt strip_tac >>
  qpat_x_assum `m2 CL_natName phi = m CL_natName phi` (fn hnat =>
    qpat_x_assum `!r a b. _ ==> _ ==> CL_Semantics_DivModClausesV L _ c a b`
      (qspecl_then [`rho`, `x`, `y`] (mp_tac o REWRITE_RULE [GSYM hnat]))) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- first_assum ACCEPT_TAC >> disch_tac >>
  Q.SUBGOAL_THEN
    `CL_Semantics_DivModClausesV L (\n. CL_Semantics_interp L rho (m n phi)) c x y <=>
     CL_Semantics_DivModClausesV L (\n. CL_Semantics_interp L rho (m2 n phi)) c x y`
    (match_mp_tac o fst o EQ_IMP_RULE)
  >- (irule CL_Model_divModClausesV_congr >> simp []) >>
  first_assum ACCEPT_TAC
QED

(* Lean: ConLeche.Model.divMod_cons_fresh  Model_DivMod.lean:203 *)
Theorem CL_Model_divMod_cons_fresh:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(phi:CL_Name -> num).
          CL_Model_DivMod L env m phi ==>
          (!(c0:CL_ConstantInfo) (A:(CL_Name -> num) -> CL_Term_Term).
             CL_Env_findQ env (CL_ConstantInfo_name c0) = NONE ==>
             ~MEM (CL_ConstantInfo_name c0) CL_natDivModNames ==>
             (!(m2:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
                CL_Model_EnvModel L <| consts := (c0 :: env.consts) ; tables := env.tables |> m2 ==>
                m2 = CL_Verify_acvalWith m (CL_ConstantInfo_name c0) A ==>
                CL_Model_DivMod L <| consts := (c0 :: env.consts) ; tables := env.tables |> m2 phi))))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  ONCE_REWRITE_TAC [CL_Model_DivMod_def] >>
  rpt (gen_tac ORELSE disch_tac) >>
  `c <> CL_ConstantInfo_name c0` by (strip_tac >> gvs []) >>
  mp_tac (Q.SPEC `L` CL_Model_divMod_entry_cons) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`env`, `m`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspec_then `phi` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`c0`, `A`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspec_then `m2` mp_tac) >>
  ntac 2 (impl_tac >- first_assum ACCEPT_TAC) >>
  disch_then (qspec_then `c` mp_tac) >>
  ntac 2 (impl_tac >- first_assum ACCEPT_TAC) >>
  disch_then (qspec_then `ci` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then ACCEPT_TAC
QED

(* Lean: ConLeche.Model.eqLaw_cons_fresh  Model_DivMod.lean:224 *)
Theorem CL_Model_eqLaw_cons_fresh:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       CL_Model_EqLaw L env m ==>
       (!(c0:CL_ConstantInfo) (A:(CL_Name -> num) -> CL_Term_Term).
          CL_eqName <> CL_ConstantInfo_name c0 ==>
          (!(m2:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
             CL_Model_EnvModel L <| consts := (c0 :: env.consts) ; tables := env.tables |> m2 ==>
             m2 = CL_Verify_acvalWith m (CL_ConstantInfo_name c0) A ==>
             CL_Model_EqLaw L <| consts := (c0 :: env.consts) ; tables := env.tables |> m2)))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  `CL_ConstantInfo_name c0 <> CL_eqName` by (strip_tac >> gvs []) >>
  qpat_x_assum `m2 = CL_Verify_acvalWith _ _ _` SUBST1_TAC >>
  fs [CL_Model_EqLaw_def, CL_Env_findQ_cons, dm_env_eta, CL_Verify_acvalWith_def]
QED

Theorem dm_eq_pin_is_ind[local]:
  !env m ci. CL_Verify_BasisPinnedTT env m ==>
    CL_Env_findQ env CL_eqName = SOME ci ==>
    ?cv caps. ci = CL_ConstantInfo_indInfo cv caps
Proof
  rw [CL_Verify_BasisPinnedTT_def] >>
  first_x_assum (qspecl_then [`CL_eqName`, `ci`] mp_tac) >>
  simp [CL_reservedBasisNames_def, CL_Verify_PinCopy_def, CL_pinnedInfo_def,
        CL_eqI_def, CL_ConstantInfo_atLps_def] >> metis_tac []
QED

(* Lean: ConLeche.Model.eqLaw_cons_valueKind  Model_DivMod.lean:247 *)
Theorem CL_Model_eqLaw_cons_valueKind:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       CL_Model_EqLaw L env m ==>
       (!(c0:CL_ConstantInfo) (A:(CL_Name -> num) -> CL_Term_Term).
          (!(cv:CL_ConstantVal) (caps:CL_IndCaps). c0 <> CL_ConstantInfo_indInfo cv caps) ==>
          (!(m2:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
             CL_Model_EnvModel L <| consts := (c0 :: env.consts) ; tables := env.tables |> m2 ==>
             m2 = CL_Verify_acvalWith m (CL_ConstantInfo_name c0) A ==>
             CL_Model_EqLaw L <| consts := (c0 :: env.consts) ; tables := env.tables |> m2)))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  Cases_on `CL_eqName = CL_ConstantInfo_name c0`
  >- (`CL_Env_findQ <| consts := c0 :: env.consts; tables := env.tables |> CL_eqName = SOME c0` by
        (qpat_x_assum `CL_eqName = CL_ConstantInfo_name c0`
           (fn hn => simp_tac bool_ss [CL_Env_findQ_cons, GSYM hn])) >>
      `CL_Verify_BasisPinnedTT <| consts := c0 :: env.consts; tables := env.tables |> m2` by
        (qpat_x_assum `CL_Model_EnvModel L _ m2`
           (strip_assume_tac o REWRITE_RULE [CL_Model_EnvModel_def]) >>
         first_assum ACCEPT_TAC) >>
      mp_tac (Q.SPECL [`<| consts := c0 :: env.consts; tables := env.tables |>`, `m2`, `c0`]
        dm_eq_pin_is_ind) >>
      ntac 2 (impl_tac >- first_assum ACCEPT_TAC) >>
      strip_tac >> gvs []) >>
  mp_tac (Q.SPEC `L` CL_Model_eqLaw_cons_fresh) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`env`, `m`] mp_tac) >>
  ntac 2 (impl_tac >- first_assum ACCEPT_TAC) >>
  disch_then (qspecl_then [`c0`, `A`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspec_then `m2` mp_tac) >>
  ntac 2 (impl_tac >- first_assum ACCEPT_TAC) >>
  disch_then ACCEPT_TAC
QED
