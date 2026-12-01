Theory CL3_Model_BasisBlocks_7
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL_SetModel_Ops_2 CLT_Term_Syntax CLT_SetTheory_Derive_Omega CLT_Kernel_Name CLT_SetTheory_Basic
  CLT_Semantics_Interp CLT_SetTheory_Derive_Graphs CLT_Model_Env_Laws CLT_SetModel_Value CLT_Term_Subst
  CLT_SetTheory_Core CLT_SetModel_Ops CL_Verify_Denote_Inst_1 CLT_Verify_EnvPreds CL_SetModel_Ops_3
  CL_SetTheory_Derive_Univ_1 CLT_SetTheory_Derive_Natrec CLT_SetTheory_Derive_Univ CLT_Semantics_WellDenoted
  CL_Semantics_WellDenoted_1 CLT_SetTheory_Derive_TypeU CLT_Kernel_Env CLT_Kernel_Basis_Names CLT_Kernel_Expr
  CLT_Kernel_Basis_Nat CLT_Kernel_Level CLT_Model_Env_EnvModel CLT_Verify_Level CLT_Verify_Denote
  CLT_SetTheory_Derive_Pt CLT_Verify_Denote_OpenVars CLT_Kernel_CoreDefs CLT_Kernel_ExprOps
  CL3_SetModel_Value_1 CL3_SetModel_Value_2 CL3_SetModel_Value_3 CL3_SetModel_Value_4 CL3_SetTheory_Basic_1
  CL3_SetTheory_Derive_Univ_1 CL3_Model_Levels_1 CL3_Model_Levels_2 CL3_Verify_Denote_Install_1
  CL3_Verify_Denote_Install_2 CL3_SetTheory_Derive_TypeU_1 CL3_SetTheory_Derive_TypeU_2 CL3_Verify_EnvWF_1
  CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3 CL3_Semantics_BasisRules_1 CL3_Model_BasisBlocks_1
  CL3_Model_BasisBlocks_2 CL3_Model_BasisBlocks_3 CL3_Model_BasisBlocks_4 CL3_Model_BasisBlocks_5
  CL3_Model_BasisBlocks_6 CL_Semantics_Kit_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem nat_cons_one[local]:
  CL_Semantics_cons x rho 1 = rho 0
Proof
  ONCE_REWRITE_TAC [DECIDE ``1 = SUC 0``] >> simp [CL_Semantics_cons_def]
QED

Theorem nat_fit_cons[local]:
  CL_Model_TeleFitPA L rho (CL_Term_Term_pi D B) (a::xs) r <=>
  L.Mem (CL_Semantics_interp L rho a) (CL_Semantics_interp L rho D) /\
  CL_Model_TeleFitPA L rho (CL_Term_Term_inst B a 0) xs r
Proof
  rw [Once CL_Model_TeleFitPA_cases] >> simp []
QED

(* Lean: ConLeche.Model.natRecTelescope  Model_BasisBlocks.lean:848 *)
Theorem CL_Model_natRecTelescope:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(psi:CL_Name -> num) (rho:num -> 'V) (xs:CL_Term_Term list).
       LENGTH xs = 3 ==>
       (!(tl:CL_Term_Term) (rest:CL_Term_Term).
          CL_Model_TeleFitPA L rho
            (CL_Term_Term_pi (CL_Model_natMotiveTy psi)
               (CL_Term_Term_pi
                  (CL_Term_Term_app (CL_Term_Term_bvar 0) (CL_Term_Term_const CL_Term_BConst_natZero []))
                  (CL_Term_Term_pi CL_Model_natStepTy
                     (CL_Term_Term_pi (CL_Term_Term_const CL_Term_BConst_nat [])
                        (CL_Term_Term_app (CL_Term_Term_bvar 3) (CL_Term_Term_bvar 0))))))
            (xs ++ [tl])
            rest ==>
          (?(M:CL_Term_Term) (z:CL_Term_Term) (s:CL_Term_Term).
             xs = [M; z; s] /\
             L.Mem (CL_Semantics_interp L rho M) (CL_SetModel_natMotiveSpace L (psi CL_uN)) /\
             L.Mem (CL_Semantics_interp L rho z)
               (CL_SetTheory_app L (CL_Semantics_interp L rho M) (CL_SetTheory_natzero L)) /\
             L.Mem (CL_Semantics_interp L rho s) (CL_SetModel_natStepSpace L (CL_Semantics_interp L rho M)) /\
             L.Mem (CL_Semantics_interp L rho tl) (CL_SetTheory_omega L))))
Proof
  rpt strip_tac >>
  Cases_on `xs` >> gvs [] >> Cases_on `t` >> gvs [] >>
  Cases_on `t'` >> gvs [] >> Cases_on `t` >> gvs [] >>
  gvs [nat_fit_cons, CL_Term_Term_inst_def, CL_Term_Term_liftN_zero,
       CL_Model_natMotiveTy_interp, CL_Semantics_interp_def, CL_SetModel_bval_def,
       CL_Model_natStepTy_def, CL_Model_interp_liftN2_inst1, CL_Model_interp_liftN3_inst2,
       CL_Semantics_cons_def, nat_cons_one] >>
  fs [CL_SetModel_natStepSpace_def] >>
  qpat_x_assum `L.Mem (CL_Semantics_interp L rho h'') _` mp_tac >>
  match_mp_tac (METIS_PROVE [] ``a = b ==> L.Mem (v:'V) a ==> L.Mem v b``) >>
  irule CL_SetModel_piV_congr >> simp [] >> rpt strip_tac >>
  irule CL_SetModel_piV_congr >> simp [CL_SetModel_natSuccV_app, nat_cons_one]
QED

(* Lean: ConLeche.Model.natZeroRa_mem  Model_BasisBlocks.lean:888 *)
Theorem CL_Model_natZeroRa_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(psi:CL_Name -> num) (rho:num -> 'V).
       L.Mem (CL_Semantics_interp L rho (CL_Model_natZeroRa psi))
         (CL_SetModel_piV L (CL_SetModel_natMotiveSpace L (psi CL_uN))
            (\(M:'V).
               CL_SetModel_piV L (CL_SetTheory_app L M (CL_SetTheory_natzero L))
                 (\(x:'V).
                    CL_SetModel_piV L (CL_SetModel_natStepSpace L M)
                      (\(x1:'V). CL_SetTheory_app L M (CL_SetTheory_natzero L))))))
Proof
  rw [CL_Model_natZeroRa_interp] >>
  irule CL_SetModel_lamV_mem >> simp [CL_SetModel_IsTy_piV] >> rw [] >>
  irule CL_SetModel_lamV_mem >> simp [CL_SetModel_IsTy_piV] >> rw [] >>
  irule CL_SetModel_lamV_mem >> simp [] >>
  metis_tac [CL_SetTheory_IsTy_of_mem_univ, CL_SetModel_natMotive_apply, CL_SetTheory_natzero_mem]
QED

(* Lean: ConLeche.Model.natSuccRa_mem  Model_BasisBlocks.lean:899 *)
Theorem CL_Model_natSuccRa_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(psi:CL_Name -> num) (rho:num -> 'V).
       L.Mem (CL_Semantics_interp L rho (CL_Model_natSuccRa psi))
         (CL_SetModel_piV L (CL_SetModel_natMotiveSpace L (psi CL_uN))
            (\(M:'V).
               CL_SetModel_piV L (CL_SetTheory_app L M (CL_SetTheory_natzero L))
                 (\(x:'V).
                    CL_SetModel_piV L (CL_SetModel_natStepSpace L M)
                      (\(x1:'V).
                         CL_SetModel_piV L (CL_SetTheory_omega L)
                           (\(n:'V). CL_SetTheory_app L M (CL_SetTheory_natsucc L n)))))))
Proof
  rw [CL_Model_natSuccRa_interp] >>
  irule CL_SetModel_lamV_mem >> simp [CL_SetModel_IsTy_piV] >> rw [] >>
  irule CL_SetModel_lamV_mem >> simp [CL_SetModel_IsTy_piV] >> rw [] >>
  irule CL_SetModel_lamV_mem >> simp [CL_SetModel_IsTy_piV] >> rw [] >>
  irule CL_SetModel_lamV_mem >> simp [] >> conj_tac >> rpt strip_tac
  >~ [`L.Mem (CL_SetTheory_app L _ _) _`]
  >- (drule_all CL_SetModel_natRecV_app >> disch_then (SUBST1_TAC) >>
      irule CL_SetModel_natStep_apply >> simp [] >>
      irule CL_SetModel_natRecV_mem_fibre >> simp []) >>
  irule CL_SetTheory_IsTy_of_mem_univ >> simp [] >>
  qexists_tac `psi CL_uN` >> irule CL_SetModel_natMotive_apply >>
  simp [CL_SetTheory_natsucc_mem]
QED

Theorem nat_wd_app_step[local]:
  !L rho f a D B. CL_SetTheory L ==>
    L.Mem (CL_Semantics_interp L rho f) (CL_SetModel_piV L D B) ==>
    L.Mem (CL_Semantics_interp L rho a) D ==>
    CL_SetTheory_IsTy L D ==>
    CL_Semantics_WellDenoted L rho f ==>
    CL_Semantics_WellDenoted L rho a ==>
    CL_Semantics_WellDenoted L rho (CL_Term_Term_app f a) /\
    L.Mem (CL_Semantics_interp L rho (CL_Term_Term_app f a))
      (B (CL_Semantics_interp L rho a))
Proof
  rw [CL_Semantics_WellDenoted_app, CL_Semantics_interp_def] >>
  metis_tac [CL_SetModel_app_mem_piV, CL_SetModel_appliesTo_of_mem_piV]
QED

fun nat_wd_step pat =
  first_assum (fn st =>
    let val law = MATCH_MP (SPEC_ALL nat_wd_app_step) st in
      qpat_x_assum pat (fn hf => drule (MATCH_MP law hf) >>
        simp [CL_SetModel_IsTy_piV, CL_SetTheory_IsTy_omega] >> strip_tac)
    end);

(* Lean: ConLeche.Model.natZeroRa_transport  Model_BasisBlocks.lean:917 *)
Theorem CL_Model_natZeroRa_transport:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(psi:CL_Name -> num) (rho:num -> 'V) (M:CL_Term_Term) (z:CL_Term_Term) (s:CL_Term_Term).
       L.Mem (CL_Semantics_interp L rho M) (CL_SetModel_natMotiveSpace L (psi CL_uN)) ==>
       L.Mem (CL_Semantics_interp L rho z)
         (CL_SetTheory_app L (CL_Semantics_interp L rho M) (CL_SetTheory_natzero L)) ==>
       L.Mem (CL_Semantics_interp L rho s) (CL_SetModel_natStepSpace L (CL_Semantics_interp L rho M)) ==>
       CL_Semantics_WellDenoted L rho M ==>
       CL_Semantics_WellDenoted L rho z ==>
       CL_Semantics_WellDenoted L rho s ==>
       CL_Semantics_WellDenoted L rho
         (CL_Term_Term_app (CL_Term_Term_app (CL_Term_Term_app (CL_Model_natZeroRa psi) M) z) s))
Proof
  rw [] >>
  `CL_SetTheory_IsTy L (CL_SetTheory_app L (CL_Semantics_interp L rho M) (CL_SetTheory_natzero L))` by
    metis_tac [CL_SetTheory_IsTy_of_mem_univ, CL_SetModel_natMotive_apply, CL_SetTheory_natzero_mem] >>
  `CL_SetTheory_IsTy L (CL_SetModel_natMotiveSpace L (psi CL_uN))` by
    simp [CL_SetModel_natMotiveSpace_def, CL_SetModel_IsTy_piV] >>
  `CL_SetTheory_IsTy L (CL_SetModel_natStepSpace L (CL_Semantics_interp L rho M))` by
    simp [CL_SetModel_natStepSpace_def, CL_SetModel_IsTy_piV] >>
  drule CL_Model_natZeroRa_mem >> disch_then (qspecl_then [`psi`, `rho`] assume_tac) >>
  `CL_Semantics_WellDenoted L rho (CL_Model_natZeroRa psi)` by simp [CL_Model_natZeroRa_wellDenoted] >>
  nat_wd_step `L.Mem (CL_Semantics_interp L rho (CL_Model_natZeroRa psi)) (CL_SetModel_piV L _ _)` >>
  nat_wd_step `L.Mem (CL_Semantics_interp L rho (CL_Term_Term_app (CL_Model_natZeroRa psi) M)) (CL_SetModel_piV L _ _)` >>
  nat_wd_step `L.Mem (CL_Semantics_interp L rho (CL_Term_Term_app (CL_Term_Term_app (CL_Model_natZeroRa psi) M) z)) (CL_SetModel_piV L _ _)` >> simp []
QED

(* Lean: ConLeche.Model.natSuccRa_transport  Model_BasisBlocks.lean:939 *)
Theorem CL_Model_natSuccRa_transport:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(psi:CL_Name -> num) (rho:num -> 'V) (M:CL_Term_Term) (z:CL_Term_Term) (s:CL_Term_Term) (n:CL_Term_Term).
       L.Mem (CL_Semantics_interp L rho M) (CL_SetModel_natMotiveSpace L (psi CL_uN)) ==>
       L.Mem (CL_Semantics_interp L rho z)
         (CL_SetTheory_app L (CL_Semantics_interp L rho M) (CL_SetTheory_natzero L)) ==>
       L.Mem (CL_Semantics_interp L rho s) (CL_SetModel_natStepSpace L (CL_Semantics_interp L rho M)) ==>
       L.Mem (CL_Semantics_interp L rho n) (CL_SetTheory_omega L) ==>
       CL_Semantics_WellDenoted L rho M ==>
       CL_Semantics_WellDenoted L rho z ==>
       CL_Semantics_WellDenoted L rho s ==>
       CL_Semantics_WellDenoted L rho n ==>
       CL_Semantics_WellDenoted L rho
         (CL_Term_Term_app
            (CL_Term_Term_app (CL_Term_Term_app (CL_Term_Term_app (CL_Model_natSuccRa psi) M) z) s)
            n))
Proof
  rw [] >>
  `CL_SetTheory_IsTy L (CL_SetTheory_app L (CL_Semantics_interp L rho M) (CL_SetTheory_natzero L))` by
    metis_tac [CL_SetTheory_IsTy_of_mem_univ, CL_SetModel_natMotive_apply, CL_SetTheory_natzero_mem] >>
  `CL_SetTheory_IsTy L (CL_SetModel_natMotiveSpace L (psi CL_uN))` by
    simp [CL_SetModel_natMotiveSpace_def, CL_SetModel_IsTy_piV] >>
  `CL_SetTheory_IsTy L (CL_SetModel_natStepSpace L (CL_Semantics_interp L rho M))` by
    simp [CL_SetModel_natStepSpace_def, CL_SetModel_IsTy_piV] >>
  drule CL_Model_natSuccRa_mem >> disch_then (qspecl_then [`psi`, `rho`] assume_tac) >>
  `CL_Semantics_WellDenoted L rho (CL_Model_natSuccRa psi)` by simp [CL_Model_natSuccRa_wellDenoted] >>
  nat_wd_step `L.Mem (CL_Semantics_interp L rho (CL_Model_natSuccRa psi)) (CL_SetModel_piV L _ _)` >>
  nat_wd_step `L.Mem (CL_Semantics_interp L rho (CL_Term_Term_app (CL_Model_natSuccRa psi) M)) (CL_SetModel_piV L _ _)` >>
  nat_wd_step `L.Mem (CL_Semantics_interp L rho (CL_Term_Term_app (CL_Term_Term_app (CL_Model_natSuccRa psi) M) z)) (CL_SetModel_piV L _ _)` >>
  nat_wd_step `L.Mem (CL_Semantics_interp L rho (CL_Term_Term_app (CL_Term_Term_app (CL_Term_Term_app (CL_Model_natSuccRa psi) M) z) s)) (CL_SetModel_piV L _ _)` >> simp []
QED

(* Lean: ConLeche.Model.natRecTyRead  Model_BasisBlocks.lean:963 *)
Theorem CL_Model_natRecTyRead:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(A:(CL_Name -> num) -> CL_Term_Term) (m2:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
          CL_Model_EnvModel L <| consts := (CL_natRecA :: env.consts) ; tables := env.tables |> m2 ==>
          CL_Env_findQ env CL_natName = SOME CL_natI ==>
          CL_Env_findQ env CL_natZeroName = SOME CL_natZeroA ==>
          CL_Env_findQ env CL_natSuccName = SOME CL_natSuccA ==>
          m2 = CL_Verify_acvalWith m (CL_ConstantInfo_name CL_natRecA) A ==>
          (!(phi:CL_Name -> num) (us:CL_Level list) (psi:CL_Name -> num).
             psi = CL_Level_substFn phi (CL_ConstantInfo_toConstantVal CL_natRecA).levelParams us ==>
             CL_Verify_denote m2 <| consts := (CL_natRecA :: env.consts) ; tables := env.tables |> phi 0
               (CL_Expr_instantiateLevelParams (CL_ConstantInfo_toConstantVal CL_natRecA).levelParams us
                  (CL_ConstantInfo_toConstantVal CL_natRecA).type) =
               SOME
                 (CL_Term_Term_pi (CL_Model_natMotiveTy psi)
                    (CL_Term_Term_pi
                       (CL_Term_Term_app (CL_Term_Term_bvar 0) (CL_Term_Term_const CL_Term_BConst_natZero []))
                       (CL_Term_Term_pi CL_Model_natStepTy
                          (CL_Term_Term_pi (CL_Term_Term_const CL_Term_BConst_nat [])
                             (CL_Term_Term_app (CL_Term_Term_bvar 3) (CL_Term_Term_bvar 0)))))))))
Proof
  rpt strip_tac >>
  `CL_Model_AcvalParamsAt <| consts := CL_natRecA::env.consts; tables := env.tables |> m2` by
    fs [CL_Model_EnvModel_def, CL_Model_AcvalParamsAt_def] >>
  drule CL_Model_denote_instLevels >> disch_then (fn th => simp [th]) >>
  gvs [CL_Model_natMotiveTy_def, CL_Model_natStepTy_def] >>
  metis_tac [CL_Model_denote_natRecA_type]
QED

(* Lean: ConLeche.Model.natRecMajor_ne_pt  Model_BasisBlocks.lean:984 *)
Theorem CL_Model_natRecMajor_ne_pt:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(A:(CL_Name -> num) -> CL_Term_Term) (m2:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
          CL_Model_EnvModel L <| consts := (CL_natRecA :: env.consts) ; tables := env.tables |> m2 ==>
          CL_Env_findQ env CL_natName = SOME CL_natI ==>
          CL_Env_findQ env CL_natZeroName = SOME CL_natZeroA ==>
          CL_Env_findQ env CL_natSuccName = SOME CL_natSuccA ==>
          m2 = CL_Verify_acvalWith m (CL_ConstantInfo_name CL_natRecA) A ==>
          (!(phi:CL_Name -> num) (us:CL_Level list) (TVa:CL_Term_Term).
             CL_Verify_denote m2 <| consts := (CL_natRecA :: env.consts) ; tables := env.tables |> phi 0
               (CL_Expr_instantiateLevelParams (CL_ConstantInfo_toConstantVal CL_natRecA).levelParams us
                  (CL_ConstantInfo_toConstantVal CL_natRecA).type) =
               SOME TVa ==>
             (!(rho:num -> 'V) (xs:CL_Term_Term list) (a:CL_Term_Term) (restR:CL_Term_Term).
                LENGTH xs = 3 ==>
                CL_Model_TeleFitPA L rho TVa (xs ++ [a]) restR ==>
                CL_Semantics_interp L rho a <> CL_SetTheory_pt L))))
Proof
  rpt strip_tac >>
  mp_tac (Q.SPEC `L` CL_Model_natRecTyRead) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`env`, `m`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`A`, `m2`] mp_tac) >>
  rpt (impl_tac >- first_assum ACCEPT_TAC) >>
  disch_then (qspecl_then [`phi`, `us`,
    `CL_Level_substFn phi (CL_ConstantInfo_toConstantVal CL_natRecA).levelParams us`] mp_tac) >>
  simp [] >> strip_tac >> gvs [] >>
  drule_all CL_Model_natRecTelescope >> strip_tac >>
  metis_tac [CL_SetTheory_pt_not_mem_omega]
QED

Theorem nat_levels_nil[local]:
  CL_Level_substFn phi [] us = phi
Proof
  Cases_on `us` >> simp [FUN_EQ_THM, CL_Level_substFn_def]
QED

(* Lean: ConLeche.Model.natRecExtra  Model_BasisBlocks.lean:1006 *)
Theorem CL_Model_natRecExtra:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(A:(CL_Name -> num) -> CL_Term_Term) (m2:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
          CL_Model_EnvModel L <| consts := (CL_natRecA :: env.consts) ; tables := env.tables |> m2 ==>
          CL_Env_findQ env CL_natName = SOME CL_natI ==>
          CL_Env_findQ env CL_natZeroName = SOME CL_natZeroA ==>
          CL_Env_findQ env CL_natSuccName = SOME CL_natSuccA ==>
          m2 = CL_Verify_acvalWith m (CL_ConstantInfo_name CL_natRecA) A ==>
          (!(phi:CL_Name -> num) (rl:CL_RecRule).
             (!(cvj:CL_ConstantVal) (cnP:num) (cnF:num) (iT:CL_Name).
                CL_Env_findQ <| consts := (CL_natRecA :: env.consts) ; tables := env.tables |> rl.ctor =
                  SOME (CL_ConstantInfo_ctorInfo cvj cnP cnF iT) ==>
                IS_SOME (CL_Expr_stripPis (cnP + rl.nfields) cvj.type)) ==>
             (!(cvj:CL_ConstantVal) (cnP:num) (cnF:num) (iT:CL_Name).
                CL_Env_findQ <| consts := (CL_natRecA :: env.consts) ; tables := env.tables |> rl.ctor =
                  SOME (CL_ConstantInfo_ctorInfo cvj cnP cnF iT) ==>
                cvj.levelParams = []) ==>
             CL_Model_RecRuleExtra L <| consts := (CL_natRecA :: env.consts) ; tables := env.tables |> m2
               phi
               (CL_ConstantInfo_name CL_natRecA)
               (CL_ConstantInfo_toConstantVal CL_natRecA)
               3
               3
               F
               rl)))
Proof
  rpt strip_tac >>
  mp_tac (Q.SPEC `L` CL_Model_natRecMajor_ne_pt) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`env`, `m`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`A`, `m2`] mp_tac) >>
  rpt (impl_tac >- first_assum ACCEPT_TAC) >>
  disch_then (qspec_then `phi` assume_tac) >>
  rw [CL_Model_RecRuleExtra_def, nat_levels_nil] >>
  TRY (qexistsl_tac [`ys`, `restC`] >> simp [] >> NO_TAC) >>
  TRY (simp [CL_Model_IotaIndexPin_def] >> qexistsl_tac [`restC`, `[]`] >>
       simp [CL_Term_Term_mkAppN_def] >> NO_TAC) >>
  metis_tac []
QED

(* Lean: ConLeche.Model.natRecZeroExtra  Model_BasisBlocks.lean:1041 *)
Theorem CL_Model_natRecZeroExtra:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(A:(CL_Name -> num) -> CL_Term_Term) (m2:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
          CL_Model_EnvModel L <| consts := (CL_natRecA :: env.consts) ; tables := env.tables |> m2 ==>
          CL_Env_findQ env CL_natName = SOME CL_natI ==>
          CL_Env_findQ env CL_natZeroName = SOME CL_natZeroA ==>
          CL_Env_findQ env CL_natSuccName = SOME CL_natSuccA ==>
          m2 = CL_Verify_acvalWith m (CL_ConstantInfo_name CL_natRecA) A ==>
          (!(phi:CL_Name -> num).
             CL_Model_RecRuleExtra L <| consts := (CL_natRecA :: env.consts) ; tables := env.tables |> m2
               phi
               (CL_ConstantInfo_name CL_natRecA)
               (CL_ConstantInfo_toConstantVal CL_natRecA)
               3
               3
               F
               CL_Semantics_natRecZeroRule)))
Proof
  rpt strip_tac >>
  `CL_ConstantInfo_name CL_natRecA <> CL_natZeroName` by EVAL_TAC >>
  `CL_Env_findQ <| consts := CL_natRecA::env.consts; tables := env.tables |> CL_Semantics_natRecZeroRule.ctor = SOME CL_natZeroA` by
    gvs [CL_Semantics_natRecZeroRule_def, CL_Env_findQ_def, FIND_thm] >>
  `!cvj cnP cnF iT.
     CL_Env_findQ <| consts := CL_natRecA::env.consts; tables := env.tables |> CL_Semantics_natRecZeroRule.ctor =
     SOME (CL_ConstantInfo_ctorInfo cvj cnP cnF iT) ==>
     IS_SOME (CL_Expr_stripPis (cnP + CL_Semantics_natRecZeroRule.nfields) cvj.type) /\
     cvj.levelParams = []` by
    (rw [] >> gvs [CL_natZeroA_def, CL_Semantics_natRecZeroRule_def, CL_Expr_stripPis_def]) >>
  metis_tac [CL_Model_natRecExtra]
QED
