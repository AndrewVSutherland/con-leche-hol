Theory CL3_Model_NatEqs_9
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Basis_Names CLT_Term_Syntax CLT_Kernel_Expr CLT_Kernel_Name
  CLT_Semantics_Interp CLT3_Kernel_CoreDefs CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_Verify_Denote
  CL3_Verify_EnvGuards_1 CL3_Verify_NatOpFrag_1 CL3_Verify_NatOpFrag_2 CL3_Verify_NatOpFrag_3
  CL3_Verify_Denote_Install_1 CL3_Verify_Denote_Install_2 CL3_Verify_Denote_ConstsBound_1
  CL3_Verify_Denote_ConstsBound_2 CL3_Model_Env_Laws_1 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Kernel_CoreDefs_1 CL3_Model_Install_1
  CL3_Model_Install_2 CL3_Model_Install_3 CL3_Model_Install_4 CL3_Model_Install_5 CL3_Model_Install_6
  CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3 CL3_Model_NatEqs_1 CL3_Model_NatEqs_2
  CL3_Model_NatEqs_3 CL3_Model_NatEqs_4 CL3_Model_NatEqs_5 CL3_Model_NatEqs_6 CL3_Model_NatEqs_7
  CL3_Model_NatEqs_8
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.natOps_entry_cons  Model_NatEqs.lean:868 *)
Theorem CL_Model_natOps_entry_cons:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(phi:CL_Name -> num).
          CL_Model_NatOps L env (FST mp) phi ==>
          (!(c0:CL_ConstantInfo) (A:(CL_Name -> num) -> CL_Term_Term).
             CL_Env_findQ env (CL_ConstantInfo_name c0) = NONE ==>
             (!(m2:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
                CL_Model_EnvModel L <| consts := (c0 :: env.consts) ; tables := env.tables |> m2 ==>
                m2 = CL_Verify_acvalWith (FST mp) (CL_ConstantInfo_name c0) A ==>
                (!(c:CL_Name).
                   MEM c CL_natOpNames ==>
                   c <> CL_ConstantInfo_name c0 ==>
                   (!(ci:CL_ConstantInfo).
                      CL_Env_findQ <| consts := (c0 :: env.consts) ; tables := env.tables |> c = SOME ci ==>
                      CL_natOpGuard <| consts := (c0 :: env.consts) ; tables := env.tables |> c /\
                      EVERY (CL_natOpPinnedOk <| consts := (c0 :: env.consts) ; tables := env.tables |>)
                        (CL_natOpDeps c) /\
                      (!(eq:CL_Expr # CL_Expr).
                         MEM eq (CL_natOpEquations 0 c) ==>
                         (?(L1:CL_Term_Term) (R:CL_Term_Term).
                            CL_Verify_denote m2 <| consts := (c0 :: env.consts) ; tables := env.tables |>
                              phi
                              2
                              (FST eq) =
                              SOME L1 /\
                            CL_Verify_denote m2 <| consts := (c0 :: env.consts) ; tables := env.tables |>
                              phi
                              2
                              (SND eq) =
                              SOME R /\
                            (!(rho:num -> 'V) (x:'V) (y:'V).
                               L.Mem x (CL_Semantics_interp L rho (m2 CL_natName phi)) ==>
                               L.Mem y (CL_Semantics_interp L rho (m2 CL_natName phi)) ==>
                               CL_Semantics_interp L (CL_Semantics_cons y (CL_Semantics_cons x rho)) L1 =
                                 CL_Semantics_interp L (CL_Semantics_cons y (CL_Semantics_cons x rho)) R)))))))))
Proof
  rpt (gen_tac ORELSE disch_then strip_assume_tac)
  >> `CL_Env_findQ env c = SOME ci` by
    (Cases_on `CL_ConstantInfo_name c0 = c` >- metis_tac []
     >> fs [CL_Env_findQ_def, FIND_thm])
  >> qpat_x_assum `CL_Model_NatOps L env (FST mp) phi`
     (qspec_then `c` mp_tac o REWRITE_RULE [CL_Model_NatOps_def])
  >> impl_tac >- first_assum ACCEPT_TAC
  >> disch_then (qspec_then `ci` mp_tac)
  >> impl_tac >- first_assum ACCEPT_TAC
  >> strip_tac
  >> `CL_Verify_storedNoLevels env CL_natName` by
    (mp_tac (Q.SPECL [`env`, `c`] CL_Verify_natOpGuard_stored) >> simp [])
  >> drule CL_Verify_storedNoLevels_exists >> strip_tac
  >> `CL_natName <> CL_ConstantInfo_name c0` by (strip_tac >> gvs [])
  >> conj_tac >- metis_tac [CL_Verify_natOpGuard_cons]
  >> conj_tac >- metis_tac [CL_Verify_natOpDepsOk_cons]
  >> rpt strip_tac
  >> `CL_Verify_natFragOk env c (FST eq) /\ CL_Verify_natFragOk env c (SND eq)` by
    (mp_tac (Q.SPECL [`env`, `c`] CL_Model_natOpEquations_frag_of_guard) >> simp [])
  >> `CL_Verify_ConstsBound env (FST eq) /\ CL_Verify_ConstsBound env (SND eq)` by
    (mp_tac (Q.SPECL [`env`, `c`] CL_Model_constsBound_of_natFragOk) >> simp [])
  >> qpat_x_assum `!eq. MEM eq _ ==> _` (qspec_then `eq` mp_tac)
  >> asm_simp_tac (srw_ss()) [] >> strip_tac
  >> rename1 `CL_Verify_denote (FST mp) env phi 2 (FST eq) = SOME lhs`
  >> rename1 `CL_Verify_denote (FST mp) env phi 2 (SND eq) = SOME rhs`
  >> qexistsl_tac [`lhs`, `rhs`]
  >> qpat_x_assum `m2 = _` SUBST_ALL_TAC
  >> conj_tac >- metis_tac [CL_Model_denote_cons_mono]
  >> conj_tac >- metis_tac [CL_Model_denote_cons_mono]
  >> simp [CL_Verify_acvalWith_ne]
QED

(* Lean: ConLeche.Model.natOps_cons_fresh  Model_NatEqs.lean:925 *)
Theorem CL_Model_natOps_cons_fresh:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(phi:CL_Name -> num).
          CL_Model_NatOps L env (FST mp) phi ==>
          (!(c0:CL_ConstantInfo) (A:(CL_Name -> num) -> CL_Term_Term).
             CL_Env_findQ env (CL_ConstantInfo_name c0) = NONE ==>
             ~MEM (CL_ConstantInfo_name c0) CL_natOpNames ==>
             (!(m2:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
                CL_Model_EnvModel L <| consts := (c0 :: env.consts) ; tables := env.tables |> m2 ==>
                m2 = CL_Verify_acvalWith (FST mp) (CL_ConstantInfo_name c0) A ==>
                CL_Model_NatOps L <| consts := (c0 :: env.consts) ; tables := env.tables |> m2 phi))))
Proof
  rpt (gen_tac ORELSE disch_then strip_assume_tac)
  >> PURE_REWRITE_TAC [CL_Model_NatOps_def]
  >> rpt (gen_tac ORELSE disch_then strip_assume_tac)
  >> `c <> CL_ConstantInfo_name c0` by (strip_tac >> gvs [])
  >> metis_tac [CL_Model_natOps_entry_cons]
QED
