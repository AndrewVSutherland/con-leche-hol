Theory CL3_Model_Install_6
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_Kernel_Basis_Names CLT_Kernel_Env CLT_Kernel_Expr
  CLT_Kernel_Name CLT_Model_Env_EnvModel CLT_Semantics_WellDenoted CLT_SetTheory_Core CLT_Term_Syntax
  CLT_Verify_Denote CLT_Verify_Denote_Pinned CLT_Verify_Denote_VClosed CLT_Verify_EnvPreds CLT_Verify_EnvWF
  CLT_Model_Currency CLT_Model_Env_Laws CLT_Semantics_Interp CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM
  CL_T3TeleS CL_T3Triple CL_Kernel_Name_1 CL3_Verify_Denote_ConstsBound_1 CL3_Verify_Denote_ConstsBound_2
  CL3_Verify_Denote_Install_1 CL3_Verify_Denote_Install_2 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2
  CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6
  CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_Env_Laws_1 CL3_Model_Env_CanonCrest_1
  CL3_Model_Env_CanonCrest_2 CL3_Model_Install_1 CL3_Model_Install_2 CL3_Model_Install_3 CL3_Model_Install_4
  CL3_Model_Install_5 CL3_Verify_Extend_Sibs_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem install_cons_core:
  CL_SetTheory L /\ CL_Model_EnvModel L env m /\
  CL_Env_findQ env (CL_ConstantInfo_name c0) = NONE /\
  CL_Model_ConsHead env c0 A /\
  (!psi1 psi2. (!p. MEM p (CL_ConstantInfo_toConstantVal c0).levelParams ==>
                  psi1 p = psi2 p) ==> A psi1 = A psi2) /\
  (!psi rho. CL_Semantics_WellDenoted L rho (A psi)) ==>
  CL_Model_EnvModel L <| consts := c0 :: env.consts; tables := env.tables |>
    (CL_Verify_acvalWith m (CL_ConstantInfo_name c0) A)
Proof
  PURE_REWRITE_TAC [CL_Model_EnvModel_def, CL_Model_ConsHead_def] >> strip_tac >>
  rpt conj_tac
  >- simp []
  >- rw [CL_Verify_acvalWith_def]
  >- (irule CL_Model_basisPinnedTT_consFresh >>
      simp [CL_Verify_acvalWith_ne, CL_Verify_acvalWith_self] >> qexists_tac `m` >> simp [])
  >- metis_tac [CL_Verify_ProjOkT_cons]
  >- (irule CL_RecCtorsStored_cons >> simp [])
  >- (mp_tac (Q.SPECL [`m`, `env`, `c0`, `A`] CL_Verify_acvalWith_params) >> simp [])
  >- (rw [CL_Verify_acvalWith_def])
QED

Theorem install_find_none:
  !xs n. FIND (\x. CL_ConstantInfo_name x = n) xs = NONE ==>
    !c. MEM c xs ==> CL_ConstantInfo_name c <> n
Proof
  Induct >> simp [FIND_thm] >> rw [] >> metis_tac []
QED

Theorem install_defn_name:
  CL_ConstantInfo_name (CL_ConstantInfo_defnInfo cv value hint) = cv.name
Proof
  simp [CL_ConstantInfo_name_def, CL_ConstantInfo_toConstantVal_def]
QED

(* Lean: ConLeche.Model.declStep_preserves_of_cons  Model_Install.lean:351 *)
Theorem CL_Model_declStep_preserves_of_cons:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(c0:CL_ConstantInfo) (A:(CL_Name -> num) -> CL_Term_Term).
          CL_Env_findQ env (CL_ConstantInfo_name c0) = NONE ==>
          CL_Model_ConsHead env c0 A ==>
          (!(psi1:CL_Name -> num) (psi2:CL_Name -> num).
             (!(p:CL_Name). MEM p (CL_ConstantInfo_toConstantVal c0).levelParams ==> psi1 p = psi2 p) ==>
             A psi1 = A psi2) ==>
          (!(psi:CL_Name -> num) (rho:num -> 'V). CL_Semantics_WellDenoted L rho (A psi)) ==>
          (!(psi:CL_Name -> num).
             ?(ta:CL_Term_Term).
               CL_Verify_denote (CL_Verify_acvalWith (FST mp) (CL_ConstantInfo_name c0) A)
                 <| consts := (c0 :: env.consts) ; tables := env.tables |>
                 psi
                 0
                 (CL_ConstantInfo_toConstantVal c0).type =
                 SOME ta) ==>
          (!(psi:CL_Name -> num) (ta:CL_Term_Term).
             CL_Verify_denote (CL_Verify_acvalWith (FST mp) (CL_ConstantInfo_name c0) A)
               <| consts := (c0 :: env.consts) ; tables := env.tables |>
               psi
               0
               (CL_ConstantInfo_toConstantVal c0).type =
               SOME ta ==>
             (!(rho:num -> 'V). CL_Model_WellDenotedTy L rho ta)) ==>
          (!(psi:CL_Name -> num) (ta:CL_Term_Term).
             CL_Verify_denote (CL_Verify_acvalWith (FST mp) (CL_ConstantInfo_name c0) A)
               <| consts := (c0 :: env.consts) ; tables := env.tables |>
               psi
               0
               (CL_ConstantInfo_toConstantVal c0).type =
               SOME ta ==>
             (!(rho:num -> 'V). L.Mem (CL_Semantics_interp L rho (A psi)) (CL_Semantics_interp L rho ta))) ==>
          (!(psi:CL_Name -> num) (cv:CL_ConstantVal) (value:CL_Expr).
             (?(hint:CL_ReducibilityHint). CL_ConstantInfo_defnInfo cv value hint = c0) ==>
             (?(t:CL_Term_Term).
                CL_Verify_denote (CL_Verify_acvalWith (FST mp) (CL_ConstantInfo_name c0) A)
                  <| consts := (c0 :: env.consts) ; tables := env.tables |>
                  psi
                  0
                  value =
                  SOME t /\
                CL_Model_LeafReads L (A psi) t)) ==>
          (!(phi:CL_Name -> num).
             CL_Model_NatHeads L <| consts := (c0 :: env.consts) ; tables := env.tables |>
               (CL_Model_coreCons L env (FST mp) c0 A)
               phi) ==>
          (!(phi:CL_Name -> num).
             CL_Model_NatOps L <| consts := (c0 :: env.consts) ; tables := env.tables |>
               (CL_Model_coreCons L env (FST mp) c0 A)
               phi) ==>
          (!(phi:CL_Name -> num).
             CL_Model_DivMod L <| consts := (c0 :: env.consts) ; tables := env.tables |>
               (CL_Model_coreCons L env (FST mp) c0 A)
               phi) ==>
          CL_Model_EqLaw L <| consts := (c0 :: env.consts) ; tables := env.tables |>
            (CL_Model_coreCons L env (FST mp) c0 A) ==>
          (!(phi:CL_Name -> num).
             CL_Model_RecRules L <| consts := (c0 :: env.consts) ; tables := env.tables |>
               (CL_Model_coreCons L env (FST mp) c0 A)
               phi) ==>
          CL_Model_ReduceOps L <| consts := (c0 :: env.consts) ; tables := env.tables |>
            (CL_Model_coreCons L env (FST mp) c0 A) ==>
          (!(phi:CL_Name -> num).
             CL_Model_TowerOk L <| consts := (c0 :: env.consts) ; tables := env.tables |>
               (CL_Model_coreCons L env (FST mp) c0 A)
               phi) ==>
          (?(mp':(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
             (CL_Model_EnvModel L <| consts := (c0 :: env.consts) ; tables := env.tables |> (FST mp') /\
              CL_Model_EnvModelM L <| consts := (c0 :: env.consts) ; tables := env.tables |> (FST mp')
                (SND mp')) /\
             FST mp' = CL_Verify_acvalWith (FST mp) (CL_ConstantInfo_name c0) A)))
Proof
  rpt strip_tac >>
  qexists_tac `(CL_Verify_acvalWith (FST mp) (CL_ConstantInfo_name c0) A, SND mp)` >>
  simp [] >> conj_tac
  >- (irule install_cons_core >> simp []) >>
  `!c. MEM c env.consts ==>
        CL_Verify_ConstsBound env (CL_ConstantInfo_toConstantVal c).type /\
        (!cv value hint. c = CL_ConstantInfo_defnInfo cv value hint ==>
                         CL_Verify_ConstsBound env value)` by
    (mp_tac (Q.SPEC `env` CL_Verify_envWF_constsBound) >> fs [CL_Model_EnvModel_def] >> metis_tac []) >>
  `!c. MEM c env.consts ==> CL_ConstantInfo_name c <> CL_ConstantInfo_name c0` by
    (mp_tac (Q.SPECL [`env.consts`, `CL_ConstantInfo_name c0`] install_find_none) >> fs [CL_Env_findQ_def]) >>
  mp_tac (Q.SPECL [`env`, `FST (mp : (CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)`, `c0`, `A`] CL_Model_denote_cons_mono) >>
  simp [] >> disch_tac >>
  `!D. MEM D (SND (mp : (CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)) ==>
        CL_Model_LfpClause L (CL_Verify_acvalWith (FST mp) (CL_ConstantInfo_name c0) A) D /\
        CL_Model_LfpStored L <|consts := c0::env.consts; tables := env.tables|> D /\
        CL_Model_LfpReads L (CL_Verify_acvalWith (FST mp) (CL_ConstantInfo_name c0) A)
          <|consts := c0::env.consts; tables := env.tables|> D /\
        CL_Model_LfpCtorReads L (CL_Verify_acvalWith (FST mp) (CL_ConstantInfo_name c0) A)
          <|consts := c0::env.consts; tables := env.tables|> D /\
        CL_Model_LfpCaps L <|consts := c0::env.consts; tables := env.tables|> D` by
    (`CL_Verify_FindPreserved env <|consts := c0::env.consts; tables := env.tables|>` by
       (irule CL_Model_findPreserved_cons >> simp []) >>
     `!n ci. CL_Env_findQ env n = SOME ci ==>
             CL_Verify_acvalWith (FST mp) (CL_ConstantInfo_name c0) A n = FST mp n` by
       (rpt strip_tac >> irule CL_Verify_acvalWith_ne >> CCONTR_TAC >> gvs []) >>
     mp_tac (Q.SPECL [`L`] CL_Model_EnvModelM_lfp_ok_transport) >>
     disch_then (fn th => mp_tac (Q.SPECL [`env`, `mp`] (UNDISCH th))) >>
     disch_then (fn th => mp_tac (Q.SPECL [
       `<|consts := c0::env.consts; tables := env.tables|>`,
       `CL_Verify_acvalWith (FST (mp : (CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)) (CL_ConstantInfo_name c0) A`] (UNDISCH th))) >>
     fs [CL_Verify_FindPreserved_def] >>
     rpt (impl_tac >- (rpt strip_tac >> metis_tac [])) >> simp []) >>
  fs [CL_Model_EnvModelM_def, CL_Model_coreCons_def] >>
  rpt conj_tac
  >- (simp [] >> rpt strip_tac >> metis_tac [])
  >- (simp [] >> rpt strip_tac >> metis_tac [option_CLAUSES])
  >- (simp [] >> rpt strip_tac >>
      fs [CL_Verify_acvalWith_self, CL_Verify_acvalWith_ne] >> metis_tac [option_CLAUSES])
  >- (fs [CL_Model_AcvalDefnInst_def] >> rpt strip_tac >>
      gvs []
      >- (fs [install_defn_name, CL_Verify_acvalWith_self] >> metis_tac []) >>
      `cv.name <> CL_ConstantInfo_name c0` by
        metis_tac [install_defn_name] >>
      simp [CL_Verify_acvalWith_ne] >> metis_tac [])
QED
