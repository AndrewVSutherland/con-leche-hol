Theory CL3_Model_Inductives_TableInstall_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Basis_Names CLT_Term_Syntax CLT_Kernel_Expr CLT_Kernel_Name
  CLT_Semantics_Interp CLT3_Kernel_CoreDefs CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_Verify_Denote
  CLT_Verify_EnvPreds CLT_Model_Env_Laws CLT_Verify_EnvWF CL_Verify_EnvWF_1 CL3_Verify_EnvGuards_1
  CLT_Verify_Denote_Pinned CL3_Verify_Denote_Install_1
  CL3_Verify_NatOpFrag_1 CL3_Verify_NatOpFrag_2 CL3_Verify_NatOpFrag_3 CL3_Model_NatEqs_1 CL3_Model_NatEqs_2
  CL3_Model_NatEqs_3 CL3_Model_NatEqs_4 CL3_Model_NatEqs_5 CL3_Model_NatEqs_6 CL3_Model_NatEqs_7
  CL3_Model_NatEqs_8 CL3_Model_NatEqs_9 CL3_Model_NatEqs_10 CL3_Model_NatEqs_11 CL3_Model_Install_1
  CL3_Model_Install_2 CL3_Model_Install_3 CL3_Model_Install_4 CL3_Model_Install_5 CL3_Model_Install_6
  CL3_Model_Env_Laws_1 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3
  CL3_Model_Env_EnvModelM_4 CL3_Kernel_CoreDefs_1 CL3_Model_RecRulesCons_1 CL3_Model_RecRulesCons_2
  CL3_Model_RecRulesCons_3 CL3_Model_RecRulesCons_4 CL3_Model_RecRulesCons_5 CL3_Verify_Denote_ConstsBound_1
  CL3_Verify_Denote_ConstsBound_2 CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3
  CL3_Model_Env_CanonCrest_1 CL3_Model_Env_CanonCrest_2 CL3_Model_Inductives_TableInstall_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem tableInstall_natLit:
  !env t. CL_natLitSupported <|consts := env.consts; tables := t :: env.tables|> =
          CL_natLitSupported env
Proof
  simp [CL_natLitSupported_def, CL_Env_findQ_pushTable]
QED

Theorem tableInstall_natGuard:
  !env t c. CL_natOpGuard <|consts := env.consts; tables := t :: env.tables|> c =
            CL_natOpGuard env c
Proof
  simp [CL_natOpGuard_def, tableInstall_natLit, CL_Env_findQ_pushTable]
QED

Theorem tableInstall_natPinned:
  !env t. CL_natOpPinnedOk <|consts := env.consts; tables := t :: env.tables|> =
          CL_natOpPinnedOk env
Proof
  simp [FUN_EQ_THM, CL_natOpPinnedOk_def, CL_natOpTyPinned_def,
        CL_natOpCod_def, CL_Env_findQ_pushTable]
QED

(* Lean: ConLeche.Model.natOps_pushTable  Model_Inductives_TableInstall.lean:53 *)
Theorem CL_Model_natOps_pushTable:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(t:CL_ProjTable).
          CL_Env_findTableQ env t.structName = NONE ==>
          (!(m2:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
             CL_Model_EnvModel L <| consts := env.consts ; tables := (t :: env.tables) |> m2 ==>
             m2 = FST mp ==>
             (!(phi:CL_Name -> num).
                CL_Model_NatOps L <| consts := env.consts ; tables := (t :: env.tables) |> m2 phi))))
Proof
  rpt strip_tac >> gvs [] >>
  `CL_Model_NatOps L env (FST mp) phi` by fs [CL_Model_EnvModelM_def] >>
  qpat_x_assum `CL_Model_NatOps L env _ _`
    (assume_tac o REWRITE_RULE [CL_Model_NatOps_def]) >>
  rw [CL_Model_NatOps_def, CL_Env_findQ_pushTable,
      tableInstall_natGuard, tableInstall_natPinned] >>
  first_x_assum (drule_then (drule_then strip_assume_tac)) >>
  TRY (first_assum ACCEPT_TAC) >>
  `IS_SOME (CL_Env_findQ env CL_natName)` by
    metis_tac [CL_Verify_natOpGuard_stored, CL_Verify_storedNoLevels_exists,
               IS_SOME_EXISTS] >>
  `IS_SOME (CL_Env_findQ env c)` by simp [] >>
  `CL_Verify_ConstsBound env (FST eq) /\ CL_Verify_ConstsBound env (SND eq)` by
    metis_tac [CL_Model_natOpEquations_frag_of_guard, CL_Model_constsBound_of_natFragOk] >>
  qpat_x_assum `!eq. MEM eq (CL_natOpEquations 0 c) ==> _`
    (drule_then strip_assume_tac) >>
  metis_tac [CL_Model_denote_pushTable_mono]
QED

Theorem tableInstall_base:
  !L env m t.
    CL_Model_EnvModel L env m /\
    CL_EnvWF <|consts := env.consts; tables := t :: env.tables|> /\
    CL_TableHead env t ==>
    CL_Model_EnvModel L <|consts := env.consts; tables := t :: env.tables|> m
Proof
  simp [CL_Model_EnvModel_def, CL_Env_findQ_pushTable,
        CL_Verify_BasisPinnedTT_def, CL_Verify_PinLinked_def,
        CL_RecCtorsStored_def] >>
  metis_tac [CL_Verify_ProjOkT_pushTable]
QED

Theorem tableInstall_findProj:
  !env t TT i.
    CL_Env_findProjQ <|consts := env.consts; tables := t :: env.tables|> TT i =
    if t.structName = TT /\ IS_SOME (CL_Env_findQ env TT) then
      (if i < t.numFields then SOME (CL_ProjTable_entry t i) else NONE)
    else CL_Env_findProjQ env TT i
Proof
  rw [CL_Env_findProjQ_def, CL_Env_findTableQ_pushTable] >>
  COND_CASES_TAC >> simp []
QED

(* Lean: ConLeche.Model.declStep_preserves_of_pushTable  Model_Inductives_TableInstall.lean:77 *)
Theorem CL_Model_declStep_preserves_of_pushTable:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(t:CL_ProjTable).
          CL_Env_findTableQ env t.structName = NONE ==>
          CL_EnvWF <| consts := env.consts ; tables := (t :: env.tables) |> ==>
          CL_TableHead env t ==>
          (!(m2:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
             CL_Model_EnvModel L <| consts := env.consts ; tables := (t :: env.tables) |> m2 ==>
             m2 = FST mp ==>
             (!(phi:CL_Name -> num).
                CL_Model_TowerTableLaw L <| consts := env.consts ; tables := (t :: env.tables) |> m2 phi
                  t.structName
                  t)) ==>
          (!(m2:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
             CL_Model_EnvModel L <| consts := env.consts ; tables := (t :: env.tables) |> m2 ==>
             m2 = FST mp ==>
             (!(phi:CL_Name -> num) (i:num).
                i < t.numFields ==>
                CL_Model_TowerEntryLaw L <| consts := env.consts ; tables := (t :: env.tables) |> m2 phi
                  t.structName
                  i
                  (CL_ProjTable_entry t i))) ==>
          (?(mp':(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
             (CL_Model_EnvModel L <| consts := env.consts ; tables := (t :: env.tables) |> (FST mp') /\
              CL_Model_EnvModelM L <| consts := env.consts ; tables := (t :: env.tables) |> (FST mp')
                (SND mp')) /\
             FST mp' = FST mp)))
Proof
  rpt gen_tac >> disch_tac >> rpt gen_tac >> strip_tac >>
  rpt gen_tac >> rpt disch_tac >>
  `CL_Model_EnvModel L <|consts := env.consts; tables := t :: env.tables|> (FST mp)`
    by metis_tac [tableInstall_base] >>
  `!c. MEM c env.consts ==>
       CL_Verify_ConstsBound env (CL_ConstantInfo_toConstantVal c).type /\
       !cv value hint. c = CL_ConstantInfo_defnInfo cv value hint ==>
                       CL_Verify_ConstsBound env value`
    by (`CL_EnvWF env` by fs [CL_Model_EnvModel_def] >>
        drule_then ACCEPT_TAC CL_Verify_envWF_constsBound) >>
  `!psi d e ea. CL_Verify_ConstsBound env e ==>
       CL_Verify_denote (FST mp) env psi d e = SOME ea ==>
       CL_Verify_denote (FST mp) <|consts := env.consts; tables := t :: env.tables|> psi d e = SOME ea`
    by metis_tac [CL_Model_denote_pushTable_mono] >>
  `!c psi ta. MEM c env.consts ==>
       CL_Verify_denote (FST mp) <|consts := env.consts; tables := t :: env.tables|>
         psi 0 (CL_ConstantInfo_toConstantVal c).type = SOME ta ==>
       CL_Verify_denote (FST mp) env psi 0 (CL_ConstantInfo_toConstantVal c).type = SOME ta`
    by (rpt strip_tac >>
        `?ta'. CL_Verify_denote (FST mp) env psi 0 (CL_ConstantInfo_toConstantVal c).type = SOME ta'`
          by fs [CL_Model_EnvModelM_def] >>
        metis_tac [SOME_11]) >>
  `CL_Model_ModelExt L env (FST mp) <|consts := env.consts; tables := t :: env.tables|> (FST mp)`
    by simp [CL_Model_ModelExt_def, CL_Env_findQ_pushTable] >>
  qexists_tac `mp` >> simp [] >>
  simp [CL_Model_EnvModelM_def] >> rpt conj_tac >|
  [ (rpt strip_tac >>
      `?ta. CL_Verify_denote (FST mp) env psi 0 (CL_ConstantInfo_toConstantVal c).type = SOME ta`
        by fs [CL_Model_EnvModelM_def] >>
      metis_tac []),
    (rpt strip_tac >>
      `CL_Verify_denote (FST mp) env psi 0 (CL_ConstantInfo_toConstantVal c).type = SOME ta`
        by metis_tac [] >> fs [CL_Model_EnvModelM_def] >> metis_tac []),
    (rpt strip_tac >>
      `CL_Verify_denote (FST mp) env psi 0 (CL_ConstantInfo_toConstantVal c).type = SOME ta`
        by metis_tac [] >> fs [CL_Model_EnvModelM_def] >> metis_tac []),
    (rw [CL_Model_AcvalDefnInst_def] >>
      `CL_Model_AcvalDefnInst L env (FST mp)` by fs [CL_Model_EnvModelM_def] >>
      fs [CL_Model_AcvalDefnInst_def] >> metis_tac []),
    fs [CL_Model_EnvModelM_def, CL_Model_NatHeads_def, tableInstall_natLit],
    metis_tac [CL_Model_natOps_pushTable],
    fs [CL_Model_EnvModelM_def, CL_Model_DivMod_def, CL_Env_findQ_pushTable,
         tableInstall_natGuard, tableInstall_natPinned],
    fs [CL_Model_EnvModelM_def, CL_Model_EqLaw_def, CL_Env_findQ_pushTable],
    (rw [CL_Model_RecRules_def, CL_Env_findQ_pushTable] >>
      metis_tac [CL_Model_recRuleLaw_ext]),
    fs [CL_Model_EnvModelM_def, CL_Model_ReduceOps_def, CL_Env_findQ_pushTable],
    (simp [CL_Model_TowerOk_def] >> gen_tac >> conj_tac
      >| [ (rpt gen_tac >>
            PURE_REWRITE_TAC [CL_Env_findTableQ_pushTable] >> COND_CASES_TAC >>
            strip_tac >> gvs [] >> metis_tac [CL_Model_towerTableLaw_ext]),
           (rpt gen_tac >>
            PURE_REWRITE_TAC [tableInstall_findProj] >> COND_CASES_TAC >>
            rw [AllCaseEqs()] >> gvs [] >> metis_tac [CL_Model_towerEntryLaw_ext]) ]),
    (drule_then (qspecl_then [ `env`, `mp`] mp_tac) CL_Model_EnvModelM_lfp_ok_transport >>
      simp [] >>
      disch_then (qspecl_then [ `<|consts := env.consts; tables := t :: env.tables|>`,
                                `FST mp`] mp_tac) >>
      simp [CL_Env_findQ_pushTable])]
QED
