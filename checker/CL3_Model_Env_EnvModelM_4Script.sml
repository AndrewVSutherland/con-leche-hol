Theory CL3_Model_Env_EnvModelM_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Term_Syntax CLT_Kernel_Expr CLT_Kernel_Name CLT_Semantics_Interp
  CLT_Kernel_Basis_Names CLT3_Kernel_CoreDefs CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_Verify_Denote
  CL3_Verify_EnvGuards_1 CL3_Kernel_CoreDefs_1 CL3_Semantics_DivModEval_1 CL3_Verify_Denote_Install_1
  CL3_Verify_Denote_Install_2 CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3
  CL3_Model_Env_Laws_1 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.natOpGuardLaw_of  Model_Env_EnvModelM.lean:466 *)
Theorem CL_Model_natOpGuardLaw_of:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       CL_Model_NatOpGuardLaw env)
Proof
  rw [CL_Model_NatOpGuardLaw_def] >>
  Cases_on `CL_Env_findQ env c` >> fs [] >>
  fs [CL_Model_EnvModelM_def] >>
  (qpat_x_assum `!phi. CL_Model_NatOps L env (FST mp) phi`
     (qspec_then `\n:CL_Name. 0` mp_tac) >>
   simp [CL_Model_NatOps_def] >> metis_tac []
   ORELSE
   qpat_x_assum `!phi. CL_Model_DivMod L env (FST mp) phi`
     (qspec_then `\n:CL_Name. 0` mp_tac) >>
   simp [CL_Model_DivMod_def] >> metis_tac [])
QED

(* Lean: ConLeche.Model.natOpDepsOk_install  Model_Env_EnvModelM.lean:474 *)
Theorem CL_Model_natOpDepsOk_install:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(ci:CL_ConstantInfo) (c:CL_Name).
          CL_ConstantInfo_name ci = c ==>
          CL_Env_findQ env c = NONE ==>
          MEM c CL_natOpNames \/ MEM c CL_natDivModNames ==>
          CL_natOpGuard <| consts := (ci :: env.consts) ; tables := env.tables |> c ==>
          CL_natOpStoredOk <| consts := (ci :: env.consts) ; tables := env.tables |> c ==>
          EVERY (CL_natOpPinnedOk <| consts := (ci :: env.consts) ; tables := env.tables |>)
            (CL_natOpDeps c)))
Proof
  rpt gen_tac >> strip_tac >>
  rpt gen_tac >> strip_tac >>
  `CL_Model_NatOpGuardLaw env` by metis_tac [CL_Model_natOpGuardLaw_of] >>
  rpt gen_tac >> rpt disch_tac >>
  qpat_x_assum `CL_ConstantInfo_name ci = c` (SUBST_ALL_TAC o SYM) >>
  REWRITE_TAC [EVERY_MEM] >>
  gen_tac >> disch_tac >> rename1 `CL_natOpPinnedOk _ n` >>
  Cases_on `CL_ConstantInfo_name ci = n` >-
    metis_tac [CL_natOpPinnedOk_of_storedOk] >>
  `IS_SOME (CL_Env_findQ env n)` by
    (`IS_SOME (CL_Env_findQ <|consts := ci::env.consts; tables := env.tables|> n)` by
       metis_tac [CL_natOpGuard_inv] >>
     qpat_x_assum `IS_SOME (CL_Env_findQ _ n)` mp_tac >>
     simp [CL_Env_findQ_def, FIND_thm, ASSUME ``CL_ConstantInfo_name ci <> n``]) >>
  `MEM n CL_natOpNames \/ MEM n CL_natDivModNames` by
    metis_tac [CL_natOpDeps_mem] >>
  fs [CL_Model_NatOpGuardLaw_def, EVERY_MEM] >>
  metis_tac [CL_mem_natOpDeps_self, CL_Verify_natOpPinnedOk_cons]
QED
