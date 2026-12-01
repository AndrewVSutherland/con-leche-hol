Theory CL3_Model_DivModCert_5
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_CoreDefs CLT_Kernel_Basis_Names
  CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Name CLT_Model_Currency
  CLT_Model_Env_EnvModel CLT_Semantics_Interp CLT_Semantics_Sat CLT_Semantics_WellDenoted CLT_SetModel_Ops
  CLT_SetTheory_Core CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_Pt CLT_SetTheory_Derive_TypeU
  CLT_Term_Subst CLT_Term_Syntax CLT_Verify_Denote CLT_Verify_Level CLT_Verify_Shift CLT3_Kernel_Checker
  CLT3_Kernel_Env CLT3_Kernel_NatOpPinSet CLT_SetTheory_Derive_Univ CLT_Verify_InferLeaves CL_T3FEnvOk
  CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CL_Verify_Shift_1 CL_Verify_Denote_Inst_1
  CL_Verify_Denote_Depth_3 CL_Semantics_Interp_1 CL_Semantics_Kit_1 CL_Verify_Denote_1 CLT_Kernel_Level
  CL_Kernel_Expr_2 CL_Kernel_Name_1 CL3_Semantics_DivModEval_1 CL3_Verify_Denote_Install_1
  CL3_Verify_Denote_Install_2 CL3_Verify_Denote_Pinned_1 CL3_Kernel_Checker_1 CL3_Kernel_CheckerBase_1
  CL3_Kernel_TypeChecker_1 CL3_Model_Claims_1 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2
  CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6
  CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_Env_Laws_1 CL3_Model_Tiers_1 CL3_Model_Tiers_2
  CL3_Model_Tiers_3 CL3_Verify_DivModInv_1 CL3_Verify_EnvGuards_1 CL3_Model_DivModCert_1 CL3_Model_DivModCert_2
  CL3_Model_DivModCert_3 CL3_Model_DivModCert_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.denotePLift  Model_DivModCert.lean:453 *)
Theorem CL_Model_denotePLift:
  !(env:CL_Env) (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (psi:CL_Name -> num).
    (!(n:CL_Name) (psi':CL_Name -> num) (k:num). CL_Term_Term_liftN 1 (acval n psi') k = acval n psi') ==>
    (!(d:num) (n:num) (e:CL_Expr) (WW:CL_Term_Term).
       CL_Expr_WScoped d e ==>
       CL_Verify_denote acval env psi d e = SOME WW ==>
       CL_Verify_denote acval env psi (d + n) e = SOME (CL_Term_Term_liftN n WW 0))
Proof
  rpt gen_tac >> strip_tac >> gen_tac >> Induct_on `n`
  >- simp [CL_Term_Term_liftN_zero]
  >> rpt strip_tac
  >> `CL_Expr_WScoped (d + n) e` by
       (irule CL_Expr_WScoped_mono >> qexists_tac `d` >> simp [])
  >> `CL_Verify_denote acval env psi (d + n) e =
      SOME (CL_Term_Term_liftN n WW 0)` by
       (first_x_assum irule >> simp [])
  >> `d + SUC n = (d + n) + 1` by decide_tac
  >> imp_res_tac CL_Verify_denote_weaken_top
  >> fs [CL_Term_Term_liftN_liftN, ADD1, AC ADD_ASSOC ADD_COMM]
QED

(* Lean: ConLeche.Model.ctxOk_pinnedLift  Model_DivModCert.lean:469 *)
Theorem CL_Model_ctxOk_pinnedLift:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(psi:CL_Name -> num) (d:num) (Deltaa:CL_Term_Term list) (e:CL_Expr).
          LENGTH Deltaa = d ==>
          (!(l:num # CL_Expr).
             MEM l (CL_Expr_fvarLeaves e) ==>
             FST l < d /\
             CL_Expr_fvarsBelow (FST l) (SND l) /\
             (?(tya:CL_Term_Term).
                CL_Verify_denote m env psi d (SND l) = SOME tya /\
                tya =
                  CL_Term_Term_liftN (d - FST l)
                    (CL_List_getD Deltaa (d - 1 - FST l) CL_Term_instInhabitedTerm)
                    0 /\
                (!(rho:num -> 'V). CL_Semantics_Sat L Deltaa rho ==> CL_Model_WellDenotedTy L rho tya))) ==>
          CL_Model_CtxOk L env m psi d Deltaa e))
Proof
  rpt gen_tac >> disch_tac >> rpt gen_tac >> disch_tac
  >> rpt gen_tac >> disch_tac >> disch_tac
  >> PURE_REWRITE_TAC [CL_Model_CtxOk_def]
  >> conj_tac >- asm_rewrite_tac []
  >> gen_tac >> disch_tac
  >> qpat_x_assum `!l. MEM l _ ==> _`
       (qspec_then `l` (fn th => first_assum (strip_assume_tac o MATCH_MP th)))
  >> `!i d j:num. i < d ==> d - 1 - i < d /\
                            j + (d - i) = j + (d - 1 - i) + 1` by decide_tac
  >> `d - 1 - FST l < LENGTH Deltaa` by metis_tac []
  >> `oEL (d - 1 - FST l) Deltaa = SOME (EL (d - 1 - FST l) Deltaa)` by
       simp [oEL_THM]
  >> `!rho:num -> 'V. CL_Semantics_shiftE (d - FST l) 0 rho =
                      (\j. rho (j + (d - 1 - FST l) + 1))` by
       (simp [FUN_EQ_THM, CL_Semantics_shiftE_def] >> metis_tac [])
  >> conj_tac >- first_assum ACCEPT_TAC
  >> conj_tac >- first_assum ACCEPT_TAC
  >> qexistsl_tac [`tya`, `EL (d - 1 - FST l) Deltaa`]
  >> asm_simp_tac bool_ss [CL_List_getD_def, CL_Option_getD_def,
                          CL_Semantics_interp_liftN] >> simp []
QED

(* Lean: ConLeche.Model.denote_eqSpine  Model_DivModCert.lean:497 *)
Theorem CL_Model_denote_eqSpine:
  !(env:CL_Env) (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (psi:CL_Name -> num) (c:CL_Name) (value':CL_Expr).
    CL_Verify_EqStored env ==>
    (!(A:CL_Expr) (a:CL_Expr) (b:CL_Expr) (Aa:CL_Term_Term) (aa:CL_Term_Term) (ba:CL_Term_Term) (d:num).
       CL_Verify_denote acval env psi d (CL_Expr_substConst0 c value' A) = SOME Aa ==>
       CL_Verify_denote acval env psi d (CL_Expr_substConst0 c value' a) = SOME aa ==>
       CL_Verify_denote acval env psi d (CL_Expr_substConst0 c value' b) = SOME ba ==>
       CL_Verify_denote acval env psi d
         (CL_Expr_substConst0 c value'
            (CL_Expr_app
               (CL_Expr_app (CL_Expr_app (CL_Expr_const CL_eqName [CL_Level_succ CL_Level_zero]) A) a)
               b)) =
         SOME
           (CL_Term_Term_app
              (CL_Term_Term_app
                 (CL_Term_Term_app
                    (acval CL_eqName
                       (CL_Level_substFn psi [CL_Verify_eqLp env] [CL_Level_succ CL_Level_zero]))
                    Aa)
                 aa)
              ba))
Proof
  rpt strip_tac
  >> qpat_x_assum `CL_Verify_EqStored env` mp_tac
  >> simp [CL_Verify_EqStored_def] >> strip_tac
  >> `CL_Verify_denote acval env psi d
        (CL_Expr_const CL_eqName [CL_Level_succ CL_Level_zero]) =
      SOME (acval CL_eqName
        (CL_Level_substFn psi [CL_Verify_eqLp env] [CL_Level_succ CL_Level_zero]))` by
       (qspecl_then [`env`, `psi`, `acval`, `d`, `CL_eqName`,
                     `[CL_Level_succ CL_Level_zero]`, `ci`]
          mp_tac CL_Verify_denote_const >> simp [])
  >> simp [CL_Expr_substConst0_def, CL_Verify_denote_app]
QED

(* Lean: ConLeche.Model.eqSubst_uN  Model_DivModCert.lean:532 *)
Theorem CL_Model_eqSubst_uN:
  !(env:CL_Env) (psi:CL_Name -> num).
    CL_Level_substFn psi [CL_Verify_eqLp env] [CL_Level_succ CL_Level_zero] (CL_Verify_eqLp env) = 1
Proof
  simp [CL_Level_substFn_def, CL_Level_eval_def]
QED

(* Lean: ConLeche.Model.dmLeaf  Model_DivModCert.lean:539 *)
Definition CL_Model_dmLeaf_def:
  (CL_Model_dmLeaf : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> CL_Name -> ((CL_Name -> num) -> CL_Term_Term) -> (CL_Name -> num) -> CL_Name -> CL_Term_Term)
    (L:'V CL_SetTheory_ops)
    (env:CL_Env)
    (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (c:CL_Name)
    (A:(CL_Name -> num) -> CL_Term_Term)
    (psi:CL_Name -> num)
    (n:CL_Name) =
    CL_Verify_acvalWith m c A n psi
End

(* Lean: ConLeche.Model.dmBinNames  Model_DivModCert.lean:546 *)
Definition CL_Model_dmBinNames_def:
  (CL_Model_dmBinNames : CL_Name -> CL_Name list) (c:CL_Name) =
    FILTER (\(n:CL_Name). n <> CL_natBleName /\ n <> CL_natPredName) (CL_natOpDeps c)
End

(* Lean: ConLeche.Model.dmUnNames  Model_DivModCert.lean:552 *)
Definition CL_Model_dmUnNames_def:
  (CL_Model_dmUnNames : CL_Name -> CL_Name list) (xc:CL_Name) = [CL_natSuccName]
End

(* Lean: ConLeche.Model.dmHeadNames  Model_DivModCert.lean:557 *)
Definition CL_Model_dmHeadNames_def:
  (CL_Model_dmHeadNames : CL_Name -> CL_Name list) (c:CL_Name) =
    CL_natName ::
      CL_boolName ::
        CL_natZeroName ::
          CL_natBleName ::
            CL_boolTrueName :: CL_boolFalseName :: (CL_Model_dmBinNames c ++ CL_Model_dmUnNames c)
End

(* Lean: ConLeche.Model.mem_dmHeadNames  Model_DivModCert.lean:563 *)
Theorem CL_Model_mem_dmHeadNames:
  !(c:CL_Name) (n:CL_Name).
    MEM n (CL_natZeroName :: (CL_Model_dmBinNames c ++ CL_Model_dmUnNames c)) ==>
    MEM n (CL_Model_dmHeadNames c)
Proof
  simp [CL_Model_dmHeadNames_def] >> metis_tac []
QED

(* Lean: ConLeche.Model.dmFvarWScoped  Model_DivModCert.lean:579 *)
Theorem CL_Model_dmFvarWScoped:
  !(d:num) (i:num) (ty:CL_Expr). i < d ==> CL_Expr_WScoped i ty ==> CL_Expr_WScoped d (CL_Expr_fvar i ty)
Proof
  simp [CL_Expr_WScoped_def]
QED

(* Lean: ConLeche.Model.dmNatFrag_syntax  Model_DivModCert.lean:585 *)
Theorem CL_Model_dmNatFrag_syntax:
  !(bins:CL_Name list) (uns:CL_Name list) (e:CL_Expr).
    CL_Model_dmNatFrag bins uns e ==>
    CL_Semantics_dmLeavesOk e /\ CL_Expr_looseBVarsBounded 0 e /\ (!(d:num). 2 <= d ==> CL_Expr_WScoped d e)
Proof
  ho_match_mp_tac CL_Model_dmNatFrag_ind
  >> simp [CL_Model_dmNatFrag_def, CL_Semantics_dmLeavesOk_def,
           CL_Expr_fvarLeaves_def, EVERY_APPEND,
           CL_Expr_looseBVarsBounded_def, CL_Expr_WScoped_def]
  >> rw [] >> fs [] >> TRY decide_tac >> metis_tac []
QED

(* Lean: ConLeche.Model.wscoped_substConst0  Model_DivModCert.lean:638 *)
Theorem CL_Model_wscoped_substConst0:
  !(c:CL_Name) (v:CL_Expr).
    ~CL_Expr_hasFvar v ==>
    (!(e:CL_Expr) (d:num). CL_Expr_WScoped d e ==> CL_Expr_WScoped d (CL_Expr_substConst0 c v e))
Proof
  rpt gen_tac >> strip_tac >> Induct_on `e`
  >> simp [CL_Expr_WScoped_def, CL_Expr_substConst0_def]
  >> rw [CL_Expr_WScoped_def]
  >> metis_tac [CL_Expr_WScoped_of_not_hasFvar]
QED
