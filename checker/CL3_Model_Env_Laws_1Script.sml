Theory CL3_Model_Env_Laws_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Term_Syntax CLT_Kernel_Expr CLT_Kernel_Name CLT_Semantics_Interp CLT_Kernel_Basis_Names
  CLT3_Kernel_CoreDefs CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_Verify_Denote CLT_Kernel_CoreDefs
  CLT_SetTheory_Derive_Univ CLT_SetTheory_Derive_Graphs CLT_Semantics_WellDenoted CLT_SetTheory_Derive_Pt
  CLT3_Kernel_TrustAxioms CLT3_Kernel_StdAxioms CLT_Model_Env_Laws CL_Model_Env_Laws_1 CLT_Kernel_Level
  CLT_Verify_Level CLT_Semantics_Tower_TowerKit CLT_Term_Subst CLT_Kernel_ExprOps CLT_SetModel_Tower
  CLT_Verify_Denote_OpenVars CL3_Verify_EnvGuards_1 CL3_Kernel_CoreDefs_1 CL3_Semantics_DivModEval_1
  CL3_Verify_Denote_Pinned_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.NatOps  Model_Env_Laws.lean:39 *)
Definition CL_Model_NatOps_def:
  (CL_Model_NatOps : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> (CL_Name -> num) -> bool)
    (L:'V CL_SetTheory_ops)
    (env:CL_Env)
    (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (phi:CL_Name -> num) <=>
    !(c:CL_Name).
      MEM c CL_natOpNames ==>
      (!(ci:CL_ConstantInfo).
         CL_Env_findQ env c = SOME ci ==>
         CL_natOpGuard env c /\
         EVERY (CL_natOpPinnedOk env) (CL_natOpDeps c) /\
         (!(eq:CL_Expr # CL_Expr).
            MEM eq (CL_natOpEquations 0 c) ==>
            (?(L1:CL_Term_Term) (R:CL_Term_Term).
               CL_Verify_denote m env phi 2 (FST eq) = SOME L1 /\
               CL_Verify_denote m env phi 2 (SND eq) = SOME R /\
               (!(rho:num -> 'V) (x:'V) (y:'V).
                  L.Mem x (CL_Semantics_interp L rho (m CL_natName phi)) ==>
                  L.Mem y (CL_Semantics_interp L rho (m CL_natName phi)) ==>
                  CL_Semantics_interp L (CL_Semantics_cons y (CL_Semantics_cons x rho)) L1 =
                    CL_Semantics_interp L (CL_Semantics_cons y (CL_Semantics_cons x rho)) R))))
End

(* Lean: ConLeche.Model.DivMod  Model_Env_Laws.lean:77 *)
Definition CL_Model_DivMod_def:
  (CL_Model_DivMod : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> (CL_Name -> num) -> bool)
    (L:'V CL_SetTheory_ops)
    (env:CL_Env)
    (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (phi:CL_Name -> num) <=>
    !(c:CL_Name).
      MEM c CL_natDivModNames ==>
      (!(ci:CL_ConstantInfo).
         CL_Env_findQ env c = SOME ci ==>
         CL_natOpGuard env c /\
         EVERY (CL_natOpPinnedOk env) (CL_natOpDeps c) /\
         (!(rho:num -> 'V) (x:'V) (y:'V).
            L.Mem x (CL_Semantics_interp L rho (m CL_natName phi)) ==>
            L.Mem y (CL_Semantics_interp L rho (m CL_natName phi)) ==>
            CL_Semantics_DivModClausesV L (\(n:CL_Name). CL_Semantics_interp L rho (m n phi)) c x y))
End

(* Lean: ConLeche.Model.EqLaw  Model_Env_Laws.lean:98 *)
Definition CL_Model_EqLaw_def:
  (CL_Model_EqLaw : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> bool)
    (L:'V CL_SetTheory_ops)
    (env:CL_Env)
    (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term) <=>
    !(ci:CL_ConstantInfo) (p:CL_Name).
      CL_Env_findQ env CL_eqName = SOME ci ==>
      (CL_ConstantInfo_toConstantVal ci).levelParams = [p] ==>
      (!(psi:CL_Name -> num).
         (!(rho:num -> 'V) (A:'V) (a:'V) (b:'V).
            L.Mem A (CL_SetTheory_univ L (psi p)) ==>
            L.Mem a A ==>
            L.Mem b A ==>
            CL_SetTheory_app L
              (CL_SetTheory_app L (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_eqName psi)) A) a)
              b =
              CL_SetTheory_eqv L a b) /\
         (!(rho:num -> 'V) (Aa:CL_Term_Term) (la:CL_Term_Term) (ra:CL_Term_Term).
            CL_Semantics_WellDenoted L rho Aa ==>
            CL_Semantics_WellDenoted L rho la ==>
            CL_Semantics_WellDenoted L rho ra ==>
            L.Mem (CL_Semantics_interp L rho Aa) (CL_SetTheory_univ L (psi p)) ==>
            L.Mem (CL_Semantics_interp L rho la) (CL_Semantics_interp L rho Aa) ==>
            L.Mem (CL_Semantics_interp L rho ra) (CL_Semantics_interp L rho Aa) ==>
            CL_Semantics_WellDenoted L rho
              (CL_Term_Term_app (CL_Term_Term_app (CL_Term_Term_app (m CL_eqName psi) Aa) la) ra) /\
            L.Mem
              (CL_Semantics_interp L rho
                 (CL_Term_Term_app (CL_Term_Term_app (CL_Term_Term_app (m CL_eqName psi) Aa) la) ra))
              (CL_SetTheory_univZero L)))
End

(* Lean: ConLeche.Model.EqLaw.at  Model_Env_Laws.lean:129 *)
Theorem CL_Model_EqLaw_at:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       CL_Model_EqLaw L env m ==>
       CL_Verify_EqStored env ==>
       (!(psi:CL_Name -> num).
          (!(rho:num -> 'V) (A:'V) (a:'V) (b:'V).
             L.Mem A (CL_SetTheory_univ L (psi (CL_Verify_eqLp env))) ==>
             L.Mem a A ==>
             L.Mem b A ==>
             CL_SetTheory_app L
               (CL_SetTheory_app L (CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_eqName psi)) A) a)
               b =
               CL_SetTheory_eqv L a b) /\
          (!(rho:num -> 'V) (Aa:CL_Term_Term) (la:CL_Term_Term) (ra:CL_Term_Term).
             CL_Semantics_WellDenoted L rho Aa ==>
             CL_Semantics_WellDenoted L rho la ==>
             CL_Semantics_WellDenoted L rho ra ==>
             L.Mem (CL_Semantics_interp L rho Aa) (CL_SetTheory_univ L (psi (CL_Verify_eqLp env))) ==>
             L.Mem (CL_Semantics_interp L rho la) (CL_Semantics_interp L rho Aa) ==>
             L.Mem (CL_Semantics_interp L rho ra) (CL_Semantics_interp L rho Aa) ==>
             CL_Semantics_WellDenoted L rho
               (CL_Term_Term_app (CL_Term_Term_app (CL_Term_Term_app (m CL_eqName psi) Aa) la) ra) /\
             L.Mem
               (CL_Semantics_interp L rho
                  (CL_Term_Term_app (CL_Term_Term_app (CL_Term_Term_app (m CL_eqName psi) Aa) la) ra))
               (CL_SetTheory_univZero L))))
Proof
  rpt gen_tac >>
  simp [CL_Model_EqLaw_def, CL_Verify_EqStored_def] >> metis_tac []
QED

(* Lean: ConLeche.Model.ReduceOps  Model_Env_Laws.lean:148 *)
Definition CL_Model_ReduceOps_def:
  (CL_Model_ReduceOps : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> bool)
    (L:'V CL_SetTheory_ops)
    (env:CL_Env)
    (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term) <=>
    !(c:CL_Name).
      MEM c CL_reduceOpNames ==>
      (!(cv:CL_ConstantVal).
         CL_Env_findQ env c = SOME (CL_ConstantInfo_axiomInfo cv) ==>
         CL_ConstantVal_matchesPin cv (CL_reduceOpCvA c) ==>
         IS_SOME (CL_Env_findQ env (CL_reduceElemName c)) /\
         (!(psi:CL_Name -> num) (rho:num -> 'V) (x:'V).
            L.Mem x (CL_Semantics_interp L rho (m (CL_reduceElemName c) psi)) ==>
            CL_SetTheory_app L (CL_Semantics_interp L rho (m c psi)) x = x))
End

(* Lean: ConLeche.Model.TeleFit.rest_unique  Model_Env_Laws.lean:217 *)
Theorem CL_Model_TeleFit_rest_unique:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(rho:num -> 'V) (TT:CL_Term_Term) (vs:'V list) (r1:'V) (r2:'V).
       CL_Model_TeleFit L rho TT vs r1 ==> CL_Model_TeleFit L rho TT vs r2 ==> r1 = r2)
Proof
  gen_tac >> disch_tac >>
  qsuff_tac `!rho TT vs r1. CL_Model_TeleFit L rho TT vs r1 ==>
    !r2. CL_Model_TeleFit L rho TT vs r2 ==> r1 = r2`
  >- metis_tac [] >>
  ho_match_mp_tac CL_Model_TeleFit_ind >> conj_tac
  >- simp [Once CL_Model_TeleFit_cases] >>
  rpt strip_tac >>
  qpat_x_assum `CL_Model_TeleFit _ _ _ _ _` mp_tac >>
  simp [Once CL_Model_TeleFit_cases] >> metis_tac []
QED

(* Lean: ConLeche.Model.EtaCoherent.transport  Model_Env_Laws.lean:272 *)
Theorem CL_Model_EtaCoherent_transport:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (env2:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(m2:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
          CL_Model_EnvModel L env2 m2 ==>
          (!(phi:CL_Name -> num) (TT:CL_Name) (CC:CL_Name) (lps:CL_Name list) (us:CL_Level list) (nP:num) (fab:(num -> 'V) -> 'V list -> 'V -> 'V list) (fab2:(num -> 'V) -> 'V list -> 'V -> 'V list).
             CL_Model_EtaCoherent L env m phi TT CC lps us nP fab ==>
             (!(cvC:CL_ConstantVal) (nPc:num) (nFc:num) (iT:CL_Name).
                CL_Env_findQ env2 CC = SOME (CL_ConstantInfo_ctorInfo cvC nPc nFc iT) ==>
                CL_Env_findQ env CC = SOME (CL_ConstantInfo_ctorInfo cvC nPc nFc iT)) ==>
             (!(cvC:CL_ConstantVal) (nPc:num) (nFc:num) (iT:CL_Name) (TCa:CL_Term_Term).
                CL_Env_findQ env CC = SOME (CL_ConstantInfo_ctorInfo cvC nPc nFc iT) ==>
                CL_Verify_denote m env phi 0 (CL_Expr_instantiateLevelParams cvC.levelParams us cvC.type) =
                  SOME TCa ==>
                CL_Verify_denote m2 env2 phi 0 (CL_Expr_instantiateLevelParams cvC.levelParams us cvC.type) =
                  SOME TCa) ==>
             m2 TT (CL_Level_substFn phi lps us) = m TT (CL_Level_substFn phi lps us) ==>
             (!(rho:num -> 'V) (ts:'V list) (x:'V). fab2 rho ts x = fab rho ts x) ==>
             CL_Model_EtaCoherent L env2 m2 phi TT CC lps us nP fab2)))
Proof
  rpt gen_tac >> disch_tac >>
  rw [CL_Model_EtaCoherent_def] >>
  `CL_Env_findQ env CC = SOME (CL_ConstantInfo_ctorInfo cvC nPc nFc iT)` by metis_tac [] >>
  qpat_x_assum `!cv n f i. CL_Env_findQ env CC = SOME _ ==> ?t. _`
    (qspecl_then [`cvC`, `nPc`, `nFc`, `iT`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  qexists_tac `TCa` >> conj_tac >- metis_tac [] >>
  asm_rewrite_tac []
QED

(* Lean: ConLeche.Model.mkPisAV_sort_inj  Model_Env_Laws.lean:315 *)
Theorem CL_Model_mkPisAV_sort_inj:
  !(ab:CL_Term_Term list) (ab':CL_Term_Term list) (n:num) (n':num).
    CL_Semantics_mkPisAV ab (CL_Term_Term_sort n) = CL_Semantics_mkPisAV ab' (CL_Term_Term_sort n') ==>
    ab = ab' /\ n = n'
Proof
  Induct_on `ab` >> Cases_on `ab'` >>
  simp [CL_Semantics_mkPisAV_def] >> metis_tac []
QED

(* Lean: ConLeche.Model.TeleFitPA.rest_unique  Model_Env_Laws.lean:382 *)
Theorem CL_Model_TeleFitPA_rest_unique:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(rho:num -> 'V) (TT:CL_Term_Term) (ass:CL_Term_Term list) (r1:CL_Term_Term) (r2:CL_Term_Term).
       CL_Model_TeleFitPA L rho TT ass r1 ==> CL_Model_TeleFitPA L rho TT ass r2 ==> r1 = r2)
Proof
  gen_tac >> disch_tac >> gen_tac >>
  qsuff_tac `!TT ass r1. CL_Model_TeleFitPA L rho TT ass r1 ==>
    !r2. CL_Model_TeleFitPA L rho TT ass r2 ==> r1 = r2`
  >- metis_tac [] >>
  ho_match_mp_tac CL_Model_TeleFitPA_ind >> conj_tac
  >- simp [Once CL_Model_TeleFitPA_cases] >>
  rpt strip_tac >>
  qpat_x_assum `CL_Model_TeleFitPA _ _ _ _ _` mp_tac >>
  simp [Once CL_Model_TeleFitPA_cases] >> metis_tac []
QED

(* Lean: ConLeche.Model.ctorFamily_congr  Model_Env_Laws.lean:479 *)
Theorem CL_Model_ctorFamily_congr:
  !(f:CL_Name -> CL_ConstantInfo option) (g:CL_Name -> CL_ConstantInfo option) (cvj:CL_ConstantVal).
    (!(TT:CL_Name) (us:CL_Level list).
       CL_Expr_getAppFn (CL_Expr_piResult cvj.type) = CL_Expr_const TT us ==> f TT = g TT) ==>
    CL_Model_ctorTypeFamily f cvj = CL_Model_ctorTypeFamily g cvj
Proof
  rw [CL_Model_ctorTypeFamily_def] >>
  Cases_on `CL_Expr_getAppFn (CL_Expr_piResult cvj.type)` >> gvs [CL_ctorFamily_def] >>
  metis_tac []
QED

(* Lean: ConLeche.Model.FamNZ.congr  Model_Env_Laws.lean:502 *)
Theorem CL_Model_FamNZ_congr:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (acval':CL_Name -> (CL_Name -> num) -> CL_Term_Term) (env:CL_Env) (env':CL_Env) (phi:CL_Name -> num) (cvj:CL_ConstantVal) (cvj':CL_ConstantVal) (us:CL_Level list).
       CL_Model_ctorTypeFamily (CL_Env_findQ env') cvj' = CL_Model_ctorTypeFamily (CL_Env_findQ env) cvj ==>
       (!(cvT:CL_ConstantVal) (caps:CL_IndCaps) (ta:CL_Term_Term).
          CL_Model_ctorTypeFamily (CL_Env_findQ env) cvj = SOME (cvT, caps) ==>
          CL_Verify_denote acval env phi 0 (CL_Expr_instantiateLevelParams cvT.levelParams us cvT.type) =
            SOME ta ==>
          CL_Verify_denote acval' env' phi 0 (CL_Expr_instantiateLevelParams cvT.levelParams us cvT.type) =
            SOME ta) ==>
       CL_Model_FamNZ L acval' env' phi cvj' us ==>
       CL_Model_FamNZ L acval env phi cvj us)
Proof
  rpt gen_tac >> disch_tac >>
  rw [CL_Model_FamNZ_def] >>
  qexistsl_tac [`cvT`, `caps`] >> asm_rewrite_tac [] >> metis_tac []
QED

(* Lean: ConLeche.Model.RuleParamsRead.transport  Model_Env_Laws.lean:682 *)
Theorem CL_Model_RuleParamsRead_transport:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (env':CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(m':CL_Name -> (CL_Name -> num) -> CL_Term_Term).
          CL_Model_EnvModel L env' m' ==>
          (!(phi:CL_Name -> num) (cv:CL_ConstantVal) (cv':CL_ConstantVal) (rP:num) (cnP:num) (us:CL_Level list) (us':CL_Level list) (rl:CL_RecRule) (rl':CL_RecRule) (rho:num -> 'V) (xs:CL_Term_Term list) (ps:CL_Term_Term list).
             (!(lvls:CL_Level list) (pins:CL_Expr list).
                rl.fire = CL_RecRuleFire_nested lvls pins ==>
                (?(lvls':CL_Level list) (pins':CL_Expr list).
                   rl'.fire = CL_RecRuleFire_nested lvls' pins' /\
                   (!(i:num) (vpa:CL_Term_Term).
                      CL_Verify_denote m env phi rP
                        (CL_Verify_openRev 0 rP
                           (CL_Expr_instantiateLevelParams cv.levelParams us
                              (CL_List_getD pins i CL_instInhabitedExpr))) =
                        SOME vpa ==>
                      CL_Verify_denote m' env' phi rP
                        (CL_Verify_openRev 0 rP
                           (CL_Expr_instantiateLevelParams cv'.levelParams us'
                              (CL_List_getD pins' i CL_instInhabitedExpr))) =
                        SOME vpa))) ==>
             ((!(lvls:CL_Level list) (pins:CL_Expr list). rl.fire <> CL_RecRuleFire_nested lvls pins) ==>
              (!(lvls:CL_Level list) (pins:CL_Expr list). rl'.fire <> CL_RecRuleFire_nested lvls pins)) ==>
             CL_Model_RuleParamsRead L env' m' phi cv' rP cnP us' rl' rho xs ps ==>
             CL_Model_RuleParamsRead L env m phi cv rP cnP us rl rho xs ps)))
Proof
  rpt strip_tac >> fs [CL_Model_RuleParamsRead_def] >>
  Cases_on `rl.fire` >> Cases_on `rl'.fire` >> gvs [] >> metis_tac []
QED

(* Lean: ConLeche.Model.RecRuleLevels.of_plain  Model_Env_Laws.lean:724 *)
Theorem CL_Model_RecRuleLevels_of_plain:
  !(env:CL_Env) (rl:CL_RecRule). rl.fire = CL_RecRuleFire_plain ==> CL_Model_RecRuleLevels env rl
Proof
  simp [CL_Model_RecRuleLevels_def, CL_recFireLevelCount_def]
QED

(* Lean: ConLeche.Model.TeleFitPA.peelPis  Model_Env_Laws.lean:925 *)
Theorem CL_Model_TeleFitPA_peelPis:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(rho:num -> 'V) (TT:CL_Term_Term) (rest:CL_Term_Term) (ass:CL_Term_Term list).
       CL_Model_TeleFitPA L rho TT ass rest ==> CL_Term_Term_peelPis TT ass = SOME rest)
Proof
  gen_tac >> disch_tac >> gen_tac >>
  qsuff_tac `!TT ass rest. CL_Model_TeleFitPA L rho TT ass rest ==>
    CL_Term_Term_peelPis TT ass = SOME rest`
  >- metis_tac [] >>
  ho_match_mp_tac CL_Model_TeleFitPA_ind >> simp [CL_Term_Term_peelPis_def]
QED

(* Lean: ConLeche.Model.TowerGuardAt.mono  Model_Env_Laws.lean:1010 *)
Theorem CL_Model_TowerGuardAt_mono:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env1:CL_Env) (env2:CL_Env) (m1:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env1 m1 ==>
       (!(m2:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
          CL_Model_EnvModel L env2 m2 ==>
          (!(phi:CL_Name -> num) (entry:CL_ProjEntry) (us:CL_Level list) (cvC:CL_ConstantVal).
             CL_Env_findQ env2 entry.structName = CL_Env_findQ env1 entry.structName ==>
             (!(cvT:CL_ConstantVal) (caps:CL_IndCaps) (t:CL_Term_Term).
                CL_Env_findQ env1 entry.structName = SOME (CL_ConstantInfo_indInfo cvT caps) ==>
                CL_Verify_denote m1 env1 phi 0 (CL_Expr_instantiateLevelParams cvT.levelParams us cvT.type) =
                  SOME t ==>
                CL_Verify_denote m2 env2 phi 0 (CL_Expr_instantiateLevelParams cvT.levelParams us cvT.type) =
                  SOME t) ==>
             (!(t:CL_Term_Term).
                CL_Verify_denote m1 env1 phi 0 (CL_Expr_instantiateLevelParams cvC.levelParams us cvC.type) =
                  SOME t ==>
                CL_Verify_denote m2 env2 phi 0 (CL_Expr_instantiateLevelParams cvC.levelParams us cvC.type) =
                  SOME t) ==>
             CL_Model_TowerGuardAt L env2 m2 phi entry us cvC ==>
             CL_Model_TowerGuardAt L env1 m1 phi entry us cvC)))
Proof
  rpt strip_tac >>
  `!u. CL_Model_RowsAt L env2 m2 phi entry us cvC u ==>
       CL_Model_RowsAt L env1 m1 phi entry us cvC u` by
    (rw [CL_Model_RowsAt_def] >> metis_tac []) >>
  fs [CL_Model_TowerGuardAt_def] >> metis_tac []
QED
