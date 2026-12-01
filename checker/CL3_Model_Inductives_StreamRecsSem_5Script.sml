Theory CL3_Model_Inductives_StreamRecsSem_5
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CL_Verify_InstLevels_1 CLT_Kernel_Name CLT_Kernel_Level CLT_Kernel_ExprOps CLT_Kernel_Inductives_IotaEq
  CLT_Model_Env_Laws CLT_Kernel_Env CLT_Term_Syntax CLT_Verify_Denote_OpenVars CLT_Semantics_Interp
  CLT_SetTheory_Derive_Univ CLT_Semantics_WellDenoted CLT_Kernel_CoreDefs CLT_SetTheory_Core
  CLT_Model_Env_EnvModel CLT_Verify_Level CLT_Verify_Denote CL3_Verify_InstLevels_1 CL3_Model_Env_Laws_1
  CL3_Model_Inductives_StreamRecsSem_1 CL3_Model_Inductives_StreamRecsSem_2
  CL3_Model_Inductives_StreamRecsSem_3 CL3_Model_Inductives_StreamRecsSem_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem stored_piResult_inst[local]:
  !ks us e. CL_Expr_piResult (CL_Expr_instantiateLevelParams ks us e) =
            CL_Expr_instantiateLevelParams ks us (CL_Expr_piResult e)
Proof
  gen_tac >> gen_tac >> Induct >>
  simp [CL_Expr_piResult_def, CL_Expr_instantiateLevelParams_def]
QED

(* Lean: ConLeche.Model.motiveLevel?_instantiateLevelParams  Model_Inductives_StreamRecsSem.lean:538 *)
Theorem CL_Model_motiveLevelQ_instantiateLevelParams:
  !(ks:CL_Name list) (us:CL_Level list) (pre:CL_Expr list) (nIdx:num) (body:CL_Expr) (u:CL_Level).
    CL_motiveLevelQ (MAP (\(x:CL_Expr). CL_Expr_instantiateLevelParams ks us x) pre) nIdx
      (CL_Expr_instantiateLevelParams ks us body) =
      SOME u ==>
    (?(u0:CL_Level). CL_motiveLevelQ pre nIdx body = SOME u0 /\ u = CL_Level_subst ks us u0)
Proof
  rpt gen_tac >>
  simp [CL_motiveLevelQ_def, CL_Expr_getAppFn_instantiateLevelParams] >>
  Cases_on `CL_Expr_getAppFn body` >>
  simp [CL_Expr_instantiateLevelParams_def] >>
  rename1 `nIdx + 1 <= k` >>
  Cases_on `nIdx + 1 <= k /\ k < nIdx + 1 + LENGTH pre` >> simp [] >>
  `LENGTH pre - 1 - (k - (nIdx + 1)) < LENGTH pre` by decide_tac >>
  simp [CL_List_getD_def, oEL_THM, EL_MAP, CL_Option_getD_def,
        stored_piResult_inst] >>
  Cases_on `CL_Expr_piResult (EL (nIdx + LENGTH pre - k) pre)` >>
  simp [CL_Expr_instantiateLevelParams_def] >> metis_tac []
QED

Theorem stored_rec_helpers[local]:
  !(rl:CL_RecRule) e cnP ks us js args rP.
    CL_recFireLevelCount (<| ctor := rl.ctor; nfields := rl.nfields; fire := rl.fire; rhs := e |> : CL_RecRule) js = CL_recFireLevelCount rl js /\
    CL_recFireComparands (<| ctor := rl.ctor; nfields := rl.nfields; fire := rl.fire; rhs := e |> : CL_RecRule) cnP ks us js args rP =
      CL_recFireComparands rl cnP ks us js args rP
Proof
  simp [CL_recFireLevelCount_def, CL_recFireComparands_def]
QED

Theorem stored_read[local]:
  (!psi d x. CL_Verify_denote m envS psi d x = CL_Verify_denote m envG psi d x) ==>
  (CL_Model_RuleParamsRead L envS m phi (<| name := (cv:CL_ConstantVal).name; levelParams := cv.levelParams; type := TT |> : CL_ConstantVal) rP cnP us
      (<| ctor := (rl:CL_RecRule).ctor; nfields := rl.nfields; fire := rl.fire; rhs := e |> : CL_RecRule) rho xs ps <=>
   CL_Model_RuleParamsRead L envG m phi cv rP cnP us rl rho xs ps)
Proof
  strip_tac >> simp [CL_Model_RuleParamsRead_def] >> Cases_on `rl.fire` >> simp []
QED

(* Lean: ConLeche.Model.recRuleFit_stored  Model_Inductives_StreamRecsSem.lean:567 *)
Theorem CL_Model_recRuleFit_stored:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envG:CL_Env) (envS:CL_Env) (mG:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L envG mG ==>
       (!(mS:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
          CL_Model_EnvModel L envS mS ==>
          mS = mG ==>
          (!(psi:CL_Name -> num) (d:num) (e:CL_Expr).
             CL_Verify_denote mG envS psi d e = CL_Verify_denote mG envG psi d e) ==>
          (!(c:CL_Name) (cvj:CL_ConstantVal) (cnP:num) (cnF:num) (iT:CL_Name).
             CL_Env_findQ envS c = SOME (CL_ConstantInfo_ctorInfo cvj cnP cnF iT) ==>
             CL_Env_findQ envG c = SOME (CL_ConstantInfo_ctorInfo cvj cnP cnF iT)) ==>
          (!(phi:CL_Name -> num) (cvG:CL_ConstantVal) (TT:CL_Expr) (mI:num) (rP:num) (rlG:CL_RecRule) (e:CL_Expr).
             rP <= mI ==>
             (!(us:CL_Level list).
                LENGTH us = LENGTH cvG.levelParams ==>
                (!(TS:CL_Term_Term).
                   CL_Verify_denote mG envG phi 0 (CL_Expr_instantiateLevelParams cvG.levelParams us TT) =
                     SOME TS ==>
                   (?(TG:CL_Term_Term).
                      CL_Verify_denote mG envG phi 0
                        (CL_Expr_instantiateLevelParams cvG.levelParams us cvG.type) =
                        SOME TG /\
                      (!(rho:num -> 'V) (xs:CL_Term_Term list) (rest:CL_Term_Term).
                         LENGTH xs <= mI + 1 ==>
                         CL_Model_TeleFitPA L rho TS xs rest ==>
                         (?(rest':CL_Term_Term). CL_Model_TeleFitPA L rho TG xs rest')) /\
                      (!(rho:num -> 'V) (xs:CL_Term_Term list) (rest:CL_Term_Term).
                         LENGTH xs <= mI + 1 ==>
                         CL_Model_TeleFitPA L rho TG xs rest ==>
                         (?(rest':CL_Term_Term). CL_Model_TeleFitPA L rho TS xs rest')) /\
                      (!(rho:num -> 'V) (ws:CL_Term_Term list) (restS:CL_Term_Term) (restG:CL_Term_Term).
                         LENGTH ws = mI + 1 ==>
                         CL_Model_TeleFitPA L rho TS ws restS ==>
                         CL_Model_TeleFitPA L rho TG ws restG ==>
                         (!(pre:CL_Expr list) (idx:CL_Expr list) (rest:CL_Expr) (body:CL_Expr) (u:CL_Level).
                            CL_Expr_stripPis rP (CL_Expr_instantiateLevelParams cvG.levelParams us cvG.type) =
                              SOME (pre, rest) ==>
                            CL_Expr_stripPis (mI - rP + 1) rest = SOME (idx, body) ==>
                            CL_motiveLevelQ pre (mI - rP) body = SOME u ==>
                            L.Mem (CL_Semantics_interp L rho restG)
                              (CL_SetTheory_univ L (CL_Level_eval phi u))) ==>
                         (!(pre:CL_Expr list) (idx:CL_Expr list) (rest:CL_Expr) (body:CL_Expr) (u:CL_Level).
                            CL_Expr_stripPis rP (CL_Expr_instantiateLevelParams cvG.levelParams us TT) =
                              SOME (pre, rest) ==>
                            CL_Expr_stripPis (mI - rP + 1) rest = SOME (idx, body) ==>
                            CL_motiveLevelQ pre (mI - rP) body = SOME u ==>
                            L.Mem (CL_Semantics_interp L rho restS)
                              (CL_SetTheory_univ L (CL_Level_eval phi u))))))) ==>
             CL_Model_RecRuleFit L envG mG phi cvG mI rP rlG ==>
             CL_Model_RecRuleFit L envS mS phi
               (<| name := cvG.name ; levelParams := cvG.levelParams ; type := TT |> : CL_ConstantVal)
               mI
               rP
               (<| ctor := rlG.ctor ; nfields := rlG.nfields ; fire := rlG.fire ; rhs := e |> : CL_RecRule))))
Proof
  rpt (gen_tac ORELSE disch_tac) >> qpat_x_assum `mS = mG` SUBST_ALL_TAC >>
  qpat_x_assum `CL_Model_RecRuleFit L envG _ _ _ _ _ _` mp_tac >>
  simp [CL_Model_RecRuleFit_def, CL_Model_RecRuleLevels_def, stored_rec_helpers] >>
  strip_tac >> conj_tac
  >- metis_tac [] >>
  rpt (gen_tac ORELSE disch_tac) >>
  qpat_x_assum `!psi d x. CL_Verify_denote _ envS psi d x = _` (fn th =>
    RULE_ASSUM_TAC (REWRITE_RULE [th, MATCH_MP stored_read th])) >>
  rename1 `CL_Model_TeleFitPA L rho TS xs mid` >>
  rename1 `CL_Model_RuleParamsRead L envG mG phi cvG rP cnP us rlG rho xs ps` >>
  qpat_x_assum `!us. LENGTH us = LENGTH cvG.levelParams ==> !TS. _ ==>
                      ?TG. _ /\ _` (qspecl_then [`us`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspec_then `TS` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qx_choose_then `TG` strip_assume_tac) >>
  `?midG. CL_Model_TeleFitPA L rho TG xs midG` by
    (qpat_x_assum `!rho xs rest. _ ==> CL_Model_TeleFitPA L rho TS xs rest ==> _`
       (qspecl_then [`rho`, `xs`, `mid`] mp_tac) >> simp [] >> decide_tac) >>
  rename1 `CL_Env_findQ envS rlG.ctor = SOME (CL_ConstantInfo_ctorInfo cvj cnP cnF iT)` >>
  `CL_Env_findQ envG rlG.ctor = SOME (CL_ConstantInfo_ctorInfo cvj cnP cnF iT)` by
    metis_tac [] >>
  rename1 `CL_Verify_denote mG envG phi 0 (CL_Expr_instantiateLevelParams cvj.levelParams usj cvj.type) = SOME TVja` >>
  qpat_x_assum `!us. LENGTH us = LENGTH (cvG:CL_ConstantVal).levelParams ==>
                    !TVa. _ ==> !cvj cnP cnF iT. _` (qspec_then `us` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspec_then `TG` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`cvj`, `cnP`, `cnF`, `iT`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspec_then `usj` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspec_then `TVja` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`rho`, `xs`, `ps`, `midG`] mp_tac) >>
  rpt (impl_tac >- first_assum ACCEPT_TAC) >>
  strip_tac >> conj_tac >- first_assum ACCEPT_TAC >>
  rpt (gen_tac ORELSE disch_tac) >>
  rename1 `CL_Model_TeleFitPA L rho TVja (ps ++ fs) restC` >>
  rename1 `LENGTH inds = mI - rP` >>
  qpat_x_assum `!fs is restC. _ ==> _ ==> _ ==> _ ==> _ ==> _ ==> ?restR. _`
    (qspecl_then [`fs`, `inds`, `restC`] mp_tac) >>
  rpt (impl_tac >- first_assum ACCEPT_TAC) >>
  disch_then (qx_choose_then `restG` strip_assume_tac) >>
  qabbrev_tac `ws = xs ++ inds ++ [CL_Term_Term_mkAppN
    (mG rlG.ctor (CL_Level_substFn phi cvj.levelParams
      (FST (CL_recFireComparands rlG cnP cvG.levelParams us cvj.levelParams [] rP)))) (ps ++ fs)]` >>
  `LENGTH ws = mI + 1` by (simp [Abbr`ws`] >> decide_tac) >>
  `?restS. CL_Model_TeleFitPA L rho TS ws restS` by
    (qpat_x_assum `!rho xs rest. _ ==> CL_Model_TeleFitPA L rho TG xs rest ==> _`
       (qspecl_then [`rho`, `ws`, `restG`] mp_tac) >> simp []) >>
  qexists_tac `restS` >> conj_tac >- first_assum ACCEPT_TAC >>
  `mI - rP + 1 = mI + 1 - rP` by
    (irule (DECIDE ``!m n:num. n <= m ==> m - n + 1 = m + 1 - n``) >>
     first_assum ACCEPT_TAC) >>
  qpat_x_assum `!rho ws restS restG. LENGTH ws = mI + 1 ==> _` (fn th =>
    qpat_x_assum `mI - rP + 1 = mI + 1 - rP` (fn eq =>
      qspecl_then [`rho`, `ws`, `restS`, `restG`] mp_tac (REWRITE_RULE [eq] th))) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then ACCEPT_TAC
QED
