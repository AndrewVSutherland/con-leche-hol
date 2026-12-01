Theory CL3_Verify_Rules_RedBridge_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_CoreDefs CLT_Kernel_Expr CLT3_Kernel_Env CLT_Rules_Rel CLT_Kernel_Env
  CLT_Kernel_Basis_Names CLT_Kernel_Level CLT_Kernel_Name CLT_Kernel_ExprOps CLT_Kernel_PropRead
  CLT_Kernel_PropWhen CL3_Rules_Derived_1 CL3_Rules_Derived_2 CL3_Verify_Rules_Defs_1 CL3_Kernel_TypeChecker_1
  CL3_Verify_Knot_1 CL3_Verify_Knot_2 CL3_Verify_InferLemmas_1 CL3_Verify_InferLemmas_2
  CL3_Verify_InferLemmas_3 CL3_Verify_InferLemmas_4 CL3_Verify_InferLemmas_5 CL3_Verify_InferLemmas_6
  CL3_Verify_InferLemmas_7 CL3_Verify_InferLemmas_8 CL3_Verify_InferLemmas_9 CL3_Verify_InferLemmas_10
  CL3_Verify_InferLemmas_11 CL3_Verify_InferLemmas_12 CL3_Verify_InferLemmas_13 CL3_Verify_InferLemmas_14
  CL3_Verify_InferLemmas_15 CL3_Verify_InferLemmas_16 CL3_Verify_InferLemmas_17 CL3_Verify_InferLemmas_18
  CL3_Verify_InferLemmas_19 CL3_Verify_InferLemmas_20 CL3_Kernel_Core_1 CL3_Kernel_Core_2
  CL3_Verify_Rules_Certs_1 CL3_Verify_Rules_Certs_2 CL3_Verify_Rules_RedBridge_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Rules.litMajorToCtor_bridge  Verify_Rules_RedBridge.lean:113 *)
Theorem CL_Rules_litMajorToCtor_bridge:
  !(mu:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num).
    CL_Rules_WhnfBridge mu eager env fuel ==>
    (!(d:num) (e:CL_Expr) (e1:CL_Expr).
       CL_litMajorToCtorFueled mu eager env fuel d e = CL_Except_ok e1 ==> CL_Rules_Red env d e e1)
Proof
  rw [CL_Rules_WhnfBridge_def]
  >> drule CL_litMajorToCtorFueled_inv
  >> strip_tac >> gvs [CL_Rules_Red_litToCtorIfNat]
  >> metis_tac [CL_Rules_Red_strLitWhnf]
QED

(* Lean: ConLeche.Rules.projLitToCtor_bridge  Verify_Rules_RedBridge.lean:123 *)
Theorem CL_Rules_projLitToCtor_bridge:
  !(mu:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num).
    CL_Rules_WhnfBridge mu eager env fuel ==>
    (!(d:num) (e:CL_Expr) (e1:CL_Expr).
       CL_projLitToCtorFueled mu eager env fuel d e = CL_Except_ok e1 ==> CL_Rules_Red env d e e1)
Proof
  rw [CL_Rules_WhnfBridge_def]
  >> drule CL_projLitToCtorFueled_inv
  >> strip_tac >> gvs [CL_Rules_Red_refl]
  >> metis_tac [CL_Rules_Red_strLitWhnf]
QED

(* Lean: ConLeche.Rules.majorToCtor_bridge  Verify_Rules_RedBridge.lean:133 *)
Theorem CL_Rules_majorToCtor_bridge:
  !(eager:bool) (env:CL_Env) (fuel:num).
    CL_Rules_WhnfBridge CL_CheckMode_verified eager env fuel ==>
    CL_Rules_DefEqBridge CL_CheckMode_verified eager env fuel ==>
    CL_Rules_InferIOBridge CL_CheckMode_verified eager env fuel ==>
    (!(d:num) (recName:CL_Name) (isK:bool) (rules:CL_RecRule list) (major:CL_Expr) (major':CL_Expr).
       (?(cv:CL_ConstantVal) (mI:num) (rP:num).
          CL_Env_findQ env recName = SOME (CL_ConstantInfo_recInfo cv mI rP isK rules)) ==>
       CL_majorToCtorFueled CL_CheckMode_verified eager env fuel d recName isK rules major =
         CL_Except_ok major' ==>
       CL_Rules_Red env d major major')
Proof
  rpt strip_tac
  >> drule CL_majorToCtor_inv >> strip_tac
  >- gvs [CL_Rules_Red_refl]
  >> qpat_x_assum `rules = [_]` SUBST_ALL_TAC
  >> RULE_ASSUM_TAC (SIMP_RULE std_ss [CL_CheckMode_verifiedChecks_def])
  >> TRY (drule CL_proofIrrel_inv >> strip_tac)
  >| [match_mp_tac (Q.SPECL
       [`env`,`d`,`major`,`tmaj0`,`tmaj`,`major'`,`tfab`,`tb`,`stb`,`vT`,
        `recName`,`cv`,`mI`,`rP`,`isK`,`rl`,`cvj`,`cnP`,`cnF`,`TT`,`ust`,`cvT`,`caps`]
       CL_Rules_Red_rescueK),
       match_mp_tac (Q.SPECL
       [`env`,`d`,`major`,`tmaj0`,`tmaj`,`major'`,`recName`,`cv`,`mI`,`rP`,`isK`,
        `rl`,`cvj`,`cnP`,`cnF`,`TT`,`ust`,`cvT`,`caps`,`tbl`]
       CL_Rules_Red_rescueEta),
      qpat_x_assum `TT = CL_andName` SUBST_ALL_TAC
  >> match_mp_tac (Q.SPECL
       [`env`,`d`,`major`,`tmaj0`,`tmaj`,`major'`,`tfab`,`tb`,`stb`,`vT`,
        `recName`,`cv`,`mI`,`rP`,`isK`,`rl`,`cvj`,`cnP`,`cnF`,`ust`,`cvT`,`caps`]
       CL_Rules_Red_rescueAnd)]
  >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >> metis_tac [CL_Rules_inferTypeIO_bridge, CL_Rules_WhnfBridge_def, CL_Rules_DefEqBridge_def]
QED

(* Lean: ConLeche.Rules.prepareMajor_bridge  Verify_Rules_RedBridge.lean:174 *)
Theorem CL_Rules_prepareMajor_bridge:
  !(eager:bool) (env:CL_Env) (fuel:num).
    CL_Rules_WhnfBridge CL_CheckMode_verified eager env fuel ==>
    CL_Rules_DefEqBridge CL_CheckMode_verified eager env fuel ==>
    CL_Rules_InferIOBridge CL_CheckMode_verified eager env fuel ==>
    (!(d:num) (recName:CL_Name) (isK:bool) (rules:CL_RecRule list) (a:CL_Expr) (m:CL_Expr).
       (?(cv:CL_ConstantVal) (mI:num) (rP:num).
          CL_Env_findQ env recName = SOME (CL_ConstantInfo_recInfo cv mI rP isK rules)) ==>
       CL_prepareMajorFueled CL_CheckMode_verified eager env fuel d recName isK rules a = CL_Except_ok m ==>
       CL_Rules_Red env d a m)
Proof
  rpt strip_tac
  >> drule CL_prepareMajorFueled_ind
  >> disch_then (qspec_then `CL_Rules_Red env d a` irule)
  >> rpt conj_tac >> rpt strip_tac
  >> TRY (irule CL_Rules_Red_refl)
  >> irule CL_Rules_Red_trans >> qexists_tac `e`
  >> metis_tac [CL_Rules_WhnfBridge_def, CL_Rules_litMajorToCtor_bridge,
                CL_Rules_majorToCtor_bridge]
QED

(* Lean: ConLeche.Rules.peelPis_isSome_instantiateLevelParams  Verify_Rules_RedBridge.lean:189 *)
Theorem CL_Rules_peelPis_isSome_instantiateLevelParams:
  !(ks:CL_Name list) (us:CL_Level list) (k:num) (e:CL_Expr).
    IS_SOME (CL_Expr_peelPis k e) ==> IS_SOME (CL_Expr_peelPis k (CL_Expr_instantiateLevelParams ks us e))
Proof
  rpt gen_tac >> qid_spec_tac `e` >> Induct_on `k`
  >- simp [CL_Expr_peelPis_def]
  >> Cases >> simp [CL_Expr_peelPis_def, CL_Expr_instantiateLevelParams_def]
QED

(* Lean: ConLeche.Rules.formerSortLoop_bridge  Verify_Rules_RedBridge.lean:202 *)
Theorem CL_Rules_formerSortLoop_bridge:
  !(eager:bool) (env:CL_Env) (fuel:num).
    CL_Rules_WhnfBridge CL_CheckMode_verified eager env fuel ==>
    (!(n:num) (d:num) (e:CL_Expr) (s:CL_Level).
       CL_formerSortLoop_CheckM (CL_pureFns CL_CheckMode_verified eager env fuel).whnf d n e =
         CL_Except_ok (SOME s) ==>
       CL_Rules_FormerSort env d n e s)
Proof
  rpt gen_tac >> REWRITE_TAC [CL_Rules_WhnfBridge_def] >> strip_tac
  >> RULE_ASSUM_TAC (REWRITE_RULE [CL3_Kernel_TypeChecker_1Theory.CL_whnf_def])
  >> Induct_on `n` >> rpt gen_tac
  >> simp [Once CL_formerSortLoop_CheckM_def, CL_Except_bind_ok]
  >> rpt strip_tac
  >> rename1 `(CL_pureFns _ _ _ _).whnf d e = CL_Except_ok w`
  >> Cases_on `w` >> gvs []
  >- (irule CL_Rules_FormerSort_sort >> first_x_assum irule >> first_assum ACCEPT_TAC)
  >> ONCE_REWRITE_TAC [ADD1] >> irule CL_Rules_FormerSort_pi
  >> rename1 `_ = CL_Except_ok (CL_Expr_forallE dom body)`
  >> qexistsl_tac [`body`, `dom`] >> conj_tac
  >> first_x_assum irule >> first_assum ACCEPT_TAC
QED

(* Lean: ConLeche.Rules.formerNeverZeroAt_bridge  Verify_Rules_RedBridge.lean:228 *)
Theorem CL_Rules_formerNeverZeroAt_bridge:
  !(eager:bool) (env:CL_Env) (fuel:num).
    CL_Rules_WhnfBridge CL_CheckMode_verified eager env fuel ==>
    (!(cvT:CL_ConstantVal) (caps:CL_IndCaps) (us:CL_Level list).
       CL_formerNeverZeroAt_CheckM (CL_pureFns CL_CheckMode_verified eager env fuel).whnf cvT caps us =
         CL_Except_ok T ==>
       CL_formerNeverZero cvT us \/
       CL_formerResSort cvT.type = NONE /\
       (?(s:CL_Level).
          CL_Rules_FormerSort env 0 (caps.nparams + caps.nIdx)
            (CL_Expr_instantiateLevelParams cvT.levelParams us cvT.type)
            s /\
          CL_PropWhen_isNever (CL_Level_zeronessOf s)))
Proof
  rpt strip_tac
  >> Cases_on `CL_formerResSort cvT.type`
  >> gvs [CL_formerNeverZeroAt_CheckM_def, CL_Except_bind_ok, AllCaseEqs()]
  >> rpt strip_tac >> gvs []
  >> metis_tac [CL_Rules_formerSortLoop_bridge]
QED

(* Lean: ConLeche.Rules.iotaCase3At_bridge  Verify_Rules_RedBridge.lean:250 *)
Theorem CL_Rules_iotaCase3At_bridge:
  !(eager:bool) (env:CL_Env) (fuel:num).
    CL_Rules_WhnfBridge CL_CheckMode_verified eager env fuel ==>
    (!(isK:bool) (induct:CL_Name) (us:CL_Level list) (c3:bool).
       CL_iotaCase3At_CheckM (CL_pureFns CL_CheckMode_verified eager env fuel).whnf (CL_Env_findQ env) isK
         induct
         us =
         CL_Except_ok c3 ==>
       CL_Rules_IotaCase env isK induct us c3)
Proof
  rpt strip_tac >> Cases_on `c3`
  >- simp [CL_Rules_IotaCase_three]
  >> Cases_on `isK`
  >- simp [CL_Rules_IotaCase_k]
  >> Cases_on `CL_ctorFamily (CL_Env_findQ env) induct`
  >> gvs [CL_iotaCase3At_CheckM_def]
  >> PairCases_on `x`
  >> gvs [CL_iotaCase3At_CheckM_def, CL_Except_bind_ok, AllCaseEqs()]
  >> rpt strip_tac >> gvs []
  >> drule_all CL_Rules_formerNeverZeroAt_bridge >> strip_tac
  >- metis_tac [CL_Rules_IotaCase_never]
  >> metis_tac [CL_Rules_IotaCase_walk]
QED

(* Lean: ConLeche.Rules.iotaCaseAt_bridge  Verify_Rules_RedBridge.lean:284 *)
Theorem CL_Rules_iotaCaseAt_bridge:
  !(eager:bool) (env:CL_Env) (fuel:num).
    CL_Rules_WhnfBridge CL_CheckMode_verified eager env fuel ==>
    (!(isK:bool) (induct:CL_Name) (us:CL_Level list) (c3:bool).
       CL_iotaCaseAt_CheckM (CL_pureFns CL_CheckMode_verified eager env fuel).whnf (CL_Env_findQ env) isK
         induct
         us =
         CL_Except_ok c3 ==>
       CL_Rules_IotaCaseS env isK induct us c3)
Proof
  rpt strip_tac
  >> Cases_on `CL_iotaNoCert (CL_Env_findQ env) isK induct (LENGTH us)`
  >> gvs [CL_iotaCaseAt_CheckM_def]
  >- metis_tac [CL_Rules_IotaCaseS_stored]
  >> metis_tac [CL_Rules_IotaCaseS_use, CL_Rules_iotaCase3At_bridge]
QED

(* Lean: ConLeche.Rules.iotaRec_bridge  Verify_Rules_RedBridge.lean:295 *)
Theorem CL_Rules_iotaRec_bridge:
  !(eager:bool) (env:CL_Env) (fuel:num).
    CL_Rules_WhnfBridge CL_CheckMode_verified eager env fuel ==>
    CL_Rules_DefEqBridge CL_CheckMode_verified eager env fuel ==>
    CL_Rules_InferBridge CL_CheckMode_verified eager env fuel ==>
    CL_Rules_InferIOBridge CL_CheckMode_verified eager env fuel ==>
    (!(d:num) (e:CL_Expr) (e'':CL_Expr).
       CL_iotaRecFueled CL_CheckMode_verified eager env fuel d e = CL_Except_ok (SOME e'') ==>
       CL_Rules_Red env d e e'')
Proof
  rpt strip_tac
  >> qpat_assum `CL_iotaRecFueled _ _ _ _ _ _ = _`
       (strip_assume_tac o SIMP_RULE std_ss [CL_CheckMode_verifiedChecks_def]
        o MATCH_MP CL_iotaRec_inv)
  >> `IS_SOME (CL_Expr_peelPis (LENGTH (CL_Expr_getAppArgs e))
          (CL_Expr_instantiateLevelParams cv.levelParams us cv.type))` by
       (irule CL_Rules_peelPis_isSome_instantiateLevelParams
        >> qpat_x_assum `LENGTH (CL_Expr_getAppArgs e) = _` (fn th => REWRITE_TAC [th])
        >> metis_tac [CL_iotaRec_arity])
  >> `?residual. c3 /\ mI <> rP ==>
        CL_piResidual (CL_Expr_instantiateLevelParams cvj.levelParams usj cvj.type)
          (CL_Expr_getAppArgs major) = SOME residual /\
        CL_defEqListFueled CL_CheckMode_verified eager env fuel d
          (DROP cnP (CL_Expr_getAppArgs residual))
          (DROP rP (TAKE mI (CL_Expr_getAppArgs e))) = CL_Except_ok T` by
       (Cases_on `c3 /\ mI <> rP` >> simp [] >> metis_tac [CL_iotaIndexOk_inv])
  >> qpat_x_assum `e'' = _` SUBST_ALL_TAC
  >> match_mp_tac (Q.SPECL
       [`env`,`d`,`e`,`c`,`us`,`cv`,`mI`,`rP`,`isK`,`rules`,`major`,`cj`,`usj`,
        `cvj`,`cnP`,`cnF`,`induct`,`r`,`residual`,`c3`] CL_Rules_Red_iota)
  >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >> rpt strip_tac
  >> metis_tac [CL_Rules_prepareMajor_bridge, CL_Rules_iotaCaseAt_bridge,
                CL_Rules_defEqList_bridge, CL_Rules_iotaCertsFull_bridge]
QED
