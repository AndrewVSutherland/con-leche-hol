Theory CL3_Verify_Inductives_TargetAuxFire_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_ExprOps CLT3_Kernel_Inductives_GenRec
  CLT3_Kernel_Inductives_RecCheck CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps
  CLT_Kernel_Level CLT_Kernel_Name CLT_Verify_Inductives_NestedRead CLT_Verify_Shift CL_Verify_Subst_1
  CLT3_Kernel_Env CLT3_Kernel_FEnv CLT3_Kernel_Inductives_BlockShape CLT3_Kernel_Inductives_ClassRead
  CLT3_Kernel_Inductives_Positivity CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL_Verify_InferLemmas_1 CL_Kernel_ExprOps_1 CL3_Kernel_ExprOps_1 CL3_Kernel_ExprOps_2
  CL3_Kernel_Inductives_GenRec_1 CL3_Kernel_Inductives_Positivity_1 CL3_Kernel_Inductives_RecCheck_1
  CL3_Verify_Inductives_GenRecRun_1 CL3_Verify_Inductives_GenRecRun_2 CL3_Verify_Inductives_GenRecRun_3
  CL3_Verify_Inductives_GenRecRun_4 CL3_Verify_Inductives_GenRecRun_5 CL3_Verify_Inductives_GenRecRun_6
  CL3_Verify_Inductives_GenRecRun_7 CL3_Verify_Inductives_GenRecRun_8 CL3_Verify_Inductives_RecStage_1
  CL3_Verify_Inductives_RecStage_2 CL3_Verify_Inductives_RecStage_3 CL3_Verify_Inductives_RecCheckRun_1
  CL3_Verify_Inductives_RecCheckRun_2 CL3_Verify_Denote_OpenVars_1 CL3_Verify_InferLemmas_1
  CL3_Verify_InferLemmas_2 CL3_Verify_InferLemmas_3 CL3_Verify_InferLemmas_4 CL3_Verify_InferLemmas_5
  CL3_Verify_InferLemmas_6 CL3_Verify_InferLemmas_7 CL3_Verify_InferLemmas_8 CL3_Verify_InferLemmas_9
  CL3_Verify_InferLemmas_10 CL3_Verify_InferLemmas_11 CL3_Verify_InferLemmas_12 CL3_Verify_InferLemmas_13
  CL3_Verify_InferLemmas_14 CL3_Verify_InferLemmas_15 CL3_Verify_InferLemmas_16 CL3_Verify_InferLemmas_17
  CL3_Verify_InferLemmas_18 CL3_Verify_InferLemmas_19 CL3_Verify_InferLemmas_20 CL3_Verify_Subst_1
  CL3_Verify_Subst_2 CL3_Verify_Subst_3 CL3_Verify_Subst_4 CL3_Verify_Subst_5 CL3_Verify_Subst_6
  CL3_Verify_Denote_TeleOpen_1 CL3_Verify_AbstractRange_1 CL3_Verify_Inductives_TargetAuxFire_1
  CL3_Verify_Inductives_TargetAuxFire_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.openPisAtFvars_succ_last  Verify_Inductives_TargetAuxFire.lean:191 *)
Theorem CL_openPisAtFvars_succ_last:
  !(n:num) (e:CL_Expr) (d:num) (fvs:CL_Expr list) (fvsT:CL_Expr list) (B:CL_Expr) (dom:CL_Expr) (b:CL_Expr).
    CL_openPisAtFvars (n + 1) e d = SOME (fvs, B) ==>
    CL_openPisAtFvars n e d = SOME (fvsT, CL_Expr_forallE dom b) ==>
    oEL n fvs = SOME (CL_Expr_fvar (d + n) dom)
Proof
  Induct_on `n`
  >- (PURE_REWRITE_TAC [GSYM ADD1] >> simp [CL_openPisAtFvars_def] >> rpt strip_tac
      >> gvs [CL_openPisAtFvars_def]
      >> qpat_x_assum `CL_openPisAtFvars _ _ _ = _` mp_tac
      >> PURE_REWRITE_TAC [ONE, CL_openPisAtFvars_def] >> rw [oEL_def] >> simp [oEL_def])
  >> PURE_REWRITE_TAC [GSYM ADD1] >> rpt gen_tac >> Cases_on `e`
  >> simp [CL_openPisAtFvars_def]
  >> rename1 `CL_openPisAtFvars (SUC n) (CL_Expr_instantiate1 bd (CL_Expr_fvar d dm) 0) (d + 1)`
  >> Cases_on `CL_openPisAtFvars (SUC n) (CL_Expr_instantiate1 bd (CL_Expr_fvar d dm) 0) (d + 1)`
  >> simp [] >> PairCases_on `x` >> simp []
  >> Cases_on `CL_openPisAtFvars n (CL_Expr_instantiate1 bd (CL_Expr_fvar d dm) 0) (d + 1)`
  >> simp [] >> PairCases_on `x` >> simp [oEL_def]
  >> rpt strip_tac >> gvs [oEL_def]
  >> first_x_assum (qspecl_then [`CL_Expr_instantiate1 bd (CL_Expr_fvar d dm) 0`, `d + 1`] mp_tac)
  >> fs [ADD1, AC ADD_COMM ADD_ASSOC] >> metis_tac []
QED

Theorem CL_TAF_MAP_FIXED[local]:
  !xs (f:'a -> 'a). (!x. MEM x xs ==> f x = x) ==> MAP f xs = xs
Proof
  Induct >> simp [] >> metis_tac []
QED

(* Lean: ConLeche.nestedRead_open  Verify_Inductives_TargetAuxFire.lean:228 *)
Theorem CL_nestedRead_open:
  !(resolves:CL_Expr -> bool) (lps:CL_Name list) (ty:CL_Expr) (mI:num) (rP:num) (cnP:num) (lvls:CL_Level list) (pins:CL_Expr list) (fvs:CL_Expr list) (concl:CL_Expr) (maj:CL_Expr).
    CL_NestedRead resolves lps ty mI rP cnP lvls pins ==>
    CL_openPisAtFvars (mI + 1) ty 0 = SOME (fvs, concl) ==>
    oEL mI fvs = SOME maj ==>
    (?(D:CL_Name). CL_Expr_getAppFn (CL_Expr_fvarTypeD maj) = CL_Expr_const D lvls) /\
    MAP (\(x:CL_Expr). CL_Expr_abstractRange x 0 rP 0)
      (TAKE cnP (CL_Expr_getAppArgs (CL_Expr_fvarTypeD maj))) =
      pins
Proof
  REWRITE_TAC [CL_NestedRead_def] >> rpt gen_tac >> ntac 3 disch_tac
  >> qpat_x_assum `rP <= mI /\ _` strip_assume_tac
  >> rename1 `CL_Expr_stripPis mI ty = SOME (pre, CL_Expr_forallE dom body)`
  >> rename1 `CL_Expr_getAppFn dom = CL_Expr_const D lvls`
  >> `?opened. CL_openPisAtFvars mI ty 0 = SOME (TAKE mI fvs, opened)` by
       (irule CL_openPisAtFvars_prefix >> metis_tac [arithmeticTheory.LESS_EQ_ADD])
  >> `LENGTH (TAKE mI fvs) = mI /\
      (!j. j < mI ==> ?t. EL j (TAKE mI fvs) = CL_Expr_fvar j t)` by
       (drule CL_Verify_openPisAtFvars_stripPis >> simp [oEL_EQ_EL]
        >> metis_tac [])
  >> qabbrev_tac `oprs = TAKE mI fvs`
  >> `opened = CL_Expr_forallE (CL_Expr_instSeq oprs (mI - 1) dom)
                              (CL_Expr_instSeq oprs (mI - 1 + 1) body)` by
       (`LENGTH oprs <= mI - 1 + 1` by decide_tac
        >> drule_all CL_Verify_openPisAtFvars_instSeq >> simp [CL_Expr_instSeq_forallE])
  >> `maj = CL_Expr_fvar mI (CL_Expr_instSeq oprs (mI - 1) dom)` by
       (fs [] >> drule_all CL_openPisAtFvars_succ_last >> simp [])
  >> `CL_Expr_instSeq oprs (mI - 1) dom =
        CL_Expr_mkAppN (CL_Expr_const D lvls)
          (MAP (\x. CL_Expr_instSeq oprs (mI - 1) x) (CL_Expr_getAppArgs dom))` by
       (qspecl_then [`oprs`, `mI - 1`, `CL_Expr_getAppFn dom`, `CL_Expr_getAppArgs dom`]
          mp_tac CL_Expr_instSeq_mkAppN
        >> REWRITE_TAC [CL_Expr_mkAppN_getApp]
        >> simp [CL_Expr_instSeq_eq_self, CL_Expr_looseBVarsBounded_def])
  >> qpat_x_assum `maj = CL_Expr_fvar _ _` (fn th => REWRITE_TAC [th, CLT3_Kernel_ExprOpsTheory.CL_Expr_fvarTypeD_def,
                                                CL_Kernel_ExprOps_1Theory.CL_Expr_fvarTypeD_def])
  >> qpat_x_assum `CL_Expr_instSeq oprs (mI - 1) dom = _` (fn th => REWRITE_TAC [th])
  >> qpat_x_assum `LENGTH pins = cnP` (SUBST1_TAC o SYM)
  >> simp [CL_Expr_getAppFn_mkAppN, CL_Expr_getAppArgs_mkAppN,
           CL_Expr_getAppFn_def, CL_Expr_getAppArgs_def, MAP_APPEND, rich_listTheory.TAKE_APPEND,
           LENGTH_MAP, TAKE_LENGTH_ID, TAKE_LENGTH_ID_rwt, MAP_MAP_o, combinTheory.o_DEF]
  >> irule CL_TAF_MAP_FIXED >> rpt strip_tac
  >> qabbrev_tac `params = TAKE rP oprs` >> qabbrev_tac `indices = DROP rP oprs`
  >> `params ++ indices = oprs` by simp [Abbr `params`, Abbr `indices`, TAKE_DROP]
  >> `LENGTH params = rP` by simp [Abbr `params`, LENGTH_TAKE]
  >> `LENGTH indices = mI - rP` by simp [Abbr `indices`]
  >> `!j. j < LENGTH params ==> ?t. EL j params = CL_Expr_fvar j t` by
       (simp [Abbr `params`, EL_TAKE] >> metis_tac [arithmeticTheory.LESS_LESS_EQ_TRANS])
  >> `!a. MEM a params ==> CL_Expr_looseBVarsBounded 0 a` by
       (rw [MEM_EL] >> metis_tac [CL_Expr_looseBVarsBounded_def])
  >> rename1 `MEM pin pins`
  >> `CL_Expr_instSeq oprs (mI - 1) (CL_Expr_liftLooseBVars (mI - rP) 0 pin) =
      CL_Expr_instSeq params (rP - 1) pin` by
       (`LENGTH params + LENGTH indices - 1 = mI - 1` by decide_tac
        >> qspecl_then [`params`, `indices`, `pin`] mp_tac CL_Expr_instSeq_liftLooseBVars_prefix
        >> simp [])
  >> qspec_then `params` mp_tac CL_abstractRange_instSeq_open
  >> impl_keep_tac >- first_assum ACCEPT_TAC
  >> disch_then (qspecl_then [`pin`, `0`] mp_tac) >> simp []
QED

(* Lean: ConLeche.abstractRange_succ_outer  Verify_Inductives_TargetAuxFire.lean:300 *)
Theorem CL_abstractRange_succ_outer:
  !(e:CL_Expr) (d:num) (k:num) (c:num).
    CL_Expr_abstract1 (CL_Expr_abstractRange e (d + 1) k c) d (c + k) = CL_Expr_abstractRange e d (k + 1) c
Proof
  Induct_on `e` >> simp [CL_Expr_abstractRange_def, CL_Expr_abstract1_def,
                          AC ADD_COMM ADD_ASSOC]
  >~ [`CL_Expr_abstract1 (if _ then _ else CL_Expr_fvar _ _) _ _ = _`]
  >- (rpt gen_tac >> rename1 `CL_Expr_fvar idx ty`
      >> Cases_on `idx = d` >> gvs [CL_Expr_abstract1_def]
      >> `(d <= idx /\ idx < d + (k + 1)) <=> (d + 1 <= idx /\ idx < d + (k + 1))`
         by (qpat_x_assum `!d k c. _` (K ALL_TAC) >> decide_tac)
      >> pop_assum (fn th => PURE_REWRITE_TAC [th])
      >> Cases_on `d + 1 <= idx /\ idx < d + (k + 1)` >> simp [CL_Expr_abstract1_def])
  >> rpt gen_tac >> `c + (k + 1) = c + 1 + k` by (POP_ASSUM_LIST (K ALL_TAC) >> decide_tac) >> pop_assum SUBST1_TAC >> PURE_ASM_REWRITE_TAC [] >> REFL_TAC
QED

(* Lean: ConLeche.abstractPrefix_eq  Verify_Inductives_TargetAuxFire.lean:326 *)
Theorem CL_abstractPrefix_eq:
  !(k:num) (c:num) (e:CL_Expr). CL_Expr_abstractPrefix k c e = CL_Expr_abstractRange e 0 k c
Proof
  Induct_on `k` >> simp [CL_Expr_abstractPrefix_def, CL_abstractRange_zero]
  >> simp [ADD1, Once CL_abstractRange_succ]
QED

(* Lean: ConLeche.stripPis_abstract1  Verify_Inductives_TargetAuxFire.lean:334 *)
Theorem CL_stripPis_abstract1:
  !(n:num) (e:CL_Expr) (x:num) (c:num) (pre:CL_Expr list) (r:CL_Expr).
    CL_Expr_stripPis n e = SOME (pre, r) ==>
    (?(pre':CL_Expr list).
       CL_Expr_stripPis n (CL_Expr_abstract1 e x c) = SOME (pre', CL_Expr_abstract1 r x (c + n)))
Proof
  Induct_on `n`
  >- simp [CL_Expr_stripPis_def]
  >> gen_tac >> Cases_on `e`
  >> simp [CL_Expr_stripPis_def, CL_Expr_abstract1_def, PULL_EXISTS]
  >> rpt strip_tac >> rename1 `CL_Expr_stripPis n b = SOME p`
  >> PairCases_on `p` >> gvs []
  >> first_x_assum (drule_then (qspecl_then [`x`, `c + 1`] strip_assume_tac))
  >> simp [ADD1, AC ADD_COMM ADD_ASSOC]
QED

(* Lean: ConLeche.closeTelescope_stripPis  Verify_Inductives_TargetAuxFire.lean:356 *)
Theorem CL_closeTelescope_stripPis:
  !(n:num) (bs:CL_Expr list) (i:num) (body:CL_Expr).
    n <= LENGTH bs ==>
    (?(pre:CL_Expr list).
       CL_Expr_stripPis n (CL_closeTelescope bs i body) =
         SOME (pre, CL_Expr_abstractRange (CL_closeTelescope (DROP n bs) (i + n) body) i n 0))
Proof
  Induct_on `n`
  >- simp [CL_Expr_stripPis_def, CL_abstractRange_zero]
  >> Cases_on `bs` >> simp [CL_closeTelescope_def, CL_Expr_stripPis_def]
  >> rpt strip_tac
  >> first_x_assum (qspecl_then [`t`, `i + 1`, `body`] mp_tac)
  >> simp [] >> strip_tac
  >> drule_then (qspecl_then [`i`, `0`] strip_assume_tac) CL_stripPis_abstract1
  >> `i + SUC n = i + 1 + n` by decide_tac
  >> simp [GSYM (Q.SPECL [`e`, `d`, `k`, `0`] CL_abstractRange_succ_outer), ADD1]
QED

(* Lean: ConLeche.abstractRange_mkAppN  Verify_Inductives_TargetAuxFire.lean:375 *)
Theorem CL_abstractRange_mkAppN:
  !(d:num) (k:num) (c:num) (args:CL_Expr list) (f:CL_Expr).
    CL_Expr_abstractRange (CL_Expr_mkAppN f args) d k c =
      CL_Expr_mkAppN (CL_Expr_abstractRange f d k c)
        (MAP (\(x:CL_Expr). CL_Expr_abstractRange x d k c) args)
Proof
  ntac 3 gen_tac >> Induct_on `args`
  >> simp [CL_Expr_mkAppN_def, CL_Expr_abstractRange_def]
QED

(* Lean: ConLeche.abstractRange_split  Verify_Inductives_TargetAuxFire.lean:385 *)
Theorem CL_abstractRange_split:
  !(rP:num) (k:num) (e:CL_Expr) (c:num).
    CL_Expr_fvarsBelow rP e ==>
    CL_Expr_looseBVarsBounded c e ==>
    CL_Expr_abstractRange e 0 (rP + k) c = CL_Expr_liftLooseBVars k c (CL_Expr_abstractRange e 0 rP c)
Proof
  rpt gen_tac >> qid_spec_tac `c` >> Induct_on `e`
  >> rw [CL_Expr_fvarsBelow_def, CL_Expr_looseBVarsBounded_def,
         CL_Expr_abstractRange_def, CL_Expr_liftLooseBVars_def]
  >> rpt (IF_CASES_TAC >> fs [CL_Expr_liftLooseBVars_def])
  >> TRY (AP_TERM_TAC >> decide_tac) >> decide_tac
QED
