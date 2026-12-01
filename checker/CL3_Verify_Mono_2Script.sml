Theory CL3_Verify_Mono_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Env CLT3_Kernel_Error CLT_Kernel_Env
  CLT_Kernel_Expr CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CL3_Kernel_Core_1
  CL3_Kernel_Core_2 CL3_Kernel_TypeChecker_1 CL3_Verify_PairM_1 CL3_Verify_PairM_2 CL3_Verify_PairM_3
  CL3_Verify_PairM_4 CL3_Verify_PairM_5 CL3_Verify_PairM_6 CL3_Verify_PairM_7 CL3_Verify_PairM_8
  CL3_Verify_PairM_9 CL3_Verify_Knot_1 CL3_Verify_Knot_2 CL3_Verify_Mono_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.refinesRel  Verify_Mono.lean:25 *)
(* erased: the MonadRel instance has no HOL value (MonadRel is erased); rel.R = CL_MRefines is used unfolded as CL_PairM_ok (x, y) by the _PairM declarations; laws CL_PairM_ok_pure/_bind/_throw (CL_T3PairM) *)

(* Lean: ConLeche.FnsRefines  Verify_Mono.lean:42 *)
Definition CL_FnsRefines_def:
  (CL_FnsRefines : CL_CoreFns_CheckM -> CL_CoreFns_CheckM -> bool) (r1:CL_CoreFns_CheckM)
    (r2:CL_CoreFns_CheckM) <=>
    CL_FnsRel_PairM r1 r2
End

Theorem CL_mono_from_pair:
  CL_PairM_ok p ==> CL_MRefines (FST p) (SND p)
Proof
  simp [CL_PairM_ok_def, CL_MRefines_def]
QED

Definition CL_mono_pair_fns_ok_def:
  CL_mono_pair_fns_ok (r:CL_CoreFns_PairM) <=>
    (!c d e. CL_PairM_ok (r.whnfCore c d e)) /\
    (!d e. CL_PairM_ok (r.whnf d e)) /\
    (!d e. CL_PairM_ok (r.infer d e)) /\
    (!d a b. CL_PairM_ok (r.defeq d a b)) /\
    (!d a b. CL_PairM_ok (r.defeqE d a b)) /\
    (!d e. CL_PairM_ok (r.inferIO d e))
End

Theorem CL_mono_pairFns_ok:
  CL_FnsRel_PairM r1 r2 ==> CL_mono_pair_fns_ok (CL_pairFns_PairM r1 r2)
Proof
  simp [CL_mono_pair_fns_ok_def, CL_pairFns_PairM_def, CL_FnsRel_PairM_def]
QED

Theorem CL_mono_lift_ok:
  CL_PairM_ok (CL_liftFueled_PairM what x)
Proof
  Cases_on `x` >> simp [CL_liftFueled_PairM_def, CL_PairM_ok_pure, CL_PairM_ok_throw]
QED

(* The erased PairM subtype's invariant is preserved compositionally. *)
val monoFieldRules = map (GEN_ALL o DISCH_ALL) (CONJUNCTS
  (UNDISCH (SPEC_ALL (iffLR CL_mono_pair_fns_ok_def))));

val monoRules = ref (CL_mono_lift_ok :: monoFieldRules);
fun monoSolve rules =
  rpt (FIRST [MATCH_ACCEPT_TAC CL_PairM_ok_pure, MATCH_ACCEPT_TAC CL_PairM_ok_throw,
              gen_tac, conj_tac, disch_tac,
              irule CL_PairM_ok_bind,
              first_assum MATCH_ACCEPT_TAC,
              first_assum (fn th => MATCH_MP_TAC (SPEC_ALL th)),
              FIRST (map irule rules),
              CHANGED_TAC (simp [LET_THM]), BasicProvers.TOP_CASE_TAC]);

fun monoLemma name goal infTac =
  let
    val c = "CL_" ^ name ^ "_PairM"
    val def = DB.fetch "CL3_Kernel_Core_2" (c ^ "_def")
    val th = prove (goal, infTac >> rpt strip_tac >>
          simp [Once def] >> monoSolve (!monoRules))
    val th = save_thm ("CL_mono_pair_" ^ name, th)
  in monoRules := th :: !monoRules; th end;

fun monoInd name = recInduct (DB.fetch "CL3_Kernel_Core_2" ("CL_" ^ name ^ "_PairM_ind"));

val _ = monoLemma "reduceNat"
  ``!r x1 x2 x3. CL_mono_pair_fns_ok r ==> CL_PairM_ok (CL_reduceNat_PairM r x1 x2 x3)``
  (Cases_on `x3` >>
   TRY (rename1 `CL_reduceNat_PairM _ _ _ (CL_Expr_app fnc _)` >> Cases_on `fnc` >>
        TRY (rename1 `CL_reduceNat_PairM _ _ _ (CL_Expr_app (CL_Expr_const _ us) _)` >> Cases_on `us`) >>
        TRY (rename1 `CL_reduceNat_PairM _ _ _ (CL_Expr_app (CL_Expr_app fnc _) _)` >> Cases_on `fnc` >>
             TRY (rename1 `CL_reduceNat_PairM _ _ _ (CL_Expr_app (CL_Expr_app (CL_Expr_const _ us) _) _)` >> Cases_on `us`))));
val _ = monoLemma "iotaCertsFull"
  ``!r x1 x2 x3 x4. CL_mono_pair_fns_ok r ==> CL_PairM_ok (CL_iotaCertsFull_PairM r x1 x2 x3 x4)``
  (monoInd "iotaCertsFull");
val _ = monoLemma "defEqList"
  ``!r x1 x2 x3 x4. CL_mono_pair_fns_ok r ==> CL_PairM_ok (CL_defEqList_PairM r x1 x2 x3 x4)``
  (monoInd "defEqList");
val _ = monoLemma "iotaIndexOk"
  ``!r x1 x2 x3 x4 x5 x6 x7 x8. CL_mono_pair_fns_ok r ==> CL_PairM_ok (CL_iotaIndexOk_PairM r x1 x2 x3 x4 x5 x6 x7 x8)``
  (ALL_TAC);
val _ = monoLemma "proofIrrel"
  ``!r x1 x2 x3. CL_mono_pair_fns_ok r ==> CL_PairM_ok (CL_proofIrrel_PairM r x1 x2 x3)``
  (ALL_TAC);
val _ = monoLemma "propIrrel"
  ``!r x1 x2 x3 x4. CL_mono_pair_fns_ok r ==> CL_PairM_ok (CL_propIrrel_PairM r x1 x2 x3 x4)``
  (ALL_TAC);
val _ = monoLemma "structEtaCertWith"
  ``!r x1 x2 x3 x4 x5. CL_mono_pair_fns_ok r ==> CL_PairM_ok (CL_structEtaCertWith_PairM r x1 x2 x3 x4 x5)``
  (ALL_TAC);
val _ = monoLemma "structEtaFull"
  ``!r x1 x2 x3 x4. CL_mono_pair_fns_ok r ==> CL_PairM_ok (CL_structEtaFull_PairM r x1 x2 x3 x4)``
  (ALL_TAC);
val _ = monoLemma "structEtaExpand"
  ``!x2 r x1 x3 x4 x5 x6. CL_mono_pair_fns_ok r ==> CL_PairM_ok (CL_structEtaExpand_PairM r x1 x2 x3 x4 x5 x6)``
  (Induct_on `x2` >> Cases_on `x6`);
val _ = monoLemma "structEtaCert"
  ``!r x1 x2 x3 x4. CL_mono_pair_fns_ok r ==> CL_PairM_ok (CL_structEtaCert_PairM r x1 x2 x3 x4)``
  (ALL_TAC);
val _ = monoLemma "isPropType"
  ``!r x1 x2. CL_mono_pair_fns_ok r ==> CL_PairM_ok (CL_isPropType_PairM r x1 x2)``
  (ALL_TAC);
val _ = monoLemma "unitLikeFields"
  ``!x2 r ul x3 x4. CL_mono_pair_fns_ok r /\ (!d e. CL_PairM_ok (ul d e)) ==> CL_PairM_ok (CL_unitLikeFields_PairM r ul x2 x3 x4)``
  (Induct_on `x2` >> Cases_on `x4`);
val _ = monoLemma "unitLikeStruct"
  ``!r ul x2 x3 x4. CL_mono_pair_fns_ok r /\ (!d e. CL_PairM_ok (ul d e)) ==> CL_PairM_ok (CL_unitLikeStruct_PairM r ul x2 x3 x4)``
  (ALL_TAC);
val _ = monoLemma "unitLikeLoop"
  ``!x2 r x1 x3 x4. CL_mono_pair_fns_ok r ==> CL_PairM_ok (CL_unitLikeLoop_PairM r x1 x2 x3 x4)``
  (Induct_on `x2`);
val _ = monoLemma "structUnitCert"
  ``!r x1 x2 x3 x4. CL_mono_pair_fns_ok r ==> CL_PairM_ok (CL_structUnitCert_PairM r x1 x2 x3 x4)``
  (ALL_TAC);
val _ = monoLemma "etaCert"
  ``!x0 r x2 x3 x4 x5 x6. CL_mono_pair_fns_ok r ==> CL_PairM_ok (CL_etaCert_PairM x0 r x2 x3 x4 x5 x6)``
  (ALL_TAC);
val _ = monoLemma "stuckIrrel"
  ``!r x1 x2 x3 x4. CL_mono_pair_fns_ok r ==> CL_PairM_ok (CL_stuckIrrel_PairM r x1 x2 x3 x4)``
  (ALL_TAC);
val _ = monoLemma "formerSortLoop"
  ``!x2 wh x1 x3. (!d e. CL_PairM_ok (wh d e)) ==> CL_PairM_ok (CL_formerSortLoop_PairM wh x1 x2 x3)``
  (Induct_on `x2`);
val _ = monoLemma "formerNeverZeroAt"
  ``!wh x1 x2 x3. (!d e. CL_PairM_ok (wh d e)) ==> CL_PairM_ok (CL_formerNeverZeroAt_PairM wh x1 x2 x3)``
  (ALL_TAC);
val _ = monoLemma "iotaCase3At"
  ``!wh x1 x2 x3 x4. (!d e. CL_PairM_ok (wh d e)) ==> CL_PairM_ok (CL_iotaCase3At_PairM wh x1 x2 x3 x4)``
  (ALL_TAC);
val _ = monoLemma "iotaCaseAt"
  ``!wh x1 x2 x3 x4. (!d e. CL_PairM_ok (wh d e)) ==> CL_PairM_ok (CL_iotaCaseAt_PairM wh x1 x2 x3 x4)``
  (ALL_TAC);
val _ = monoLemma "familyNeverZeroAt"
  ``!wh x1 x2 x3. (!d e. CL_PairM_ok (wh d e)) ==> CL_PairM_ok (CL_familyNeverZeroAt_PairM wh x1 x2 x3)``
  (ALL_TAC);
val _ = monoLemma "majorToCtor"
  ``!x0 r x2 x3 x4 x5 x6 x7. CL_mono_pair_fns_ok r ==> CL_PairM_ok (CL_majorToCtor_PairM x0 r x2 x3 x4 x5 x6 x7)``
  (ALL_TAC);
val _ = monoLemma "litMajorToCtor"
  ``!r x1 x2 x3. CL_mono_pair_fns_ok r ==> CL_PairM_ok (CL_litMajorToCtor_PairM r x1 x2 x3)``
  (monoInd "litMajorToCtor");
val _ = monoLemma "projLitToCtor"
  ``!r x1 x2 x3. CL_mono_pair_fns_ok r ==> CL_PairM_ok (CL_projLitToCtor_PairM r x1 x2 x3)``
  (monoInd "projLitToCtor");
val _ = monoLemma "prepareMajor"
  ``!x0 r x2 x3 x4 x5 x6 x7. CL_mono_pair_fns_ok r ==> CL_PairM_ok (CL_prepareMajor_PairM x0 r x2 x3 x4 x5 x6 x7)``
  (ALL_TAC);
val _ = monoLemma "iotaRec"
  ``!x0 r x2 x3 x4. CL_mono_pair_fns_ok r ==> CL_PairM_ok (CL_iotaRec_PairM x0 r x2 x3 x4)``
  (ALL_TAC);
val _ = monoLemma "reduceProjCore"
  ``!x0 r x2 x3 x4 x5 x6. CL_mono_pair_fns_ok r ==> CL_PairM_ok (CL_reduceProjCore_PairM x0 r x2 x3 x4 x5 x6)``
  (ALL_TAC);
val CL_mono_pair_whnfCoreBody = monoLemma "whnfCoreBody"
  ``!x0 r x2 x3 x4 x5. CL_mono_pair_fns_ok r ==> CL_PairM_ok (CL_whnfCoreBody_PairM x0 r x2 x3 x4 x5)``
  (Cases_on `x5`);
val _ = monoLemma "whnfStep"
  ``!r x1 x2 k x4. CL_mono_pair_fns_ok r /\ (!e. CL_PairM_ok (k e)) ==> CL_PairM_ok (CL_whnfStep_PairM r x1 x2 k x4)``
  (ALL_TAC);
val _ = monoLemma "whnfLoop"
  ``!x3 r x1 x2 x4. CL_mono_pair_fns_ok r ==> CL_PairM_ok (CL_whnfLoop_PairM r x1 x2 x3 x4)``
  (Induct_on `x3`);
val CL_mono_pair_whnfBody = monoLemma "whnfBody"
  ``!r x1 x2 x3. CL_mono_pair_fns_ok r ==> CL_PairM_ok (CL_whnfBody_PairM r x1 x2 x3)``
  (ALL_TAC);
val CL_mono_pair_ensureSort = monoLemma "ensureSort"
  ``!r x1 x2 x3. CL_mono_pair_fns_ok r ==> CL_PairM_ok (CL_ensureSort_PairM r x1 x2 x3)``
  (ALL_TAC);
val _ = monoLemma "checkGuardRows"
  ``!inf wh x2 x3. (!d e. CL_PairM_ok (wh d e)) /\ (!d e. CL_PairM_ok (inf d e)) ==> CL_PairM_ok (CL_checkGuardRows_PairM inf wh x2 x3)``
  (monoInd "checkGuardRows");
val _ = monoLemma "projGuardSort"
  ``!wh x1 x2 x3. (!d e. CL_PairM_ok (wh d e)) ==> CL_PairM_ok (CL_projGuardSort_PairM wh x1 x2 x3)``
  (ALL_TAC);
val _ = monoLemma "checkProjGuard"
  ``!inf wh x2 x3 x4. (!d e. CL_PairM_ok (wh d e)) /\ (!d e. CL_PairM_ok (inf d e)) ==> CL_PairM_ok (CL_checkProjGuard_PairM inf wh x2 x3 x4)``
  (ALL_TAC);
val _ = monoLemma "defeqArg"
  ``!r x1 x2 x3 x4. CL_mono_pair_fns_ok r ==> CL_PairM_ok (CL_defeqArg_PairM r x1 x2 x3 x4)``
  (ALL_TAC);
val CL_mono_pair_inferBody = monoLemma "inferBody"
  ``!r x1 x2 x3. CL_mono_pair_fns_ok r ==> CL_PairM_ok (CL_inferBody_PairM r x1 x2 x3)``
  (monoInd "inferBody");
val CL_mono_pair_inferBodyIO = monoLemma "inferBodyIO"
  ``!r x1 x2 x3. CL_mono_pair_fns_ok r ==> CL_PairM_ok (CL_inferBodyIO_PairM r x1 x2 x3)``
  (monoInd "inferBodyIO");
val _ = monoLemma "defeqSpine"
  ``!r x1 x2 x3 x4. CL_mono_pair_fns_ok r ==> CL_PairM_ok (CL_defeqSpine_PairM r x1 x2 x3 x4)``
  (ALL_TAC);
val _ = monoLemma "defeqBindersInner"
  ``!x0 r x2 x3 x4 x5. CL_mono_pair_fns_ok r ==> CL_PairM_ok (CL_defeqBindersInner_PairM x0 r x2 x3 x4 x5)``
  (ALL_TAC);
val _ = monoLemma "defeqDomain"
  ``!r x1 x2 x3 x4 x5. CL_mono_pair_fns_ok r ==> CL_PairM_ok (CL_defeqDomain_PairM r x1 x2 x3 x4 x5)``
  (ALL_TAC);
val _ = monoLemma "defeqBinders"
  ``!x0 r x2 x3 x4 x5 x6 x7 x8 x9. CL_mono_pair_fns_ok r ==> CL_PairM_ok (CL_defeqBinders_PairM x0 r x2 x3 x4 x5 x6 x7 x8 x9)``
  (monoInd "defeqBinders");
val _ = monoLemma "quickDefEq"
  ``!x0 r x2 x3 x4. CL_mono_pair_fns_ok r ==> CL_PairM_ok (CL_quickDefEq_PairM x0 r x2 x3 x4)``
  (ALL_TAC);
val _ = monoLemma "defeqOffset"
  ``!r x1 x2 x3. CL_mono_pair_fns_ok r ==> CL_PairM_ok (CL_defeqOffset_PairM r x1 x2 x3)``
  (ALL_TAC);
val _ = monoLemma "tryUnfoldProjApp"
  ``!r x1 x2. CL_mono_pair_fns_ok r ==> CL_PairM_ok (CL_tryUnfoldProjApp_PairM r x1 x2)``
  (ALL_TAC);
val _ = monoLemma "deltaQuick"
  ``!x0 r x2 x3 x4. CL_mono_pair_fns_ok r ==> CL_PairM_ok (CL_deltaQuick_PairM x0 r x2 x3 x4)``
  (ALL_TAC);
val _ = monoLemma "lazyDeltaStep"
  ``!x0 r x2 x3 x4 x5. CL_mono_pair_fns_ok r ==> CL_PairM_ok (CL_lazyDeltaStep_PairM x0 r x2 x3 x4 x5)``
  (ALL_TAC);
val _ = monoLemma "lazyDeltaReduction"
  ``!x5 x0 x1 r x3 x4 x6 x7. CL_mono_pair_fns_ok r ==> CL_PairM_ok (CL_lazyDeltaReduction_PairM x0 x1 r x3 x4 x5 x6 x7)``
  (Induct_on `x5`);
val _ = monoLemma "lazyDeltaProjReduction"
  ``!x6 x0 r x2 x3 x4 x5 x7 x8. CL_mono_pair_fns_ok r ==> CL_PairM_ok (CL_lazyDeltaProjReduction_PairM x0 r x2 x3 x4 x5 x6 x7 x8)``
  (Induct_on `x6`);
val _ = monoLemma "defeqProjPair"
  ``!x0 r x2 x3 x4 x5. CL_mono_pair_fns_ok r ==> CL_PairM_ok (CL_defeqProjPair_PairM x0 r x2 x3 x4 x5)``
  (monoInd "defeqProjPair");
val _ = monoLemma "defeqStuck"
  ``!x0 r x2 x3 x4 x5. CL_mono_pair_fns_ok r ==> CL_PairM_ok (CL_defeqStuck_PairM x0 r x2 x3 x4 x5)``
  (monoInd "defeqStuck");
val _ = monoLemma "defeqLazy"
  ``!x0 x1 r x3 x4 x5 x6. CL_mono_pair_fns_ok r ==> CL_PairM_ok (CL_defeqLazy_PairM x0 x1 r x3 x4 x5 x6)``
  (ALL_TAC);
val CL_mono_pair_defeqBody = monoLemma "defeqBody"
  ``!x0 x1 r x3 x4 x5 x6. CL_mono_pair_fns_ok r ==> CL_PairM_ok (CL_defeqBody_PairM x0 x1 r x3 x4 x5 x6)``
  (ALL_TAC);

(* Lean: ConLeche.whnfCoreBody_mono  Verify_Mono.lean:52 *)
Theorem CL_whnfCoreBody_mono:
  !(mode:CL_CheckMode) (r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM) (env:CL_Env).
    CL_FnsRefines r1 r2 ==>
    (!(c:bool) (d:num) (e:CL_Expr).
       CL_MRefines (CL_whnfCoreBody_CheckM mode r1 env c d e) (CL_whnfCoreBody_CheckM mode r2 env c d e))
Proof
  rw [CL_FnsRefines_def] >>
  `CL_PairM_ok (CL_whnfCoreBody_PairM mode (CL_pairFns_PairM r1 r2) env c d e)` by
    metis_tac [CL_mono_pairFns_ok, CL_mono_pair_whnfCoreBody] >>
  metis_tac [CL_mono_from_pair, CL_whnfCoreBody_fst_proj_PairM, CL_whnfCoreBody_snd_proj_PairM]
QED

(* Lean: ConLeche.whnfBody_mono  Verify_Mono.lean:57 *)
Theorem CL_whnfBody_mono:
  !(r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM) (env:CL_Env).
    CL_FnsRefines r1 r2 ==>
    (!(d:num) (e:CL_Expr). CL_MRefines (CL_whnfBody_CheckM r1 env d e) (CL_whnfBody_CheckM r2 env d e))
Proof
  rw [CL_FnsRefines_def] >>
  `CL_PairM_ok (CL_whnfBody_PairM (CL_pairFns_PairM r1 r2) env d e)` by
    metis_tac [CL_mono_pairFns_ok, CL_mono_pair_whnfBody] >>
  metis_tac [CL_mono_from_pair, CL_whnfBody_fst_proj_PairM, CL_whnfBody_snd_proj_PairM]
QED

(* Lean: ConLeche.inferBody_mono  Verify_Mono.lean:62 *)
Theorem CL_inferBody_mono:
  !(r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM) (env:CL_Env).
    CL_FnsRefines r1 r2 ==>
    (!(d:num) (e:CL_Expr). CL_MRefines (CL_inferBody_CheckM r1 env d e) (CL_inferBody_CheckM r2 env d e))
Proof
  rw [CL_FnsRefines_def] >>
  `CL_PairM_ok (CL_inferBody_PairM (CL_pairFns_PairM r1 r2) env d e)` by
    metis_tac [CL_mono_pairFns_ok, CL_mono_pair_inferBody] >>
  metis_tac [CL_mono_from_pair, CL_inferBody_fst_proj_PairM, CL_inferBody_snd_proj_PairM]
QED

(* Lean: ConLeche.defeqBody_mono  Verify_Mono.lean:67 *)
Theorem CL_defeqBody_mono:
  !(mode:CL_CheckMode) (eager:bool) (r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM) (env:CL_Env).
    CL_FnsRefines r1 r2 ==>
    (!(d:num) (a:CL_Expr) (b:CL_Expr).
       CL_MRefines (CL_defeqBody_CheckM mode eager r1 env d a b)
         (CL_defeqBody_CheckM mode eager r2 env d a b))
Proof
  rw [CL_FnsRefines_def] >>
  `CL_PairM_ok (CL_defeqBody_PairM mode eager (CL_pairFns_PairM r1 r2) env d a b)` by
    metis_tac [CL_mono_pairFns_ok, CL_mono_pair_defeqBody] >>
  metis_tac [CL_mono_from_pair, CL_defeqBody_fst_proj_PairM, CL_defeqBody_snd_proj_PairM]
QED

(* Lean: ConLeche.inferBodyIO_mono  Verify_Mono.lean:72 *)
Theorem CL_inferBodyIO_mono:
  !(r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM) (env:CL_Env).
    CL_FnsRefines r1 r2 ==>
    (!(d:num) (e:CL_Expr).
       CL_MRefines (CL_inferBodyIO_CheckM r1 env d e) (CL_inferBodyIO_CheckM r2 env d e))
Proof
  rw [CL_FnsRefines_def] >>
  `CL_PairM_ok (CL_inferBodyIO_PairM (CL_pairFns_PairM r1 r2) env d e)` by
    metis_tac [CL_mono_pairFns_ok, CL_mono_pair_inferBodyIO] >>
  metis_tac [CL_mono_from_pair, CL_inferBodyIO_fst_proj_PairM, CL_inferBodyIO_snd_proj_PairM]
QED

(* Lean: ConLeche.ensureSort_mono  Verify_Mono.lean:77 *)
Theorem CL_ensureSort_mono:
  !(r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM) (env:CL_Env).
    CL_FnsRefines r1 r2 ==>
    (!(d:num) (e:CL_Expr). CL_MRefines (CL_ensureSort_CheckM r1 env d e) (CL_ensureSort_CheckM r2 env d e))
Proof
  rw [CL_FnsRefines_def] >>
  `CL_PairM_ok (CL_ensureSort_PairM (CL_pairFns_PairM r1 r2) env d e)` by
    metis_tac [CL_mono_pairFns_ok, CL_mono_pair_ensureSort] >>
  metis_tac [CL_mono_from_pair, CL_ensureSort_fst_proj_PairM, CL_ensureSort_snd_proj_PairM]
QED

Theorem CL_mono_pair_ok_iff:
  CL_PairM_ok (x,y) <=> CL_MRefines x y
Proof
  simp [CL_PairM_ok_def, CL_MRefines_def]
QED

Theorem CL_mono_fns_ioView:
  CL_FnsRefines r1 r2 ==>
  CL_FnsRefines (CL_CoreFns_ioView_CheckM r1) (CL_CoreFns_ioView_CheckM r2)
Proof
  simp [CL_FnsRefines_def, CL_FnsRel_ioView_PairM]
QED

(* Lean: ConLeche.pureFns_mono_all  Verify_Mono.lean:86 *)
Theorem CL_pureFns_mono_all:
  !(mode:CL_CheckMode) (env:CL_Env) (f:num) (f':num).
    f <= f' ==> (!(eager:bool). CL_FnsRefines (CL_pureFns mode eager env f) (CL_pureFns mode eager env f'))
Proof
  gen_tac >> gen_tac >> Induct_on `f`
  >- simp [CL_FnsRefines_def, CL_FnsRel_PairM_def, CL_pureFns_def,
           CL_coreKnot_CheckM_def, CL_PairM_ok_def]
  >> Cases_on `f'` >> simp [] >> rpt strip_tac >>
  first_x_assum (drule_then assume_tac) >>
  REWRITE_TAC [CL_FnsRefines_def, CL_FnsRel_PairM_def, CL_pureFns_def] >>
  ONCE_REWRITE_TAC [CL_coreKnot_CheckM_def] >>
  simp [GSYM CL_pureFns_def, CL_mono_pair_ok_iff] >>
  rpt conj_tac >> rpt gen_tac >>
  metis_tac [CL_whnfCoreBody_mono, CL_whnfBody_mono, CL_inferBody_mono,
    CL_defeqBody_mono, CL_inferBodyIO_mono, CL_mono_fns_ioView]
QED

(* Lean: ConLeche.pureFns_mono  Verify_Mono.lean:126 *)
Theorem CL_pureFns_mono:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num) (f':num).
    f <= f' ==> CL_FnsRefines (CL_pureFns mode eager env f) (CL_pureFns mode eager env f')
Proof
  metis_tac [CL_pureFns_mono_all]
QED
