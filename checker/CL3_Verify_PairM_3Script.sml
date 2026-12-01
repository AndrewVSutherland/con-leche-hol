Theory CL3_Verify_PairM_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Core CLT3_Kernel_Env CLT3_Kernel_Error
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name CL_T3InstancesPairM CL_T3PairM CL_T3FEnvOk CL_T3TeleS
  CL_T3Triple CLT_Kernel_ExprOps CLT_Kernel_CoreDefs CLT_Kernel_PropWhen CLT_Kernel_Level
  CLT_Kernel_Basis_Names CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Verify_PairM_1 CL3_Verify_PairM_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());


(* helper ML: projections pushed through case/if; lemmas of theories without
   CL3_Verify_PairM_1 among their ancestors (so with CL_FnsRel_PairM / CL_pairFns_PairM free) instantiated *)
val fnsrel_v = mk_var ("CL_FnsRel_PairM", ``:CL_CoreFns_CheckM -> CL_CoreFns_CheckM -> bool``);
val pairfns_v = mk_var ("CL_pairFns_PairM", ``:CL_CoreFns_CheckM -> CL_CoreFns_CheckM -> CL_CoreFns_PairM``);
fun fx th = INST [fnsrel_v |-> ``CL_FnsRel_PairM``, pairfns_v |-> ``CL_pairFns_PairM``] th;
fun rnd ty = let val th = SPEC_ALL (TypeBase.case_rand_of ty)
                 val f = rator (lhs (concl th))
                 val g = GEN f th
             in [ISPEC ``FST:'zz1 # 'zz2 -> 'zz1`` g, ISPEC ``SND:'zz1 # 'zz2 -> 'zz2`` g] end;
val rands = List.concat (map rnd [``:'a option``, ``:bool``, ``:'a # 'b``, ``:CL_Expr``, ``:CL_ConstantInfo``,
                                  ``:'a list``]);

Theorem pairFns_fields[local]:
  (CL_pairFns_PairM r1 r2).whnf = (\d e. (r1.whnf d e, r2.whnf d e)) /\
  (CL_pairFns_PairM r1 r2).inferIO = (\d e. (r1.inferIO d e, r2.inferIO d e)) /\
  (CL_pairFns_PairM r1 r2).whnfCore c d e = (r1.whnfCore c d e, r2.whnfCore c d e) /\
  (CL_pairFns_PairM r1 r2).infer d e = (r1.infer d e, r2.infer d e) /\
  (CL_pairFns_PairM r1 r2).defeq d a b = (r1.defeq d a b, r2.defeq d a b) /\
  (CL_pairFns_PairM r1 r2).defeqE d a b = (r1.defeqE d a b, r2.defeqE d a b)
Proof
  simp [CL_pairFns_PairM_def, FUN_EQ_THM]
QED

fun proj_tac defs lemmas =
  asm_simp_tac (srw_ss()) ([CL_PairM_bind_def, CL_PairM_pure_def, CL_PairM_throw_def, pairFns_fields] @ map (PURE_REWRITE_RULE [pairFns_fields]) (defs @ map fx lemmas) @ rands);

(* Lean: ConLeche.formerSortLoop_snd  Verify_PairM.lean:414 *)
Theorem CL_formerSortLoop_snd_PairM:
  !(wh:num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except # (CL_CheckError, CL_Expr) CL_Except).
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (wh a0 a1)) ==>
    (!(wh':num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except).
       (!(d:num) (e:CL_Expr). SND (wh d e) = wh' d e) ==>
       (!(d:num) (n:num) (e:CL_Expr).
          SND (CL_formerSortLoop_PairM wh d n e) = CL_formerSortLoop_CheckM wh' d n e))
Proof
  rpt strip_tac >> qid_spec_tac `e` >> qid_spec_tac `d` >> Induct_on `n` >>
  simp [Once CL_formerSortLoop_PairM_def, Once CL_formerSortLoop_CheckM_def,
        CL_PairM_bind_def] >>
  rpt gen_tac >> AP_TERM_TAC >> simp [FUN_EQ_THM] >>
  gen_tac >> CASE_TAC >> simp [CL_PairM_pure_def]
QED


Theorem loop_fst[local]:
  CL_FnsRel_PairM r1 r2 ==>
  FST (CL_formerSortLoop_PairM (\d e. (r1.whnf d e, r2.whnf d e)) d n e) = CL_formerSortLoop_CheckM r1.whnf d n e
Proof
  rpt strip_tac >> irule (fx CL_formerSortLoop_fst_PairM) >> fs [CL_FnsRel_PairM_def]
QED

Theorem loop_snd[local]:
  CL_FnsRel_PairM r1 r2 ==>
  SND (CL_formerSortLoop_PairM (\d e. (r1.whnf d e, r2.whnf d e)) d n e) = CL_formerSortLoop_CheckM r2.whnf d n e
Proof
  rpt strip_tac >> irule CL_formerSortLoop_snd_PairM >> fs [CL_FnsRel_PairM_def]
QED

(* Lean: ConLeche.formerNeverZeroAt_snd_proj  Verify_PairM.lean:430 *)
Theorem CL_formerNeverZeroAt_snd_proj_PairM:
  !(r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(cvT:CL_ConstantVal) (caps:CL_IndCaps) (us:CL_Level list).
       SND (CL_formerNeverZeroAt_PairM (CL_pairFns_PairM r1 r2).whnf cvT caps us) =
         CL_formerNeverZeroAt_CheckM r2.whnf cvT caps us)
Proof
  rpt strip_tac >>
  proj_tac [CL_formerNeverZeroAt_PairM_def, CL_formerNeverZeroAt_CheckM_def, loop_snd] []
QED

(* Lean: ConLeche.iotaCase3At_snd_proj  Verify_PairM.lean:440 *)
Theorem CL_iotaCase3At_snd_proj_PairM:
  !(r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(findQ:CL_Name -> CL_ConstantInfo option) (isK:bool) (induct:CL_Name) (us:CL_Level list).
       SND (CL_iotaCase3At_PairM (CL_pairFns_PairM r1 r2).whnf findQ isK induct us) =
         CL_iotaCase3At_CheckM r2.whnf findQ isK induct us)
Proof
  rpt strip_tac >>
  proj_tac [CL_iotaCase3At_PairM_def, CL_iotaCase3At_CheckM_def, CL_formerNeverZeroAt_snd_proj_PairM] []
QED

(* Lean: ConLeche.familyNeverZeroAt_snd_proj  Verify_PairM.lean:454 *)
Theorem CL_familyNeverZeroAt_snd_proj_PairM:
  !(r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(cvT:CL_ConstantVal) (caps:CL_IndCaps) (us:CL_Level list).
       SND (CL_familyNeverZeroAt_PairM (CL_pairFns_PairM r1 r2).whnf cvT caps us) =
         CL_familyNeverZeroAt_CheckM r2.whnf cvT caps us)
Proof
  rpt strip_tac >>
  proj_tac [CL_familyNeverZeroAt_PairM_def, CL_familyNeverZeroAt_CheckM_def, CL_formerNeverZeroAt_snd_proj_PairM] []
QED

(* Lean: ConLeche.iotaCaseAt_snd_proj  Verify_PairM.lean:462 *)
Theorem CL_iotaCaseAt_snd_proj_PairM:
  !(r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(findQ:CL_Name -> CL_ConstantInfo option) (isK:bool) (induct:CL_Name) (us:CL_Level list).
       SND (CL_iotaCaseAt_PairM (CL_pairFns_PairM r1 r2).whnf findQ isK induct us) =
         CL_iotaCaseAt_CheckM r2.whnf findQ isK induct us)
Proof
  rpt strip_tac >>
  proj_tac [CL_iotaCaseAt_PairM_def, CL_iotaCaseAt_CheckM_def, CL_iotaCase3At_snd_proj_PairM] []
QED

(* Lean: ConLeche.reduceNat_fst_proj  Verify_PairM.lean:515 *)
Theorem CL_reduceNat_fst_proj_PairM:
  !(r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(env:CL_Env) (d:num) (e:CL_Expr).
       FST (CL_reduceNat_PairM (CL_pairFns_PairM r1 r2) env d e) = CL_reduceNat_CheckM r1 env d e)
Proof
  rpt strip_tac >> Cases_on `e` >> TRY (rename1 `CL_Expr_app f a` >> Cases_on `f`) >>
  TRY (rename1 `CL_Expr_app (CL_Expr_app g b) a` >> Cases_on `g`) >>
  TRY (rename1 `CL_Expr_const _ ls` >> Cases_on `ls`) >>
  proj_tac [CL_reduceNat_PairM_def, CL_reduceNat_CheckM_def] [CL_liftFueled_fst_proj_PairM]
QED

(* Lean: ConLeche.reduceNat_snd_proj  Verify_PairM.lean:521 *)
Theorem CL_reduceNat_snd_proj_PairM:
  !(r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(env:CL_Env) (d:num) (e:CL_Expr).
       SND (CL_reduceNat_PairM (CL_pairFns_PairM r1 r2) env d e) = CL_reduceNat_CheckM r2 env d e)
Proof
  rpt strip_tac >> Cases_on `e` >> TRY (rename1 `CL_Expr_app f a` >> Cases_on `f`) >>
  TRY (rename1 `CL_Expr_app (CL_Expr_app g b) a` >> Cases_on `g`) >>
  TRY (rename1 `CL_Expr_const _ ls` >> Cases_on `ls`) >>
  proj_tac [CL_reduceNat_PairM_def, CL_reduceNat_CheckM_def] [CL_liftFueled_snd_proj_PairM]
QED

(* Lean: ConLeche.ensureSort_fst_proj  Verify_PairM.lean:527 *)
Theorem CL_ensureSort_fst_proj_PairM:
  !(r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(env:CL_Env) (d:num) (e:CL_Expr).
       FST (CL_ensureSort_PairM (CL_pairFns_PairM r1 r2) env d e) = CL_ensureSort_CheckM r1 env d e)
Proof
  rpt strip_tac >>
  proj_tac [CL_ensureSort_PairM_def, CL_ensureSort_CheckM_def] [CL_liftFueled_fst_proj_PairM]
QED

(* Lean: ConLeche.ensureSort_snd_proj  Verify_PairM.lean:533 *)
Theorem CL_ensureSort_snd_proj_PairM:
  !(r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(env:CL_Env) (d:num) (e:CL_Expr).
       SND (CL_ensureSort_PairM (CL_pairFns_PairM r1 r2) env d e) = CL_ensureSort_CheckM r2 env d e)
Proof
  rpt strip_tac >>
  proj_tac [CL_ensureSort_PairM_def, CL_ensureSort_CheckM_def] [CL_liftFueled_snd_proj_PairM]
QED

(* Lean: ConLeche.checkGuardRows_fst  Verify_PairM.lean:539 *)
Theorem CL_checkGuardRows_fst_PairM:
  !(guardSort:CL_Level) (inf:num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except # (CL_CheckError, CL_Expr) CL_Except).
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (inf a0 a1)) ==>
    (!(wh:num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except # (CL_CheckError, CL_Expr) CL_Except).
       (!(a0:num) (a1:CL_Expr). CL_PairM_ok (wh a0 a1)) ==>
       (!(inf1:num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except) (wh1:num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except).
          (!(d:num) (e:CL_Expr). FST (inf d e) = inf1 d e) ==>
          (!(d:num) (e:CL_Expr). FST (wh d e) = wh1 d e) ==>
          (!(rows:(num # CL_Expr) list).
             FST (CL_checkGuardRows_PairM inf wh guardSort rows) =
               CL_checkGuardRows_CheckM inf1 wh1 guardSort rows)))
Proof
  rpt strip_tac >> Induct_on `rows`
  >- simp [CL_checkGuardRows_PairM_def, CL_checkGuardRows_CheckM_def,
           CL_PairM_pure_def] >>
  Cases_on `h` >>
  simp [Once CL_checkGuardRows_PairM_def, Once CL_checkGuardRows_CheckM_def,
        CL_PairM_bind_def] >>
  AP_TERM_TAC >> simp [FUN_EQ_THM] >> gen_tac >>
  simp [CL_PairM_bind_def] >>
  AP_TERM_TAC >> simp [FUN_EQ_THM] >> gen_tac >> CASE_TAC >>
  simp [CL_PairM_throw_def, CL_PairM_bind_def, CL_Except_bind_simps] >>
  IF_CASES_TAC >> simp [CL_PairM_bind_def, CL_PairM_throw_def, CL_Except_bind_simps]
QED

(* Lean: ConLeche.checkGuardRows_snd  Verify_PairM.lean:556 *)
Theorem CL_checkGuardRows_snd_PairM:
  !(guardSort:CL_Level) (inf:num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except # (CL_CheckError, CL_Expr) CL_Except).
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (inf a0 a1)) ==>
    (!(wh:num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except # (CL_CheckError, CL_Expr) CL_Except).
       (!(a0:num) (a1:CL_Expr). CL_PairM_ok (wh a0 a1)) ==>
       (!(inf2:num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except) (wh2:num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except).
          (!(d:num) (e:CL_Expr). SND (inf d e) = inf2 d e) ==>
          (!(d:num) (e:CL_Expr). SND (wh d e) = wh2 d e) ==>
          (!(rows:(num # CL_Expr) list).
             SND (CL_checkGuardRows_PairM inf wh guardSort rows) =
               CL_checkGuardRows_CheckM inf2 wh2 guardSort rows)))
Proof
  rpt strip_tac >> Induct_on `rows`
  >- simp [CL_checkGuardRows_PairM_def, CL_checkGuardRows_CheckM_def,
           CL_PairM_pure_def] >>
  Cases_on `h` >>
  simp [Once CL_checkGuardRows_PairM_def, Once CL_checkGuardRows_CheckM_def,
        CL_PairM_bind_def] >>
  AP_TERM_TAC >> simp [FUN_EQ_THM] >> gen_tac >>
  simp [CL_PairM_bind_def] >>
  AP_TERM_TAC >> simp [FUN_EQ_THM] >> gen_tac >> CASE_TAC >>
  simp [CL_PairM_throw_def, CL_PairM_bind_def, CL_Except_bind_simps] >>
  IF_CASES_TAC >> simp [CL_PairM_bind_def, CL_PairM_throw_def, CL_Except_bind_simps]
QED

(* Lean: ConLeche.projGuardSort_fst_proj  Verify_PairM.lean:573 *)
Theorem CL_projGuardSort_fst_proj_PairM:
  !(r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(cvT:CL_ConstantVal) (caps:CL_IndCaps) (us:CL_Level list).
       FST (CL_projGuardSort_PairM (CL_pairFns_PairM r1 r2).whnf cvT caps us) =
         CL_projGuardSort_CheckM r1.whnf cvT caps us)
Proof
  rpt strip_tac >>
  proj_tac [CL_projGuardSort_PairM_def, CL_projGuardSort_CheckM_def, loop_fst] []
QED

Theorem rows_fst[local]:
  CL_FnsRel_PairM r1 r2 ==>
  FST (CL_checkGuardRows_PairM (\d e. (r1.inferIO d e, r2.inferIO d e)) (\d e. (r1.whnf d e, r2.whnf d e)) g rows) =
  CL_checkGuardRows_CheckM r1.inferIO r1.whnf g rows
Proof
  rpt strip_tac >> irule CL_checkGuardRows_fst_PairM >> fs [CL_FnsRel_PairM_def]
QED

(* Lean: ConLeche.checkProjGuard_fst_proj  Verify_PairM.lean:583 *)
Theorem CL_checkProjGuard_fst_proj_PairM:
  !(r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(env:CL_Env) (entry:CL_ProjEntry) (us:CL_Level list).
       FST
         (CL_checkProjGuard_PairM (CL_pairFns_PairM r1 r2).inferIO (CL_pairFns_PairM r1 r2).whnf env entry us) =
         CL_checkProjGuard_CheckM r1.inferIO r1.whnf env entry us)
Proof
  rpt strip_tac >>
  proj_tac [CL_checkProjGuard_PairM_def, CL_checkProjGuard_CheckM_def, CL_projGuardSort_fst_proj_PairM, rows_fst] []
QED

(* Lean: ConLeche.projGuardSort_snd_proj  Verify_PairM.lean:599 *)
Theorem CL_projGuardSort_snd_proj_PairM:
  !(r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(cvT:CL_ConstantVal) (caps:CL_IndCaps) (us:CL_Level list).
       SND (CL_projGuardSort_PairM (CL_pairFns_PairM r1 r2).whnf cvT caps us) =
         CL_projGuardSort_CheckM r2.whnf cvT caps us)
Proof
  rpt strip_tac >>
  proj_tac [CL_projGuardSort_PairM_def, CL_projGuardSort_CheckM_def, loop_snd] []
QED
