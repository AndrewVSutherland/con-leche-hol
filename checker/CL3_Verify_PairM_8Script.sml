Theory CL3_Verify_PairM_8
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Core CLT3_Kernel_Env CLT3_Kernel_Error
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name CL_T3InstancesPairM CL_T3PairM CL_T3FEnvOk CL_T3TeleS
  CL_T3Triple CLT_Kernel_CoreDefs CLT_Kernel_ExprOps CLT_Kernel_Basis_Names CLT_Kernel_Level CLT3_Kernel_Name
  CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Verify_PairM_1 CL3_Verify_PairM_2 CL3_Verify_PairM_3 CL3_Verify_PairM_4
  CL3_Verify_PairM_5 CL3_Verify_PairM_6 CL3_Verify_PairM_7
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* ---- helpers (not in Lean: the projections of PairM binds are definitional there) ---- *)
fun CL_case_rands f ths =
  let
    val tms = List.concat (map (find_terms TypeBase.is_case o concl) ths)
    val tys = map (fn t => type_of (#2 (TypeBase.dest_case t))) tms
    fun opname ty = let val {Thy, Tyop, ...} = dest_thy_type ty in Thy ^ "$" ^ Tyop end
    fun dedup seen [] = []
      | dedup seen (ty :: r) =
          if Lib.mem (opname ty) seen then dedup seen r else ty :: dedup (opname ty :: seen) r
  in
    ISPEC f COND_RAND :: map (ISPEC f o TypeBase.case_rand_of) (dedup [] tys)
  end;

Theorem CL_pairFns_PairM_app[local]:
  (CL_pairFns_PairM r1 r2).whnfCore c d e = (r1.whnfCore c d e, r2.whnfCore c d e) /\
  (CL_pairFns_PairM r1 r2).whnf d e = (r1.whnf d e, r2.whnf d e) /\
  (CL_pairFns_PairM r1 r2).infer d e = (r1.infer d e, r2.infer d e) /\
  (CL_pairFns_PairM r1 r2).defeq d a b = (r1.defeq d a b, r2.defeq d a b) /\
  (CL_pairFns_PairM r1 r2).defeqE d a b = (r1.defeqE d a b, r2.defeqE d a b) /\
  (CL_pairFns_PairM r1 r2).inferIO d e = (r1.inferIO d e, r2.inferIO d e)
Proof
  simp [CL_pairFns_PairM_def]
QED

(* The theories CL3_Verify_PairM_2..7 may not have CL3_Verify_PairM_1
   among their ancestors, in which case CL_FnsRel_PairM / CL_pairFns_PairM occur in their theorems as free
   variables; CL_fix instantiates such variables with the constants (a no-op when they are constants). *)
fun CL_fix th =
  let
    fun sub c = let val (n, ty) = (fst (dest_const c), type_of c) in mk_var (n, ty) |-> c end
  in
    INST [sub ``CL_FnsRel_PairM``, sub ``CL_pairFns_PairM``] th
  end;

val CL_fstC = ``FST : 'x # 'y -> 'x``;
val CL_sndC = ``SND : 'x # 'y -> 'y``;
(* the projection lemmas of the earlier levels (Lean's fst_core4 / snd_core4 cascade) *)
val CL_fst_ths =
  [CL_liftFueled_fst_proj_PairM, CL_iotaCertsFull_fst_PairM, CL_defEqList_fst_PairM,
   CL_defeqBindersInner_fst_PairM, CL_defeqDomain_fst_PairM, CL_defeqBinders_fst_PairM,
   CL_iotaIndexOk_fst_PairM, CL_defeqArg_fst_PairM, CL_defeqSpine_fst_PairM,
   CL_formerNeverZeroAt_fst_proj_PairM, CL_iotaCase3At_fst_proj_PairM, CL_familyNeverZeroAt_fst_proj_PairM,
   CL_iotaCaseAt_fst_proj_PairM, CL_reduceNat_fst_proj_PairM, CL_ensureSort_fst_proj_PairM,
   CL_projGuardSort_fst_proj_PairM, CL_checkProjGuard_fst_proj_PairM, CL_checkProjGuardI_fst_proj_PairM,
   CL_proofIrrel_fst_proj_PairM, CL_propIrrel_fst_proj_PairM, CL_structEtaCertWith_fst_proj_PairM,
   CL_etaCert_fst_proj_PairM, CL_structEtaFull_fst_proj_PairM, CL_structEtaExpand_fst_proj_PairM,
   CL_structEtaCert_fst_proj_PairM, CL_isPropType_fst_proj_PairM, CL_unitLikeLoop_fst_proj_PairM,
   CL_structUnitCert_fst_proj_PairM, CL_majorToCtor_fst_proj_PairM, CL_litMajorToCtor_fst_proj_PairM,
   CL_prepareMajor_fst_proj_PairM, CL_projLitToCtor_fst_proj_PairM, CL_stuckIrrel_fst_proj_PairM,
   CL_iotaRec_fst_proj_PairM, CL_reduceProjCore_fst_proj_PairM, CL_quickDefEq_fst_proj_PairM,
   CL_defeqOffset_fst_proj_PairM, CL_tryUnfoldProjApp_fst_proj_PairM, CL_deltaQuick_fst_proj_PairM,
   CL_lazyDeltaStep_fst_proj_PairM, CL_lazyDeltaReduction_fst_proj_PairM,
   CL_lazyDeltaProjReduction_fst_proj_PairM, CL_defeqProjPair_fst_proj_PairM];
val CL_fst_ths = map CL_fix CL_fst_ths;
val CL_snd_ths =
  [CL_liftFueled_snd_proj_PairM, CL_iotaCertsFull_snd_PairM, CL_defEqList_snd_PairM,
   CL_defeqBindersInner_snd_PairM, CL_defeqDomain_snd_PairM, CL_defeqBinders_snd_PairM,
   CL_iotaIndexOk_snd_PairM, CL_defeqArg_snd_PairM, CL_defeqSpine_snd_PairM,
   CL_formerNeverZeroAt_snd_proj_PairM, CL_iotaCase3At_snd_proj_PairM, CL_familyNeverZeroAt_snd_proj_PairM,
   CL_iotaCaseAt_snd_proj_PairM, CL_reduceNat_snd_proj_PairM, CL_ensureSort_snd_proj_PairM,
   CL_projGuardSort_snd_proj_PairM, CL_checkProjGuard_snd_proj_PairM, CL_checkProjGuardI_snd_proj_PairM,
   CL_proofIrrel_snd_proj_PairM, CL_propIrrel_snd_proj_PairM, CL_structEtaCertWith_snd_proj_PairM,
   CL_etaCert_snd_proj_PairM, CL_structEtaFull_snd_proj_PairM, CL_structEtaExpand_snd_proj_PairM,
   CL_structEtaCert_snd_proj_PairM, CL_isPropType_snd_proj_PairM, CL_unitLikeLoop_snd_proj_PairM,
   CL_structUnitCert_snd_proj_PairM, CL_majorToCtor_snd_proj_PairM, CL_litMajorToCtor_snd_proj_PairM,
   CL_prepareMajor_snd_proj_PairM, CL_projLitToCtor_snd_proj_PairM, CL_stuckIrrel_snd_proj_PairM,
   CL_iotaRec_snd_proj_PairM, CL_reduceProjCore_snd_proj_PairM, CL_quickDefEq_snd_proj_PairM,
   CL_defeqOffset_snd_proj_PairM, CL_tryUnfoldProjApp_snd_proj_PairM, CL_deltaQuick_snd_proj_PairM,
   CL_lazyDeltaStep_snd_proj_PairM, CL_lazyDeltaReduction_snd_proj_PairM,
   CL_lazyDeltaProjReduction_snd_proj_PairM];
val CL_snd_ths = map CL_fix CL_snd_ths;

(* push the projection f through the PairM body pdef and rewrite the callees with ths *)
fun CL_proj_simp f pdef cdef ths =
  simp ([pdef, cdef, CL_PairM_bind_def, CL_PairM_pure_def, CL_PairM_throw_def, CL_pairFns_PairM_app, LET_THM] @
        ths @ CL_case_rands f [pdef]);

(* Lean: ConLeche.defeqProjPair_snd_proj  Verify_PairM.lean:1279 *)
Theorem CL_defeqProjPair_snd_proj_PairM:
  !(mode:CL_CheckMode) (r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(env:CL_Env) (d:num) (a:CL_Expr) (b:CL_Expr).
       SND (CL_defeqProjPair_PairM mode (CL_pairFns_PairM r1 r2) env d a b) =
         CL_defeqProjPair_CheckM mode r2 env d a b)
Proof
  rpt strip_tac >> Cases_on ‘a’ >> Cases_on ‘b’ >>
  CL_proj_simp CL_sndC CL_defeqProjPair_PairM_def CL_defeqProjPair_CheckM_def CL_snd_ths
QED

(* Lean: ConLeche.defeqStuck_fst_proj  Verify_PairM.lean:1285 *)
Theorem CL_defeqStuck_fst_proj_PairM:
  !(mode:CL_CheckMode) (r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(env:CL_Env) (d:num) (a:CL_Expr) (b:CL_Expr).
       FST (CL_defeqStuck_PairM mode (CL_pairFns_PairM r1 r2) env d a b) =
         CL_defeqStuck_CheckM mode r1 env d a b)
Proof
  rpt strip_tac >> Cases_on ‘a’ >> Cases_on ‘b’ >>
  CL_proj_simp CL_fstC CL_defeqStuck_PairM_def CL_defeqStuck_CheckM_def CL_fst_ths
QED

(* Lean: ConLeche.defeqStuck_snd_proj  Verify_PairM.lean:1291 *)
Theorem CL_defeqStuck_snd_proj_PairM:
  !(mode:CL_CheckMode) (r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(env:CL_Env) (d:num) (a:CL_Expr) (b:CL_Expr).
       SND (CL_defeqStuck_PairM mode (CL_pairFns_PairM r1 r2) env d a b) =
         CL_defeqStuck_CheckM mode r2 env d a b)
Proof
  rpt strip_tac >> Cases_on ‘a’ >> Cases_on ‘b’ >>
  CL_proj_simp CL_sndC CL_defeqStuck_PairM_def CL_defeqStuck_CheckM_def CL_snd_ths
QED

(* Lean: ConLeche.whnfCoreBody_fst_proj  Verify_PairM.lean:1421 *)
Theorem CL_whnfCoreBody_fst_proj_PairM:
  !(mode:CL_CheckMode) (r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(env:CL_Env) (c:bool) (d:num) (e:CL_Expr).
       FST (CL_whnfCoreBody_PairM mode (CL_pairFns_PairM r1 r2) env c d e) =
         CL_whnfCoreBody_CheckM mode r1 env c d e)
Proof
  rpt strip_tac >> Cases_on ‘e’ >>
  CL_proj_simp CL_fstC CL_whnfCoreBody_PairM_def CL_whnfCoreBody_CheckM_def CL_fst_ths
QED

(* Lean: ConLeche.whnfCoreBody_snd_proj  Verify_PairM.lean:1427 *)
Theorem CL_whnfCoreBody_snd_proj_PairM:
  !(mode:CL_CheckMode) (r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(env:CL_Env) (c:bool) (d:num) (e:CL_Expr).
       SND (CL_whnfCoreBody_PairM mode (CL_pairFns_PairM r1 r2) env c d e) =
         CL_whnfCoreBody_CheckM mode r2 env c d e)
Proof
  rpt strip_tac >> Cases_on ‘e’ >>
  CL_proj_simp CL_sndC CL_whnfCoreBody_PairM_def CL_whnfCoreBody_CheckM_def CL_snd_ths
QED

(* Lean: ConLeche.whnfStep_fst_proj  Verify_PairM.lean:1438 *)
Theorem CL_whnfStep_fst_proj_PairM:
  !(r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(env:CL_Env) (d:num) (k:CL_Expr -> (CL_CheckError, CL_Expr) CL_Except # (CL_CheckError, CL_Expr) CL_Except).
       (!(a0:CL_Expr). CL_PairM_ok (k a0)) ==>
       (!(k1:CL_Expr -> (CL_CheckError, CL_Expr) CL_Except).
          (!(e:CL_Expr). FST (k e) = k1 e) ==>
          (!(e:CL_Expr).
             FST (CL_whnfStep_PairM (CL_pairFns_PairM r1 r2) env d k e) = CL_whnfStep_CheckM r1 env d k1 e)))
Proof
  rpt strip_tac >>
  CL_proj_simp CL_fstC CL_whnfStep_PairM_def CL_whnfStep_CheckM_def CL_fst_ths
QED

(* Lean: ConLeche.whnfStep_snd_proj  Verify_PairM.lean:1445 *)
Theorem CL_whnfStep_snd_proj_PairM:
  !(r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(env:CL_Env) (d:num) (k:CL_Expr -> (CL_CheckError, CL_Expr) CL_Except # (CL_CheckError, CL_Expr) CL_Except).
       (!(a0:CL_Expr). CL_PairM_ok (k a0)) ==>
       (!(k2:CL_Expr -> (CL_CheckError, CL_Expr) CL_Except).
          (!(e:CL_Expr). SND (k e) = k2 e) ==>
          (!(e:CL_Expr).
             SND (CL_whnfStep_PairM (CL_pairFns_PairM r1 r2) env d k e) = CL_whnfStep_CheckM r2 env d k2 e)))
Proof
  rpt strip_tac >>
  CL_proj_simp CL_sndC CL_whnfStep_PairM_def CL_whnfStep_CheckM_def CL_snd_ths
QED

(* Lean: ConLeche.whnfLoop_fst_proj  Verify_PairM.lean:1452 *)
Theorem CL_whnfLoop_fst_proj_PairM:
  !(r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(env:CL_Env) (d:num) (n:num) (e:CL_Expr).
       FST (CL_whnfLoop_PairM (CL_pairFns_PairM r1 r2) env d n e) = CL_whnfLoop_CheckM r1 env d n e)
Proof
  rpt gen_tac >> strip_tac >> gen_tac >> gen_tac >> Induct
  >- simp [CL_whnfLoop_PairM_def, CL_whnfLoop_CheckM_def, CL_PairM_throw_def] >>
  simp [CL_whnfLoop_PairM_def, CL_whnfLoop_CheckM_def] >>
  CL_proj_simp CL_fstC CL_whnfStep_PairM_def CL_whnfStep_CheckM_def CL_fst_ths
QED

(* Lean: ConLeche.whnfLoop_snd_proj  Verify_PairM.lean:1459 *)
Theorem CL_whnfLoop_snd_proj_PairM:
  !(r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(env:CL_Env) (d:num) (n:num) (e:CL_Expr).
       SND (CL_whnfLoop_PairM (CL_pairFns_PairM r1 r2) env d n e) = CL_whnfLoop_CheckM r2 env d n e)
Proof
  rpt gen_tac >> strip_tac >> gen_tac >> gen_tac >> Induct
  >- simp [CL_whnfLoop_PairM_def, CL_whnfLoop_CheckM_def, CL_PairM_throw_def] >>
  simp [CL_whnfLoop_PairM_def, CL_whnfLoop_CheckM_def] >>
  CL_proj_simp CL_sndC CL_whnfStep_PairM_def CL_whnfStep_CheckM_def CL_snd_ths
QED

(* Lean: ConLeche.whnfBody_fst_proj  Verify_PairM.lean:1466 *)
Theorem CL_whnfBody_fst_proj_PairM:
  !(r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(env:CL_Env) (d:num) (e:CL_Expr).
       FST (CL_whnfBody_PairM (CL_pairFns_PairM r1 r2) env d e) = CL_whnfBody_CheckM r1 env d e)
Proof
  simp [CL_whnfBody_PairM_def, CL_whnfBody_CheckM_def, CL_whnfLoop_fst_proj_PairM]
QED

(* Lean: ConLeche.whnfBody_snd_proj  Verify_PairM.lean:1471 *)
Theorem CL_whnfBody_snd_proj_PairM:
  !(r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(env:CL_Env) (d:num) (e:CL_Expr).
       SND (CL_whnfBody_PairM (CL_pairFns_PairM r1 r2) env d e) = CL_whnfBody_CheckM r2 env d e)
Proof
  simp [CL_whnfBody_PairM_def, CL_whnfBody_CheckM_def, CL_whnfLoop_snd_proj_PairM]
QED

(* Lean: ConLeche.inferBody_fst_proj  Verify_PairM.lean:1476 *)
Theorem CL_inferBody_fst_proj_PairM:
  !(r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(env:CL_Env) (d:num) (e:CL_Expr).
       FST (CL_inferBody_PairM (CL_pairFns_PairM r1 r2) env d e) = CL_inferBody_CheckM r1 env d e)
Proof
  rpt strip_tac >> Cases_on ‘e’ >> TRY (rename1 ‘CL_Expr_lit l’ >> Cases_on ‘l’) >>
  CL_proj_simp CL_fstC CL_inferBody_PairM_def CL_inferBody_CheckM_def CL_fst_ths
QED

(* Lean: ConLeche.inferBody_snd_proj  Verify_PairM.lean:1482 *)
Theorem CL_inferBody_snd_proj_PairM:
  !(r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(env:CL_Env) (d:num) (e:CL_Expr).
       SND (CL_inferBody_PairM (CL_pairFns_PairM r1 r2) env d e) = CL_inferBody_CheckM r2 env d e)
Proof
  rpt strip_tac >> Cases_on ‘e’ >> TRY (rename1 ‘CL_Expr_lit l’ >> Cases_on ‘l’) >>
  CL_proj_simp CL_sndC CL_inferBody_PairM_def CL_inferBody_CheckM_def CL_snd_ths
QED

(* Lean: ConLeche.inferBodyIO_fst_proj  Verify_PairM.lean:1493 *)
Theorem CL_inferBodyIO_fst_proj_PairM:
  !(r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(env:CL_Env) (d:num) (e:CL_Expr).
       FST (CL_inferBodyIO_PairM (CL_pairFns_PairM r1 r2) env d e) = CL_inferBodyIO_CheckM r1 env d e)
Proof
  rpt strip_tac >> Cases_on ‘e’ >> TRY (rename1 ‘CL_Expr_lit l’ >> Cases_on ‘l’) >>
  CL_proj_simp CL_fstC CL_inferBodyIO_PairM_def CL_inferBodyIO_CheckM_def CL_fst_ths
QED
