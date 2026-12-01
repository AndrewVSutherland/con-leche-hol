Theory CL3_Verify_PairM_7
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Core CLT3_Kernel_Env CLT3_Kernel_Error
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name CL_T3InstancesPairM CL_T3PairM CL_T3FEnvOk CL_T3TeleS
  CL_T3Triple CLT_Kernel_Level CLT_Kernel_CoreDefs CLT_Kernel_ExprOps CL3_Kernel_Core_1 CL3_Kernel_Core_2
  CL3_Kernel_CoreDefs_1 CL3_Verify_PairM_2 CL3_Verify_PairM_3 CL3_Verify_PairM_4 CL3_Verify_PairM_5
  CL3_Verify_PairM_6 CL3_Verify_PairM_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());


(* Helpers (untrusted, proved).  CL_FnsRel_PairM / CL_pairFns_PairM are the constants of CL3_Verify_PairM_1
   (added to Ancestors).  pm_fix: where an earlier theory does not have CL3_Verify_PairM_1 among its ancestors,
   its statements carry these two names as free variables; pm_fix instantiates them by the constants (a no-op
   when the statement already mentions the constants). *)
val pm_fix = fn th =>
  let
    fun c n = prim_mk_const {Thy = "CL3_Verify_PairM_1", Name = n}
    val s = List.mapPartial
              (fn v => let val n = fst (dest_var v) in
                         if n = "CL_pairFns_PairM" orelse n = "CL_FnsRel_PairM" then SOME (v |-> c n) else NONE
                       end) (free_vars (concl th))
  in INST s th end;

Theorem pm_fst_bind[local]:
  FST (CL_PairM_bind x f) = CL_Except_bind (FST x) (\a. FST (f a))
Proof
  simp [CL_PairM_bind_def]
QED

Theorem pm_snd_bind[local]:
  SND (CL_PairM_bind x f) = CL_Except_bind (SND x) (\a. SND (f a))
Proof
  simp [CL_PairM_bind_def]
QED

Theorem pm_pure[local]:
  FST (CL_PairM_pure a) = CL_Except_ok a /\ SND (CL_PairM_pure a) = CL_Except_ok a
Proof
  simp [CL_PairM_pure_def]
QED

Theorem pm_throw[local]:
  FST (CL_PairM_throw e) = CL_Except_error e /\ SND (CL_PairM_throw e) = CL_Except_error e
Proof
  simp [CL_PairM_throw_def]
QED

Theorem pm_if[local]:
  FST (if c then x else y) = (if c then FST x else FST y) /\
  SND (if c then x else y) = (if c then SND x else SND y)
Proof
  rw []
QED

Theorem pm_fields[local]:
  (CL_pairFns_PairM r1 r2).whnfCore c d e = (r1.whnfCore c d e, r2.whnfCore c d e) /\
  (CL_pairFns_PairM r1 r2).whnf d e = (r1.whnf d e, r2.whnf d e) /\
  (CL_pairFns_PairM r1 r2).infer d e = (r1.infer d e, r2.infer d e) /\
  (CL_pairFns_PairM r1 r2).defeq d a b = (r1.defeq d a b, r2.defeq d a b) /\
  (CL_pairFns_PairM r1 r2).defeqE d a b = (r1.defeqE d a b, r2.defeqE d a b) /\
  (CL_pairFns_PairM r1 r2).inferIO d e = (r1.inferIO d e, r2.inferIO d e)
Proof
  simp [CL_pairFns_PairM_def]
QED

val pm_rands =
  let
    fun at fq ty =
      let val th = SPEC_ALL (TypeBase.case_rand_of ty)
          val f = rator (lhs (concl th))
      in ISPEC fq (GEN f th) end
    val tys = [``:'a option``, ``:'a # 'b``, ``:CL_Expr``, ``:CL_DeltaStep``, ``:CL_LazyRes``, ``:'a list``,
               ``:CL_Literal``]
  in
    map (at ``FST : 'pa # 'pb -> 'pa``) tys @ map (at ``SND : 'pa # 'pb -> 'pb``) tys
  end;

val pm_ss =
  [pm_fst_bind, pm_snd_bind, pm_pure, pm_throw, pm_if, pm_fields] @ pm_rands @
  map pm_fix
    [CL_liftFueled_fst_proj_PairM, CL_liftFueled_snd_proj_PairM, CL_defeqBinders_fst_PairM,
     CL_defeqBinders_snd_PairM, CL_defeqSpine_fst_PairM, CL_defeqSpine_snd_PairM,
     CL_reduceNat_fst_proj_PairM, CL_reduceNat_snd_proj_PairM, CL_reduceProjCore_fst_proj_PairM,
     CL_reduceProjCore_snd_proj_PairM, CL_quickDefEq_fst_proj_PairM];

(* Lean: ConLeche.quickDefEq_snd_proj  Verify_PairM.lean:1190 *)
Theorem CL_quickDefEq_snd_proj_PairM:
  !(mode:CL_CheckMode) (r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(d:num) (a:CL_Expr) (b:CL_Expr).
       SND (CL_quickDefEq_PairM mode (CL_pairFns_PairM r1 r2) d a b) = CL_quickDefEq_CheckM mode r2 d a b)
Proof
  rpt strip_tac >>
  simp ([CL_quickDefEq_PairM_def, CL_quickDefEq_CheckM_def] @ pm_ss)
QED

(* Lean: ConLeche.defeqOffset_fst_proj  Verify_PairM.lean:1195 *)
Theorem CL_defeqOffset_fst_proj_PairM:
  !(r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(d:num) (a:CL_Expr) (b:CL_Expr).
       FST (CL_defeqOffset_PairM (CL_pairFns_PairM r1 r2) d a b) = CL_defeqOffset_CheckM r1 d a b)
Proof
  rpt strip_tac >>
  simp ([CL_defeqOffset_PairM_def, CL_defeqOffset_CheckM_def] @ pm_ss)
QED

(* Lean: ConLeche.defeqOffset_snd_proj  Verify_PairM.lean:1200 *)
Theorem CL_defeqOffset_snd_proj_PairM:
  !(r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(d:num) (a:CL_Expr) (b:CL_Expr).
       SND (CL_defeqOffset_PairM (CL_pairFns_PairM r1 r2) d a b) = CL_defeqOffset_CheckM r2 d a b)
Proof
  rpt strip_tac >>
  simp ([CL_defeqOffset_PairM_def, CL_defeqOffset_CheckM_def] @ pm_ss)
QED

(* Lean: ConLeche.tryUnfoldProjApp_fst_proj  Verify_PairM.lean:1205 *)
Theorem CL_tryUnfoldProjApp_fst_proj_PairM:
  !(r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(d:num) (e:CL_Expr).
       FST (CL_tryUnfoldProjApp_PairM (CL_pairFns_PairM r1 r2) d e) = CL_tryUnfoldProjApp_CheckM r1 d e)
Proof
  rpt strip_tac >>
  simp ([CL_tryUnfoldProjApp_PairM_def, CL_tryUnfoldProjApp_CheckM_def] @ pm_ss)
QED

(* Lean: ConLeche.tryUnfoldProjApp_snd_proj  Verify_PairM.lean:1210 *)
Theorem CL_tryUnfoldProjApp_snd_proj_PairM:
  !(r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(d:num) (e:CL_Expr).
       SND (CL_tryUnfoldProjApp_PairM (CL_pairFns_PairM r1 r2) d e) = CL_tryUnfoldProjApp_CheckM r2 d e)
Proof
  rpt strip_tac >>
  simp ([CL_tryUnfoldProjApp_PairM_def, CL_tryUnfoldProjApp_CheckM_def] @ pm_ss)
QED

(* Lean: ConLeche.deltaQuick_fst_proj  Verify_PairM.lean:1215 *)
Theorem CL_deltaQuick_fst_proj_PairM:
  !(mode:CL_CheckMode) (r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(d:num) (a:CL_Expr) (b:CL_Expr).
       FST (CL_deltaQuick_PairM mode (CL_pairFns_PairM r1 r2) d a b) = CL_deltaQuick_CheckM mode r1 d a b)
Proof
  rpt strip_tac >>
  simp ([CL_deltaQuick_PairM_def, CL_deltaQuick_CheckM_def] @ pm_ss)
QED

(* Lean: ConLeche.deltaQuick_snd_proj  Verify_PairM.lean:1220 *)
Theorem CL_deltaQuick_snd_proj_PairM:
  !(mode:CL_CheckMode) (r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(d:num) (a:CL_Expr) (b:CL_Expr).
       SND (CL_deltaQuick_PairM mode (CL_pairFns_PairM r1 r2) d a b) = CL_deltaQuick_CheckM mode r2 d a b)
Proof
  rpt strip_tac >>
  simp ([CL_deltaQuick_PairM_def, CL_deltaQuick_CheckM_def, CL_quickDefEq_snd_proj_PairM] @ pm_ss)
QED

(* Lean: ConLeche.lazyDeltaStep_fst_proj  Verify_PairM.lean:1225 *)
Theorem CL_lazyDeltaStep_fst_proj_PairM:
  !(mode:CL_CheckMode) (r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(env:CL_Env) (d:num) (a:CL_Expr) (b:CL_Expr).
       FST (CL_lazyDeltaStep_PairM mode (CL_pairFns_PairM r1 r2) env d a b) =
         CL_lazyDeltaStep_CheckM mode r1 env d a b)
Proof
  rpt strip_tac >>
  simp ([CL_lazyDeltaStep_PairM_def, CL_lazyDeltaStep_CheckM_def, CL_deltaQuick_fst_proj_PairM, CL_tryUnfoldProjApp_fst_proj_PairM] @ pm_ss)
QED

(* Lean: ConLeche.lazyDeltaStep_snd_proj  Verify_PairM.lean:1231 *)
Theorem CL_lazyDeltaStep_snd_proj_PairM:
  !(mode:CL_CheckMode) (r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(env:CL_Env) (d:num) (a:CL_Expr) (b:CL_Expr).
       SND (CL_lazyDeltaStep_PairM mode (CL_pairFns_PairM r1 r2) env d a b) =
         CL_lazyDeltaStep_CheckM mode r2 env d a b)
Proof
  rpt strip_tac >>
  simp ([CL_lazyDeltaStep_PairM_def, CL_lazyDeltaStep_CheckM_def, CL_deltaQuick_snd_proj_PairM, CL_tryUnfoldProjApp_snd_proj_PairM] @ pm_ss)
QED

(* Lean: ConLeche.lazyDeltaReduction_fst_proj  Verify_PairM.lean:1237 *)
Theorem CL_lazyDeltaReduction_fst_proj_PairM:
  !(mode:CL_CheckMode) (eager:bool) (r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(env:CL_Env) (d:num) (n:num) (a:CL_Expr) (b:CL_Expr).
       FST (CL_lazyDeltaReduction_PairM mode eager (CL_pairFns_PairM r1 r2) env d n a b) =
         CL_lazyDeltaReduction_CheckM mode eager r1 env d n a b)
Proof
  rpt gen_tac >> strip_tac >> ntac 2 gen_tac >> Induct_on ‘n’ >>
  simp ([CL_lazyDeltaReduction_PairM_def, CL_lazyDeltaReduction_CheckM_def, CL_lazyDeltaStep_fst_proj_PairM, CL_defeqOffset_fst_proj_PairM] @ pm_ss)
QED

(* Lean: ConLeche.lazyDeltaReduction_snd_proj  Verify_PairM.lean:1246 *)
Theorem CL_lazyDeltaReduction_snd_proj_PairM:
  !(mode:CL_CheckMode) (eager:bool) (r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(env:CL_Env) (d:num) (n:num) (a:CL_Expr) (b:CL_Expr).
       SND (CL_lazyDeltaReduction_PairM mode eager (CL_pairFns_PairM r1 r2) env d n a b) =
         CL_lazyDeltaReduction_CheckM mode eager r2 env d n a b)
Proof
  rpt gen_tac >> strip_tac >> ntac 2 gen_tac >> Induct_on ‘n’ >>
  simp ([CL_lazyDeltaReduction_PairM_def, CL_lazyDeltaReduction_CheckM_def, CL_lazyDeltaStep_snd_proj_PairM, CL_defeqOffset_snd_proj_PairM] @ pm_ss)
QED

(* Lean: ConLeche.lazyDeltaProjReduction_fst_proj  Verify_PairM.lean:1255 *)
Theorem CL_lazyDeltaProjReduction_fst_proj_PairM:
  !(mode:CL_CheckMode) (r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(env:CL_Env) (d:num) (sn:CL_Name) (i:num) (n:num) (a:CL_Expr) (b:CL_Expr).
       FST (CL_lazyDeltaProjReduction_PairM mode (CL_pairFns_PairM r1 r2) env d sn i n a b) =
         CL_lazyDeltaProjReduction_CheckM mode r1 env d sn i n a b)
Proof
  rpt gen_tac >> strip_tac >> ntac 4 gen_tac >> Induct_on ‘n’ >>
  simp ([CL_lazyDeltaProjReduction_PairM_def, CL_lazyDeltaProjReduction_CheckM_def, CL_lazyDeltaStep_fst_proj_PairM] @ pm_ss)
QED

(* Lean: ConLeche.lazyDeltaProjReduction_snd_proj  Verify_PairM.lean:1264 *)
Theorem CL_lazyDeltaProjReduction_snd_proj_PairM:
  !(mode:CL_CheckMode) (r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(env:CL_Env) (d:num) (sn:CL_Name) (i:num) (n:num) (a:CL_Expr) (b:CL_Expr).
       SND (CL_lazyDeltaProjReduction_PairM mode (CL_pairFns_PairM r1 r2) env d sn i n a b) =
         CL_lazyDeltaProjReduction_CheckM mode r2 env d sn i n a b)
Proof
  rpt gen_tac >> strip_tac >> ntac 4 gen_tac >> Induct_on ‘n’ >>
  simp ([CL_lazyDeltaProjReduction_PairM_def, CL_lazyDeltaProjReduction_CheckM_def, CL_lazyDeltaStep_snd_proj_PairM] @ pm_ss)
QED

(* Lean: ConLeche.defeqProjPair_fst_proj  Verify_PairM.lean:1273 *)
Theorem CL_defeqProjPair_fst_proj_PairM:
  !(mode:CL_CheckMode) (r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(env:CL_Env) (d:num) (a:CL_Expr) (b:CL_Expr).
       FST (CL_defeqProjPair_PairM mode (CL_pairFns_PairM r1 r2) env d a b) =
         CL_defeqProjPair_CheckM mode r1 env d a b)
Proof
  rpt strip_tac >> Cases_on ‘a’ >> Cases_on ‘b’ >>
  simp ([CL_defeqProjPair_PairM_def, CL_defeqProjPair_CheckM_def, CL_lazyDeltaProjReduction_fst_proj_PairM] @ pm_ss)
QED
