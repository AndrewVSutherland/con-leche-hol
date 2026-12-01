Theory CL3_Verify_PairM_9
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Core CLT3_Kernel_Env CLT3_Kernel_Error
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name CL_T3InstancesPairM CL_T3PairM CL3_Kernel_Core_1
  CL3_Kernel_Core_2 CL3_Verify_PairM_2 CL3_Verify_PairM_3 CL3_Verify_PairM_4 CL3_Verify_PairM_5
  CL3_Verify_PairM_1 CL3_Verify_PairM_6 CL3_Verify_PairM_7 CL3_Verify_PairM_8
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* CL_FnsRel_PairM / CL_pairFns_PairM come from CL3_Verify_PairM_1 *)



val pf_sub =
  map (fn v => v |-> prim_mk_const {Thy = "CL3_Verify_PairM_9", Name = fst (dest_var v)})
      (free_vars (concl CL_inferBodyIO_fst_proj_PairM));
fun fx th = INST pf_sub th;

Theorem pf_proj[local]:
  SND (CL_PairM_bind x f) = CL_Except_bind (SND x) (\a. SND (f a)) /\
  SND (CL_PairM_pure a) = CL_Except_ok a /\ SND (CL_PairM_throw e) = CL_Except_error e /\
  FST (CL_PairM_bind x f) = CL_Except_bind (FST x) (\a. FST (f a)) /\
  FST (CL_PairM_pure a) = CL_Except_ok a /\ FST (CL_PairM_throw e) = CL_Except_error e
Proof
  simp [CL_PairM_bind_def, CL_PairM_pure_def, CL_PairM_throw_def]
QED

Theorem pf_flds[local]:
  (CL_pairFns_PairM r1 r2).whnfCore c d e = (r1.whnfCore c d e, r2.whnfCore c d e) /\
  (CL_pairFns_PairM r1 r2).whnf d e = (r1.whnf d e, r2.whnf d e) /\
  (CL_pairFns_PairM r1 r2).infer d e = (r1.infer d e, r2.infer d e) /\
  (CL_pairFns_PairM r1 r2).defeq d a b = (r1.defeq d a b, r2.defeq d a b) /\
  (CL_pairFns_PairM r1 r2).defeqE d a b = (r1.defeqE d a b, r2.defeqE d a b) /\
  (CL_pairFns_PairM r1 r2).inferIO d e = (r1.inferIO d e, r2.inferIO d e)
Proof
  simp [CL_pairFns_PairM_def]
QED

fun pf_cr ty = [Q.ISPEC ‘SND : 'zz1 # 'zz2 -> 'zz2’ (TypeBase.case_rand_of ty),
                Q.ISPEC ‘FST : 'zz1 # 'zz2 -> 'zz1’ (TypeBase.case_rand_of ty)];
val pf_crs = List.concat (map pf_cr [“:CL_Expr”, “:'a option”, “:bool”, “:CL_LazyRes”]);

(* Lean: ConLeche.inferBodyIO_snd_proj  Verify_PairM.lean:1499 *)
Theorem CL_inferBodyIO_snd_proj_PairM:
  !(r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(env:CL_Env) (d:num) (e:CL_Expr).
       SND (CL_inferBodyIO_PairM (CL_pairFns_PairM r1 r2) env d e) = CL_inferBodyIO_CheckM r2 env d e)
Proof
  rpt strip_tac >> Cases_on ‘e’ >> TRY (rename1 ‘CL_Expr_lit l’ >> Cases_on ‘l’) >>
  simp ([CL_inferBodyIO_PairM_def, CL_inferBodyIO_CheckM_def, pf_proj, pf_flds,
         fx CL_ensureSort_snd_proj_PairM, fx CL_checkProjGuardI_snd_proj_PairM] @ pf_crs)
QED

(* Lean: ConLeche.defeqLazy_fst_proj  Verify_PairM.lean:1505 *)
Theorem CL_defeqLazy_fst_proj_PairM:
  !(mode:CL_CheckMode) (eager:bool) (r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(env:CL_Env) (d:num) (a:CL_Expr) (b:CL_Expr).
       FST (CL_defeqLazy_PairM mode eager (CL_pairFns_PairM r1 r2) env d a b) =
         CL_defeqLazy_CheckM mode eager r1 env d a b)
Proof
  rpt strip_tac >>
  simp ([CL_defeqLazy_PairM_def, CL_defeqLazy_CheckM_def, pf_proj, pf_flds,
         fx CL_quickDefEq_fst_proj_PairM, fx CL_propIrrel_fst_proj_PairM,
         fx CL_lazyDeltaReduction_fst_proj_PairM, fx CL_defeqProjPair_fst_proj_PairM,
         fx CL_defeqStuck_fst_proj_PairM] @ pf_crs)
QED

(* Lean: ConLeche.defeqLazy_snd_proj  Verify_PairM.lean:1511 *)
Theorem CL_defeqLazy_snd_proj_PairM:
  !(mode:CL_CheckMode) (eager:bool) (r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(env:CL_Env) (d:num) (a:CL_Expr) (b:CL_Expr).
       SND (CL_defeqLazy_PairM mode eager (CL_pairFns_PairM r1 r2) env d a b) =
         CL_defeqLazy_CheckM mode eager r2 env d a b)
Proof
  rpt strip_tac >>
  simp ([CL_defeqLazy_PairM_def, CL_defeqLazy_CheckM_def, pf_proj, pf_flds,
         fx CL_quickDefEq_snd_proj_PairM, fx CL_propIrrel_snd_proj_PairM,
         fx CL_lazyDeltaReduction_snd_proj_PairM, fx CL_defeqProjPair_snd_proj_PairM,
         fx CL_defeqStuck_snd_proj_PairM] @ pf_crs)
QED

(* Lean: ConLeche.defeqBody_fst_proj  Verify_PairM.lean:1517 *)
Theorem CL_defeqBody_fst_proj_PairM:
  !(mode:CL_CheckMode) (eager:bool) (r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(env:CL_Env) (d:num) (a:CL_Expr) (b:CL_Expr).
       FST (CL_defeqBody_PairM mode eager (CL_pairFns_PairM r1 r2) env d a b) =
         CL_defeqBody_CheckM mode eager r1 env d a b)
Proof
  rpt strip_tac >>
  simp ([CL_defeqBody_PairM_def, CL_defeqBody_CheckM_def, pf_proj, pf_flds,
         CL_defeqLazy_fst_proj_PairM] @ pf_crs)
QED

(* Lean: ConLeche.defeqBody_snd_proj  Verify_PairM.lean:1523 *)
Theorem CL_defeqBody_snd_proj_PairM:
  !(mode:CL_CheckMode) (eager:bool) (r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(env:CL_Env) (d:num) (a:CL_Expr) (b:CL_Expr).
       SND (CL_defeqBody_PairM mode eager (CL_pairFns_PairM r1 r2) env d a b) =
         CL_defeqBody_CheckM mode eager r2 env d a b)
Proof
  rpt strip_tac >>
  simp ([CL_defeqBody_PairM_def, CL_defeqBody_CheckM_def, pf_proj, pf_flds,
         CL_defeqLazy_snd_proj_PairM] @ pf_crs)
QED
