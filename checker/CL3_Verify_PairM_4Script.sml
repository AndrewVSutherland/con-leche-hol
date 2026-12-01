Theory CL3_Verify_PairM_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Core CLT3_Kernel_Env CLT3_Kernel_Error
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name CL_T3InstancesPairM CL_T3PairM CL_T3FEnvOk CL_T3TeleS
  CL_T3Triple CLT_Kernel_CoreDefs CLT_Kernel_Level CLT3_Kernel_PropRead CLT_Kernel_PropRead CLT_Kernel_ExprOps
  CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Kernel_CoreDefs_1 CL3_Verify_PairM_1 CL3_Verify_PairM_2 CL3_Verify_PairM_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem pf_fst[local]:
  (!c d e. FST ((CL_pairFns_PairM r1 r2).whnfCore c d e) = r1.whnfCore c d e) /\
  (!d e. FST ((CL_pairFns_PairM r1 r2).whnf d e) = r1.whnf d e) /\
  (!d e. FST ((CL_pairFns_PairM r1 r2).infer d e) = r1.infer d e) /\
  (!d a b. FST ((CL_pairFns_PairM r1 r2).defeq d a b) = r1.defeq d a b) /\
  (!d a b. FST ((CL_pairFns_PairM r1 r2).defeqE d a b) = r1.defeqE d a b) /\
  (!d e. FST ((CL_pairFns_PairM r1 r2).inferIO d e) = r1.inferIO d e)
Proof
  simp [CL_pairFns_PairM_def]
QED

Theorem pf_snd[local]:
  (!c d e. SND ((CL_pairFns_PairM r1 r2).whnfCore c d e) = r2.whnfCore c d e) /\
  (!d e. SND ((CL_pairFns_PairM r1 r2).whnf d e) = r2.whnf d e) /\
  (!d e. SND ((CL_pairFns_PairM r1 r2).infer d e) = r2.infer d e) /\
  (!d a b. SND ((CL_pairFns_PairM r1 r2).defeq d a b) = r2.defeq d a b) /\
  (!d a b. SND ((CL_pairFns_PairM r1 r2).defeqE d a b) = r2.defeqE d a b) /\
  (!d e. SND ((CL_pairFns_PairM r1 r2).inferIO d e) = r2.inferIO d e)
Proof
  simp [CL_pairFns_PairM_def]
QED

Theorem pf_ok[local]:
  CL_FnsRel_PairM r1 r2 ==>
  (!c d e. CL_PairM_ok ((CL_pairFns_PairM r1 r2).whnfCore c d e)) /\
  (!d e. CL_PairM_ok ((CL_pairFns_PairM r1 r2).whnf d e)) /\
  (!d e. CL_PairM_ok ((CL_pairFns_PairM r1 r2).infer d e)) /\
  (!d a b. CL_PairM_ok ((CL_pairFns_PairM r1 r2).defeq d a b)) /\
  (!d a b. CL_PairM_ok ((CL_pairFns_PairM r1 r2).defeqE d a b)) /\
  (!d e. CL_PairM_ok ((CL_pairFns_PairM r1 r2).inferIO d e))
Proof
  simp [CL_pairFns_PairM_def, CL_FnsRel_PairM_def]
QED

val rand_tys = [``:'q1 option``, ``:CL_Expr``, ``:CL_ConstantInfo``, ``:'q1 # 'q2``, ``:'q1 list``];
val fst_rands = ISPEC ``FST : 'z1 # 'z2 -> 'z1`` COND_RAND :: map (ISPEC ``FST : 'z1 # 'z2 -> 'z1`` o TypeBase.case_rand_of) rand_tys;
val snd_rands = ISPEC ``SND : 'z1 # 'z2 -> 'z2`` COND_RAND :: map (ISPEC ``SND : 'z1 # 'z2 -> 'z2`` o TypeBase.case_rand_of) rand_tys;
val pm_defs = [CL_PairM_bind_def, CL_PairM_pure_def, CL_PairM_throw_def];
val fst_lems = [pf_fst, CL_liftFueled_fst_proj_PairM, CL_defEqList_fst_PairM];
val snd_lems = [pf_snd, CL_liftFueled_snd_proj_PairM, CL_defEqList_snd_PairM];
fun fst_tac ths = rpt strip_tac >> simp (ths @ fst_rands @ pm_defs @ fst_lems);
fun snd_tac ths = rpt strip_tac >> simp (ths @ snd_rands @ pm_defs @ snd_lems);

(* local copies of ConLeche.projGuardSort_fst_proj / _snd_proj (PairM.lean:573/599), proved here from
   formerSortLoop_fst/_snd *)
Theorem pgs_fst[local]:
  CL_FnsRel_PairM r1 r2 ==>
  FST (CL_projGuardSort_PairM (CL_pairFns_PairM r1 r2).whnf cvT caps us) =
    CL_projGuardSort_CheckM r1.whnf cvT caps us
Proof
  strip_tac >> imp_res_tac pf_ok >>
  `!d n e. FST (CL_formerSortLoop_PairM (CL_pairFns_PairM r1 r2).whnf d n e) =
           CL_formerSortLoop_CheckM r1.whnf d n e`
    by (irule CL_formerSortLoop_fst_PairM >> simp [pf_fst]) >>
  simp ([CL_projGuardSort_PairM_def, CL_projGuardSort_CheckM_def] @ fst_rands @ pm_defs)
QED

Theorem pgs_snd[local]:
  CL_FnsRel_PairM r1 r2 ==>
  SND (CL_projGuardSort_PairM (CL_pairFns_PairM r1 r2).whnf cvT caps us) =
    CL_projGuardSort_CheckM r2.whnf cvT caps us
Proof
  strip_tac >> imp_res_tac pf_ok >>
  `!d n e. SND (CL_formerSortLoop_PairM (CL_pairFns_PairM r1 r2).whnf d n e) =
           CL_formerSortLoop_CheckM r2.whnf d n e`
    by (irule CL_formerSortLoop_snd_PairM >> simp [pf_snd]) >>
  simp ([CL_projGuardSort_PairM_def, CL_projGuardSort_CheckM_def] @ snd_rands @ pm_defs)
QED

Theorem cgr_fst[local]:
  CL_FnsRel_PairM r1 r2 ==>
  FST (CL_checkGuardRows_PairM (CL_pairFns_PairM r1 r2).inferIO (CL_pairFns_PairM r1 r2).whnf g rows) =
    CL_checkGuardRows_CheckM r1.inferIO r1.whnf g rows /\
  FST (CL_checkGuardRows_PairM (CL_pairFns_PairM r1 r2).infer (CL_pairFns_PairM r1 r2).whnf g rows) =
    CL_checkGuardRows_CheckM r1.infer r1.whnf g rows
Proof
  strip_tac >> imp_res_tac pf_ok >> conj_tac >>
  irule CL_checkGuardRows_fst_PairM >> simp [pf_fst]
QED

Theorem cgr_snd[local]:
  CL_FnsRel_PairM r1 r2 ==>
  SND (CL_checkGuardRows_PairM (CL_pairFns_PairM r1 r2).inferIO (CL_pairFns_PairM r1 r2).whnf g rows) =
    CL_checkGuardRows_CheckM r2.inferIO r2.whnf g rows /\
  SND (CL_checkGuardRows_PairM (CL_pairFns_PairM r1 r2).infer (CL_pairFns_PairM r1 r2).whnf g rows) =
    CL_checkGuardRows_CheckM r2.infer r2.whnf g rows
Proof
  strip_tac >> imp_res_tac pf_ok >> conj_tac >>
  irule CL_checkGuardRows_snd_PairM >> simp [pf_snd]
QED

(* Lean: ConLeche.checkProjGuard_snd_proj  Verify_PairM.lean:609 *)
Theorem CL_checkProjGuard_snd_proj_PairM:
  !(r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(env:CL_Env) (entry:CL_ProjEntry) (us:CL_Level list).
       SND
         (CL_checkProjGuard_PairM (CL_pairFns_PairM r1 r2).inferIO (CL_pairFns_PairM r1 r2).whnf env entry us) =
         CL_checkProjGuard_CheckM r2.inferIO r2.whnf env entry us)
Proof
  snd_tac [CL_checkProjGuard_PairM_def, CL_checkProjGuard_CheckM_def, cgr_snd, pgs_snd]
QED

(* Lean: ConLeche.checkProjGuardI_fst_proj  Verify_PairM.lean:625 *)
Theorem CL_checkProjGuardI_fst_proj_PairM:
  !(r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(env:CL_Env) (entry:CL_ProjEntry) (us:CL_Level list).
       FST
         (CL_checkProjGuard_PairM (CL_pairFns_PairM r1 r2).infer (CL_pairFns_PairM r1 r2).whnf env entry us) =
         CL_checkProjGuard_CheckM r1.infer r1.whnf env entry us)
Proof
  fst_tac [CL_checkProjGuard_PairM_def, CL_checkProjGuard_CheckM_def, cgr_fst, pgs_fst]
QED

(* Lean: ConLeche.checkProjGuardI_snd_proj  Verify_PairM.lean:641 *)
Theorem CL_checkProjGuardI_snd_proj_PairM:
  !(r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(env:CL_Env) (entry:CL_ProjEntry) (us:CL_Level list).
       SND
         (CL_checkProjGuard_PairM (CL_pairFns_PairM r1 r2).infer (CL_pairFns_PairM r1 r2).whnf env entry us) =
         CL_checkProjGuard_CheckM r2.infer r2.whnf env entry us)
Proof
  snd_tac [CL_checkProjGuard_PairM_def, CL_checkProjGuard_CheckM_def, cgr_snd, pgs_snd]
QED

(* Lean: ConLeche.proofIrrel_fst_proj  Verify_PairM.lean:657 *)
Theorem CL_proofIrrel_fst_proj_PairM:
  !(r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(d:num) (a:CL_Expr) (b:CL_Expr).
       FST (CL_proofIrrel_PairM (CL_pairFns_PairM r1 r2) d a b) = CL_proofIrrel_CheckM r1 d a b)
Proof
  fst_tac [CL_proofIrrel_PairM_def, CL_proofIrrel_CheckM_def]
QED

(* Lean: ConLeche.proofIrrel_snd_proj  Verify_PairM.lean:663 *)
Theorem CL_proofIrrel_snd_proj_PairM:
  !(r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(d:num) (a:CL_Expr) (b:CL_Expr).
       SND (CL_proofIrrel_PairM (CL_pairFns_PairM r1 r2) d a b) = CL_proofIrrel_CheckM r2 d a b)
Proof
  snd_tac [CL_proofIrrel_PairM_def, CL_proofIrrel_CheckM_def]
QED

(* Lean: ConLeche.propIrrel_fst_proj  Verify_PairM.lean:669 *)
Theorem CL_propIrrel_fst_proj_PairM:
  !(r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(env:CL_Env) (d:num) (a:CL_Expr) (b:CL_Expr).
       FST (CL_propIrrel_PairM (CL_pairFns_PairM r1 r2) env d a b) = CL_propIrrel_CheckM r1 env d a b)
Proof
  fst_tac [CL_propIrrel_PairM_def, CL_propIrrel_CheckM_def]
QED

(* Lean: ConLeche.propIrrel_snd_proj  Verify_PairM.lean:675 *)
Theorem CL_propIrrel_snd_proj_PairM:
  !(r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(env:CL_Env) (d:num) (a:CL_Expr) (b:CL_Expr).
       SND (CL_propIrrel_PairM (CL_pairFns_PairM r1 r2) env d a b) = CL_propIrrel_CheckM r2 env d a b)
Proof
  snd_tac [CL_propIrrel_PairM_def, CL_propIrrel_CheckM_def]
QED

(* Lean: ConLeche.structEtaCertWith_fst_proj  Verify_PairM.lean:681 *)
Theorem CL_structEtaCertWith_fst_proj_PairM:
  !(r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(env:CL_Env) (d:num) (a:CL_Expr) (b:CL_Expr) (wtb:CL_Expr).
       FST (CL_structEtaCertWith_PairM (CL_pairFns_PairM r1 r2) env d a b wtb) =
         CL_structEtaCertWith_CheckM r1 env d a b wtb)
Proof
  fst_tac [CL_structEtaCertWith_PairM_def, CL_structEtaCertWith_CheckM_def]
QED

(* Lean: ConLeche.structEtaCertWith_snd_proj  Verify_PairM.lean:687 *)
Theorem CL_structEtaCertWith_snd_proj_PairM:
  !(r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(env:CL_Env) (d:num) (a:CL_Expr) (b:CL_Expr) (wtb:CL_Expr).
       SND (CL_structEtaCertWith_PairM (CL_pairFns_PairM r1 r2) env d a b wtb) =
         CL_structEtaCertWith_CheckM r2 env d a b wtb)
Proof
  snd_tac [CL_structEtaCertWith_PairM_def, CL_structEtaCertWith_CheckM_def]
QED

(* Lean: ConLeche.etaCert_fst_proj  Verify_PairM.lean:693 *)
Theorem CL_etaCert_fst_proj_PairM:
  !(mode:CL_CheckMode) (r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(env:CL_Env) (d:num) (ty:CL_Expr) (body:CL_Expr) (b:CL_Expr).
       FST (CL_etaCert_PairM mode (CL_pairFns_PairM r1 r2) env d ty body b) =
         CL_etaCert_CheckM mode r1 env d ty body b)
Proof
  fst_tac [CL_etaCert_PairM_def, CL_etaCert_CheckM_def]
QED

(* Lean: ConLeche.etaCert_snd_proj  Verify_PairM.lean:699 *)
Theorem CL_etaCert_snd_proj_PairM:
  !(mode:CL_CheckMode) (r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(env:CL_Env) (d:num) (ty:CL_Expr) (body:CL_Expr) (b:CL_Expr).
       SND (CL_etaCert_PairM mode (CL_pairFns_PairM r1 r2) env d ty body b) =
         CL_etaCert_CheckM mode r2 env d ty body b)
Proof
  snd_tac [CL_etaCert_PairM_def, CL_etaCert_CheckM_def]
QED

(* Lean: ConLeche.structEtaFull_fst_proj  Verify_PairM.lean:761 *)
Theorem CL_structEtaFull_fst_proj_PairM:
  !(r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(env:CL_Env) (d:num) (a:CL_Expr) (b:CL_Expr).
       FST (CL_structEtaFull_PairM (CL_pairFns_PairM r1 r2) env d a b) =
         CL_structEtaFull_CheckM r1 env d a b)
Proof
  fst_tac [CL_structEtaFull_PairM_def, CL_structEtaFull_CheckM_def, CL_proofIrrel_fst_proj_PairM, CL_propIrrel_fst_proj_PairM, CL_structEtaCertWith_fst_proj_PairM, CL_etaCert_fst_proj_PairM]
QED

(* Lean: ConLeche.structEtaFull_snd_proj  Verify_PairM.lean:767 *)
Theorem CL_structEtaFull_snd_proj_PairM:
  !(r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(env:CL_Env) (d:num) (a:CL_Expr) (b:CL_Expr).
       SND (CL_structEtaFull_PairM (CL_pairFns_PairM r1 r2) env d a b) =
         CL_structEtaFull_CheckM r2 env d a b)
Proof
  snd_tac [CL_structEtaFull_PairM_def, CL_structEtaFull_CheckM_def, CL_proofIrrel_snd_proj_PairM, CL_propIrrel_snd_proj_PairM, CL_structEtaCertWith_snd_proj_PairM, CL_etaCert_snd_proj_PairM]
QED

(* Lean: ConLeche.structEtaExpand_fst_proj  Verify_PairM.lean:773 *)
Theorem CL_structEtaExpand_fst_proj_PairM:
  !(r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(env:CL_Env) (k:num) (d:num) (a:CL_Expr) (b:CL_Expr) (t:CL_Expr).
       FST (CL_structEtaExpand_PairM (CL_pairFns_PairM r1 r2) env k d a b t) =
         CL_structEtaExpand_CheckM r1 env k d a b t)
Proof
  rpt gen_tac >> strip_tac >> gen_tac >> Induct_on `k`
  >- simp [CL_structEtaExpand_PairM_def, CL_structEtaExpand_CheckM_def, CL_structEtaFull_fst_proj_PairM]
  >> rpt gen_tac >> Cases_on `t`
  >> simp [CL_structEtaExpand_PairM_def, CL_structEtaExpand_CheckM_def, CL_PairM_pure_def]
QED
