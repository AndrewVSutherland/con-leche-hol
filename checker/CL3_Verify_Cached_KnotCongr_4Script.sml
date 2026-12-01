Theory CL3_Verify_Cached_KnotCongr_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Cached_CoreC CLT3_Cached_StateC CLT3_Kernel_Env
  CLT3_Kernel_FEnv CLT_Kernel_Env CLT_Kernel_Expr CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS
  CL_T3Triple CLT3_Kernel_Error CLT_Kernel_Name CLT_Kernel_CoreDefs CLT3_Kernel_Core CLT3_Cached_ExprOpsC
  CLT_Kernel_PropRead CLT3_Kernel_Expr CLT_Kernel_ExprOps CLT3_Kernel_CoreDefs CL3_Kernel_FEnv_1
  CL3_Verify_Cached_KnotCongr_1 CL3_Verify_Cached_KnotCongr_2 CL3_Verify_Cached_KnotCongr_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Specialize the congruences to this proof's environment and discharge their
   premises before rewriting, so the lookup equality stays usable as a premise. *)
fun congr_rule asl th =
  if is_forall (concl th) then
    congr_rule asl (SPEC (fst (dest_forall (concl th))) th)
  else if is_imp (concl th) then
    let val p = fst (dest_imp (concl th)) in
      congr_rule asl (MP th (ASSUME (List.find (aconv p) asl |> valOf)))
    end
  else th;

fun align_congr ths (g as (asl, _)) =
  REWRITE_TAC (map (congr_rule asl) ths) g;

fun exts names = EVERY (map (fn n => irule EQ_EXT >> qx_gen_tac n) names);

(* Lean: ConLeche.Cached.projLitToCtorI_congr  Verify_Cached_KnotCongr.lean:397 *)
Theorem CL_Cached_projLitToCtorI_congr:
  !(mode:CL_CheckMode) (eager:bool) (fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(fe2:CL_FEnv).
       CL_FEnv_ok fe2 ==>
       (!(lv:num).
          CL_FEnv_findQ fe1 = CL_FEnv_findQ fe2 ==>
          CL_Cached_SlotsEq mode fe1 fe2 lv ==>
          CL_Cached_projLitToCtorI mode fe1 eager lv = CL_Cached_projLitToCtorI mode fe2 eager lv))
Proof
  rpt strip_tac >> exts [`depth`, `e`] >>
  ONCE_REWRITE_TAC [CL_Cached_projLitToCtorI_def] >>
  align_congr [CL_FEnv_strLit_congr] >> fs [CL_Cached_SlotsEq_def]
QED

(* Lean: ConLeche.Cached.prepareMajorI_congr  Verify_Cached_KnotCongr.lean:403 *)
Theorem CL_Cached_prepareMajorI_congr:
  !(mode:CL_CheckMode) (eager:bool) (fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(fe2:CL_FEnv).
       CL_FEnv_ok fe2 ==>
       (!(lv:num).
          CL_FEnv_findQ fe1 = CL_FEnv_findQ fe2 ==>
          CL_FEnv_findTableQ fe1 = CL_FEnv_findTableQ fe2 ==>
          CL_Cached_SlotsEq mode fe1 fe2 lv ==>
          CL_Cached_prepareMajorI mode fe1 eager lv = CL_Cached_prepareMajorI mode fe2 eager lv))
Proof
  rpt strip_tac >> exts [`depth`, `recName`, `isK`, `rules`, `major`] >>
  ONCE_REWRITE_TAC [CL_Cached_prepareMajorI_def] >>
  align_congr [CL_Cached_majorToCtorI_congr, CL_Cached_litMajorToCtorI_congr] >>
  fs [CL_Cached_SlotsEq_def]
QED

(* Lean: ConLeche.Cached.iotaRecI_congr  Verify_Cached_KnotCongr.lean:410 *)
Theorem CL_Cached_iotaRecI_congr:
  !(mode:CL_CheckMode) (eager:bool) (fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(fe2:CL_FEnv).
       CL_FEnv_ok fe2 ==>
       (!(lv:num).
          CL_FEnv_findQ fe1 = CL_FEnv_findQ fe2 ==>
          CL_FEnv_findTableQ fe1 = CL_FEnv_findTableQ fe2 ==>
          CL_Cached_SlotsEq mode fe1 fe2 lv ==>
          CL_Cached_iotaRecI mode fe1 eager lv = CL_Cached_iotaRecI mode fe2 eager lv))
Proof
  rpt strip_tac >> exts [`depth`, `c`, `us`, `cv`, `mI`, `rP`, `isK`, `rules`, `args`] >>
  ONCE_REWRITE_TAC [CL_Cached_iotaRecI_def] >>
  align_congr [CL_Cached_prepareMajorI_congr, CL_Cached_defEqListI_congr,
               CL_Cached_constTyAtM_congr, CL_Cached_iotaCertsFullI_congr,
               CL_Cached_iotaCase3I_congr, CL_Cached_iotaIndexOkI_congr,
               CL_Cached_ruleBodyAtM_congr] >> simp []
QED

(* Lean: ConLeche.Cached.reduceProjCoreI_congr  Verify_Cached_KnotCongr.lean:419 *)
Theorem CL_Cached_reduceProjCoreI_congr:
  !(mode:CL_CheckMode) (eager:bool) (fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(fe2:CL_FEnv).
       CL_FEnv_ok fe2 ==>
       (!(lv:num).
          CL_FEnv_findQ fe1 = CL_FEnv_findQ fe2 ==>
          CL_FEnv_findTableQ fe1 = CL_FEnv_findTableQ fe2 ==>
          CL_Cached_SlotsEq mode fe1 fe2 lv ==>
          CL_Cached_reduceProjCoreI mode fe1 eager lv = CL_Cached_reduceProjCoreI mode fe2 eager lv))
Proof
  rpt strip_tac >> exts [`depth`, `sn`, `i`, `c`] >>
  ONCE_REWRITE_TAC [CL_Cached_reduceProjCoreI_def] >>
  align_congr [CL_Cached_projLitToCtorI_congr, CL_Cached_findProjQ_congr,
               CL_Cached_projCertAtF_congr]
QED

(* Lean: ConLeche.Cached.betaPeelI_congr  Verify_Cached_KnotCongr.lean:426 *)
Theorem CL_Cached_betaPeelI_congr:
  !(mode:CL_CheckMode) (eager:bool) (fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(fe2:CL_FEnv).
       CL_FEnv_ok fe2 ==>
       (!(lv:num).
          CL_FEnv_findQ fe1 = CL_FEnv_findQ fe2 ==>
          (!(depth:num).
             CL_Cached_betaPeelI mode fe1 eager lv depth = CL_Cached_betaPeelI mode fe2 eager lv depth)))
Proof
  rpt strip_tac >> exts [`t`, `s`, `args`, `i`] >>
  qsuff_tac `!n t i. LENGTH args - i = n ==>
    CL_Cached_betaPeelI mode fe1 eager lv depth t s args i =
    CL_Cached_betaPeelI mode fe2 eager lv depth t s args i`
  >- (disch_then (qspecl_then [`LENGTH args - i`, `t`, `i`] mp_tac) >> simp []) >>
  Induct >-
    (rpt strip_tac >> `~(i < LENGTH args)` by decide_tac >>
     ONCE_REWRITE_TAC [CL_Cached_betaPeelI_def] >> simp []) >>
  rpt strip_tac >>
  ONCE_REWRITE_TAC [CL_Cached_betaPeelI_def] >>
  Cases_on `i < LENGTH args` >> simp [] >>
  `LENGTH args - (i + 1) = n` by decide_tac >> simp []
QED

(* Lean: ConLeche.Cached.whnfAppI_congr  Verify_Cached_KnotCongr.lean:441 *)
Theorem CL_Cached_whnfAppI_congr:
  !(mode:CL_CheckMode) (eager:bool) (fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(fe2:CL_FEnv).
       CL_FEnv_ok fe2 ==>
       (!(lv:num).
          CL_FEnv_findQ fe1 = CL_FEnv_findQ fe2 ==>
          CL_FEnv_findTableQ fe1 = CL_FEnv_findTableQ fe2 ==>
          CL_Cached_SlotsEq mode fe1 fe2 lv ==>
          (!(depth:num).
             CL_Cached_whnfAppI mode fe1 eager lv depth = CL_Cached_whnfAppI mode fe2 eager lv depth)))
Proof
  rpt strip_tac >> exts [`v`, `args`, `i`] >>
  qsuff_tac `!n v i. LENGTH args - i = n ==>
    CL_Cached_whnfAppI mode fe1 eager lv depth v args i =
    CL_Cached_whnfAppI mode fe2 eager lv depth v args i`
  >- (disch_then (qspecl_then [`LENGTH args - i`, `v`, `i`] mp_tac) >> simp []) >>
  Induct >-
    (rpt strip_tac >> `~(i < LENGTH args)` by decide_tac >>
     ONCE_REWRITE_TAC [CL_Cached_whnfAppI_def] >> simp []) >>
  rpt strip_tac >>
  ONCE_REWRITE_TAC [CL_Cached_whnfAppI_def] >>
  align_congr [CL_Cached_betaPeelI_congr, CL_Cached_iotaRecI_congr] >>
  Cases_on `i < LENGTH args` >> simp [] >>
  `LENGTH args - (i + 1) = n` by decide_tac >> simp []
QED

(* Lean: ConLeche.Cached.whnfStuckI_congr  Verify_Cached_KnotCongr.lean:459 *)
Theorem CL_Cached_whnfStuckI_congr:
  !(mode:CL_CheckMode) (eager:bool) (fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(fe2:CL_FEnv).
       CL_FEnv_ok fe2 ==>
       (!(lv:num).
          CL_FEnv_findQ fe1 = CL_FEnv_findQ fe2 ==>
          CL_FEnv_findTableQ fe1 = CL_FEnv_findTableQ fe2 ==>
          CL_Cached_SlotsEq mode fe1 fe2 lv ==>
          CL_Cached_whnfStuckI mode fe1 eager lv = CL_Cached_whnfStuckI mode fe2 eager lv))
Proof
  rpt strip_tac >> exts [`depth`, `hd0`, `e`] >>
  ONCE_REWRITE_TAC [CL_Cached_whnfStuckI_def] >>
  align_congr [CL_Cached_iotaRecI_congr] >> simp []
QED

(* Lean: ConLeche.Cached.whnfCoreStepI_congr  Verify_Cached_KnotCongr.lean:466 *)
Theorem CL_Cached_whnfCoreStepI_congr:
  !(mode:CL_CheckMode) (eager:bool) (fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(fe2:CL_FEnv).
       CL_FEnv_ok fe2 ==>
       (!(lv:num).
          CL_FEnv_findQ fe1 = CL_FEnv_findQ fe2 ==>
          CL_FEnv_findTableQ fe1 = CL_FEnv_findTableQ fe2 ==>
          CL_Cached_SlotsEq mode fe1 fe2 lv ==>
          CL_Cached_whnfCoreStepI mode fe1 eager lv = CL_Cached_whnfCoreStepI mode fe2 eager lv))
Proof
  rpt strip_tac >> exts [`cheap`, `depth`, `hd0`, `e`] >>
  ONCE_REWRITE_TAC [CL_Cached_whnfCoreStepI_def] >>
  align_congr [CL_Cached_whnfAppI_congr, CL_Cached_whnfStuckI_congr,
               CL_Cached_reduceProjCoreI_congr] >> fs [CL_Cached_SlotsEq_def]
QED

(* Lean: ConLeche.Cached.whnfCoreLoopI_congr  Verify_Cached_KnotCongr.lean:474 *)
Theorem CL_Cached_whnfCoreLoopI_congr:
  !(mode:CL_CheckMode) (eager:bool) (fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(fe2:CL_FEnv).
       CL_FEnv_ok fe2 ==>
       (!(lv:num).
          CL_FEnv_findQ fe1 = CL_FEnv_findQ fe2 ==>
          CL_FEnv_findTableQ fe1 = CL_FEnv_findTableQ fe2 ==>
          CL_Cached_SlotsEq mode fe1 fe2 lv ==>
          CL_Cached_whnfCoreLoopI mode fe1 eager lv = CL_Cached_whnfCoreLoopI mode fe2 eager lv))
Proof
  rpt strip_tac >> exts [`cheap`, `depth`] >>
  irule EQ_EXT >> Induct >> exts [`pend`, `pendC`, `e`] >>
  ONCE_REWRITE_TAC [CL_Cached_whnfCoreLoopI_def] >>
  align_congr [CL_Cached_whnfCoreStepI_congr] >> simp []
QED

(* Lean: ConLeche.Cached.whnfCoreBodyI_congr  Verify_Cached_KnotCongr.lean:485 *)
Theorem CL_Cached_whnfCoreBodyI_congr:
  !(mode:CL_CheckMode) (eager:bool) (fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(fe2:CL_FEnv).
       CL_FEnv_ok fe2 ==>
       (!(lv:num).
          CL_FEnv_findQ fe1 = CL_FEnv_findQ fe2 ==>
          CL_FEnv_findTableQ fe1 = CL_FEnv_findTableQ fe2 ==>
          CL_Cached_SlotsEq mode fe1 fe2 lv ==>
          CL_Cached_whnfCoreBodyI mode fe1 eager lv = CL_Cached_whnfCoreBodyI mode fe2 eager lv))
Proof
  rpt strip_tac >> exts [`cheap`, `depth`, `e`] >>
  ONCE_REWRITE_TAC [CL_Cached_whnfCoreBodyI_def] >>
  align_congr [CL_Cached_whnfCoreLoopI_congr]
QED

(* Lean: ConLeche.Cached.defeqArgI_congr  Verify_Cached_KnotCongr.lean:492 *)
Theorem CL_Cached_defeqArgI_congr:
  !(mode:CL_CheckMode) (eager:bool) (fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(fe2:CL_FEnv).
       CL_FEnv_ok fe2 ==>
       (!(lv:num).
          CL_FEnv_findQ fe1 = CL_FEnv_findQ fe2 ==>
          CL_Cached_SlotsEq mode fe1 fe2 lv ==>
          CL_Cached_defeqArgI mode fe1 eager lv = CL_Cached_defeqArgI mode fe2 eager lv))
Proof
  rpt strip_tac >> exts [`depth`, `a`, `ta`, `ty`] >>
  ONCE_REWRITE_TAC [CL_Cached_defeqArgI_def] >> fs [CL_Cached_SlotsEq_def]
QED

(* Lean: ConLeche.Cached.inferSpineI_congr  Verify_Cached_KnotCongr.lean:497 *)
Theorem CL_Cached_inferSpineI_congr:
  !(mode:CL_CheckMode) (eager:bool) (fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(fe2:CL_FEnv).
       CL_FEnv_ok fe2 ==>
       (!(lv:num).
          CL_FEnv_findQ fe1 = CL_FEnv_findQ fe2 ==>
          CL_Cached_SlotsEq mode fe1 fe2 lv ==>
          CL_Cached_inferSpineI mode fe1 eager lv = CL_Cached_inferSpineI mode fe2 eager lv))
Proof
  rpt strip_tac >> exts [`io`, `depth`, `ty`, `acc`, `args`] >>
  map_every qid_spec_tac [`acc`, `ty`, `args`] >> Induct >> rpt gen_tac >>
  ONCE_REWRITE_TAC [CL_Cached_inferSpineI_def] >>
  align_congr [CL_Cached_defeqArgI_congr] >> fs [CL_Cached_SlotsEq_def]
QED

(* Lean: ConLeche.Cached.inferSpineIOI_congr  Verify_Cached_KnotCongr.lean:507 *)
Theorem CL_Cached_inferSpineIOI_congr:
  !(mode:CL_CheckMode) (eager:bool) (fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(fe2:CL_FEnv).
       CL_FEnv_ok fe2 ==>
       (!(lv:num).
          CL_FEnv_findQ fe1 = CL_FEnv_findQ fe2 ==>
          CL_Cached_SlotsEq mode fe1 fe2 lv ==>
          CL_Cached_inferSpineIOI mode fe1 eager lv = CL_Cached_inferSpineIOI mode fe2 eager lv))
Proof
  rpt strip_tac >> exts [`depth`, `ty`, `acc`, `args`] >>
  map_every qid_spec_tac [`acc`, `ty`, `args`] >> Induct >> rpt gen_tac >>
  ONCE_REWRITE_TAC [CL_Cached_inferSpineIOI_def] >> fs [CL_Cached_SlotsEq_def]
QED

(* Lean: ConLeche.Cached.whnfLoopI_congr  Verify_Cached_KnotCongr.lean:517 *)
Theorem CL_Cached_whnfLoopI_congr:
  !(mode:CL_CheckMode) (eager:bool) (fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(fe2:CL_FEnv).
       CL_FEnv_ok fe2 ==>
       (!(lv:num).
          CL_FEnv_findQ fe1 = CL_FEnv_findQ fe2 ==>
          CL_Cached_SlotsEq mode fe1 fe2 lv ==>
          CL_Cached_whnfLoopI mode fe1 eager lv = CL_Cached_whnfLoopI mode fe2 eager lv))
Proof
  rpt strip_tac >> exts [`depth`] >>
  irule EQ_EXT >> Induct >> exts [`e`] >>
  ONCE_REWRITE_TAC [CL_Cached_whnfLoopI_def] >>
  align_congr [CL_Cached_reduceNatI_congr, CL_Cached_unfoldDefinitionI_congr] >>
  fs [CL_Cached_SlotsEq_def]
QED
