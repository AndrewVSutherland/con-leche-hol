Theory CL3_Verify_Cached_KnotCongr_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Cached_CoreC CLT3_Cached_StateC CLT3_Kernel_Env
  CLT3_Kernel_FEnv CLT_Kernel_Env CLT_Kernel_Expr CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS
  CL_T3Triple CLT3_Kernel_Error CLT_Kernel_Name CLT_Kernel_CoreDefs CLT3_Kernel_Core CLT_Kernel_ExprOps
  CLT_Kernel_PropWhen CLT_Kernel_Level CLT_Kernel_Basis_Names CLT3_Cached_ExprOpsC CL3_Kernel_FEnv_1
  CL3_Verify_Cached_KnotCongr_1 CL3_Verify_Cached_KnotCongr_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

fun ext s = CONV_TAC (REWR_CONV FUN_EQ_THM) >> Q.X_GEN_TAC s
fun use_congr th tm = sg tm >- (irule th >> simp [])
val slots = qpat_assum `CL_Cached_SlotsEq _ _ _ _`
  (strip_assume_tac o REWRITE_RULE [CL_Cached_SlotsEq_def]);

(* Lean: ConLeche.Cached.structEtaFullI_congr  Verify_Cached_KnotCongr.lean:282 *)
Theorem CL_Cached_structEtaFullI_congr:
  !(mode:CL_CheckMode) (eager:bool) (fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(fe2:CL_FEnv).
       CL_FEnv_ok fe2 ==>
       (!(lv:num).
          CL_FEnv_findQ fe1 = CL_FEnv_findQ fe2 ==>
          CL_FEnv_findTableQ fe1 = CL_FEnv_findTableQ fe2 ==>
          CL_Cached_SlotsEq mode fe1 fe2 lv ==>
          CL_Cached_structEtaFullI mode fe1 eager lv = CL_Cached_structEtaFullI mode fe2 eager lv))
Proof
  rpt strip_tac >>
  use_congr CL_Cached_etaCtorShapeC_congr
    `CL_Cached_etaCtorShapeC fe1 = CL_Cached_etaCtorShapeC fe2` >>
  use_congr CL_Cached_structEtaCertWithI_congr
    `CL_Cached_structEtaCertWithI mode fe1 eager lv =
     CL_Cached_structEtaCertWithI mode fe2 eager lv` >>
  slots >> ext `depth` >> ext `a` >> ext `b` >>
  ONCE_REWRITE_TAC [CL_Cached_structEtaFullI_def] >> simp []
QED

(* Lean: ConLeche.Cached.structEtaExpandI_congr  Verify_Cached_KnotCongr.lean:289 *)
Theorem CL_Cached_structEtaExpandI_congr:
  !(mode:CL_CheckMode) (eager:bool) (fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(fe2:CL_FEnv).
       CL_FEnv_ok fe2 ==>
       (!(lv:num).
          CL_FEnv_findQ fe1 = CL_FEnv_findQ fe2 ==>
          CL_FEnv_findTableQ fe1 = CL_FEnv_findTableQ fe2 ==>
          CL_Cached_SlotsEq mode fe1 fe2 lv ==>
          CL_Cached_structEtaExpandI mode fe1 eager lv = CL_Cached_structEtaExpandI mode fe2 eager lv))
Proof
  rpt strip_tac >>
  use_congr CL_Cached_structEtaFullI_congr
    `CL_Cached_structEtaFullI mode fe1 eager lv =
     CL_Cached_structEtaFullI mode fe2 eager lv` >>
  ext `k` >> Induct_on `k` >-
    (ext `depth` >> ext `a` >> ext `b` >> ext `t` >>
     ONCE_REWRITE_TAC [CL_Cached_structEtaExpandI_def] >> simp []) >>
  ext `depth` >> ext `a` >> ext `b` >> ext `t` >> Cases_on `t` >>
  ONCE_REWRITE_TAC [CL_Cached_structEtaExpandI_def] >> simp []
QED

(* Lean: ConLeche.Cached.structEtaCertI_congr  Verify_Cached_KnotCongr.lean:302 *)
Theorem CL_Cached_structEtaCertI_congr:
  !(mode:CL_CheckMode) (eager:bool) (fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(fe2:CL_FEnv).
       CL_FEnv_ok fe2 ==>
       (!(lv:num).
          CL_FEnv_findQ fe1 = CL_FEnv_findQ fe2 ==>
          CL_FEnv_findTableQ fe1 = CL_FEnv_findTableQ fe2 ==>
          CL_Cached_SlotsEq mode fe1 fe2 lv ==>
          CL_Cached_structEtaCertI mode fe1 eager lv = CL_Cached_structEtaCertI mode fe2 eager lv))
Proof
  rpt strip_tac >>
  use_congr CL_Cached_etaCtorShapeC_congr
    `CL_Cached_etaCtorShapeC fe1 = CL_Cached_etaCtorShapeC fe2` >>
  use_congr CL_Cached_etaCtorPartialC_congr
    `CL_Cached_etaCtorPartialC fe1 = CL_Cached_etaCtorPartialC fe2` >>
  use_congr CL_Cached_structEtaFullI_congr
    `CL_Cached_structEtaFullI mode fe1 eager lv =
     CL_Cached_structEtaFullI mode fe2 eager lv` >>
  use_congr CL_Cached_structEtaExpandI_congr
    `CL_Cached_structEtaExpandI mode fe1 eager lv =
     CL_Cached_structEtaExpandI mode fe2 eager lv` >>
  slots >> ext `depth` >> ext `a` >> ext `b` >>
  ONCE_REWRITE_TAC [CL_Cached_structEtaCertI_def] >> simp []
QED

(* Lean: ConLeche.Cached.isPropTypeI_congr  Verify_Cached_KnotCongr.lean:310 *)
Theorem CL_Cached_isPropTypeI_congr:
  !(mode:CL_CheckMode) (eager:bool) (fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(fe2:CL_FEnv).
       CL_FEnv_ok fe2 ==>
       (!(lv:num).
          CL_FEnv_findQ fe1 = CL_FEnv_findQ fe2 ==>
          CL_Cached_SlotsEq mode fe1 fe2 lv ==>
          CL_Cached_isPropTypeI mode fe1 eager lv = CL_Cached_isPropTypeI mode fe2 eager lv))
Proof
  rpt strip_tac >> slots >> ext `depth` >> ext `tt` >>
  ONCE_REWRITE_TAC [CL_Cached_isPropTypeI_def] >> simp []
QED

(* Lean: ConLeche.Cached.unitLikeLoopI_congr  Verify_Cached_KnotCongr.lean:315 *)
Theorem CL_Cached_unitLikeLoopI_congr:
  !(mode:CL_CheckMode) (eager:bool) (fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(fe2:CL_FEnv).
       CL_FEnv_ok fe2 ==>
       (!(lv:num).
          CL_FEnv_findQ fe1 = CL_FEnv_findQ fe2 ==>
          CL_FEnv_findTableQ fe1 = CL_FEnv_findTableQ fe2 ==>
          CL_Cached_SlotsEq mode fe1 fe2 lv ==>
          CL_Cached_unitLikeLoopI mode fe1 eager lv = CL_Cached_unitLikeLoopI mode fe2 eager lv))
Proof
  rpt strip_tac >> slots >>
  use_congr CL_Cached_unitLikeShapeF_congr
    `CL_Cached_unitLikeShapeF fe1 = CL_Cached_unitLikeShapeF fe2` >>
  use_congr CL_Cached_isPropTypeI_congr
    `CL_Cached_isPropTypeI mode fe1 eager lv =
     CL_Cached_isPropTypeI mode fe2 eager lv` >>
  ext `f` >> Induct_on `f` >-
    (ext `depth` >> ext `t` >> ONCE_REWRITE_TAC [CL_Cached_unitLikeLoopI_def] >> simp []) >>
  sg `CL_Cached_unitLikeFieldsI mode fe1 eager lv f =
      CL_Cached_unitLikeFieldsI mode fe2 eager lv f` >-
    (ext `n` >> Induct_on `n` >-
       (ext `depth` >> ext `t` >> ONCE_REWRITE_TAC [CL_Cached_unitLikeFieldsI_def] >> simp []) >>
     ext `depth` >> ext `t` >> Cases_on `t` >>
     ONCE_REWRITE_TAC [CL_Cached_unitLikeFieldsI_def] >> simp []) >>
  sg `CL_Cached_unitLikeStructI mode fe1 eager lv f =
      CL_Cached_unitLikeStructI mode fe2 eager lv f` >-
    (ext `depth` >> ext `w` >>
     ONCE_REWRITE_TAC [CL_Cached_unitLikeStructI_def] >> simp []) >>
  ext `depth` >> ext `t` >>
  ONCE_REWRITE_TAC [CL_Cached_unitLikeLoopI_def] >> simp []
QED

(* Lean: ConLeche.Cached.structUnitCertI_congr  Verify_Cached_KnotCongr.lean:338 *)
Theorem CL_Cached_structUnitCertI_congr:
  !(mode:CL_CheckMode) (eager:bool) (fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(fe2:CL_FEnv).
       CL_FEnv_ok fe2 ==>
       (!(lv:num).
          CL_FEnv_findQ fe1 = CL_FEnv_findQ fe2 ==>
          CL_FEnv_findTableQ fe1 = CL_FEnv_findTableQ fe2 ==>
          CL_Cached_SlotsEq mode fe1 fe2 lv ==>
          CL_Cached_structUnitCertI mode fe1 eager lv = CL_Cached_structUnitCertI mode fe2 eager lv))
Proof
  rpt strip_tac >>
  use_congr CL_Cached_unitLikeLoopI_congr
    `CL_Cached_unitLikeLoopI mode fe1 eager lv =
     CL_Cached_unitLikeLoopI mode fe2 eager lv` >>
  slots >> ext `depth` >> ext `a` >> ext `b` >>
  ONCE_REWRITE_TAC [CL_Cached_structUnitCertI_def] >> simp []
QED

(* Lean: ConLeche.Cached.etaCertI_congr  Verify_Cached_KnotCongr.lean:345 *)
Theorem CL_Cached_etaCertI_congr:
  !(mode:CL_CheckMode) (eager:bool) (fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(fe2:CL_FEnv).
       CL_FEnv_ok fe2 ==>
       (!(lv:num).
          CL_FEnv_findQ fe1 = CL_FEnv_findQ fe2 ==>
          CL_Cached_SlotsEq mode fe1 fe2 lv ==>
          CL_Cached_etaCertI mode fe1 eager lv = CL_Cached_etaCertI mode fe2 eager lv))
Proof
  rpt strip_tac >> slots >> ext `depth` >> ext `ty` >> ext `body` >> ext `b` >>
  ONCE_REWRITE_TAC [CL_Cached_etaCertI_def] >> simp []
QED

(* Lean: ConLeche.Cached.stuckIrrelI_congr  Verify_Cached_KnotCongr.lean:350 *)
Theorem CL_Cached_stuckIrrelI_congr:
  !(mode:CL_CheckMode) (eager:bool) (fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(fe2:CL_FEnv).
       CL_FEnv_ok fe2 ==>
       (!(lv:num).
          CL_FEnv_findQ fe1 = CL_FEnv_findQ fe2 ==>
          CL_FEnv_findTableQ fe1 = CL_FEnv_findTableQ fe2 ==>
          CL_Cached_SlotsEq mode fe1 fe2 lv ==>
          CL_Cached_stuckIrrelI mode fe1 eager lv = CL_Cached_stuckIrrelI mode fe2 eager lv))
Proof
  rpt strip_tac >>
  use_congr CL_Cached_structEtaCertI_congr
    `CL_Cached_structEtaCertI mode fe1 eager lv =
     CL_Cached_structEtaCertI mode fe2 eager lv` >>
  use_congr CL_Cached_structUnitCertI_congr
    `CL_Cached_structUnitCertI mode fe1 eager lv =
     CL_Cached_structUnitCertI mode fe2 eager lv` >>
  use_congr CL_Cached_proofIrrelI_congr
    `CL_Cached_proofIrrelI mode fe1 eager lv =
     CL_Cached_proofIrrelI mode fe2 eager lv` >>
  ext `depth` >> ext `a` >> ext `b` >>
  ONCE_REWRITE_TAC [CL_Cached_stuckIrrelI_def] >> simp []
QED

(* Lean: ConLeche.Cached.formerSortLoopI_congr  Verify_Cached_KnotCongr.lean:358 *)
Theorem CL_Cached_formerSortLoopI_congr:
  !(mode:CL_CheckMode) (eager:bool) (fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(fe2:CL_FEnv).
       CL_FEnv_ok fe2 ==>
       (!(lv:num).
          CL_FEnv_findQ fe1 = CL_FEnv_findQ fe2 ==>
          CL_Cached_SlotsEq mode fe1 fe2 lv ==>
          CL_Cached_formerSortLoopI mode fe1 eager lv = CL_Cached_formerSortLoopI mode fe2 eager lv))
Proof
  rpt strip_tac >> slots >> ext `d` >> ext `n` >>
  qid_spec_tac `d` >> Induct_on `n` >> gen_tac >> ext `e` >>
  ONCE_REWRITE_TAC [CL_Cached_formerSortLoopI_def] >> simp []
QED

(* Lean: ConLeche.Cached.formerNeverZeroI_congr  Verify_Cached_KnotCongr.lean:366 *)
Theorem CL_Cached_formerNeverZeroI_congr:
  !(mode:CL_CheckMode) (eager:bool) (fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(fe2:CL_FEnv).
       CL_FEnv_ok fe2 ==>
       (!(lv:num).
          CL_FEnv_findQ fe1 = CL_FEnv_findQ fe2 ==>
          CL_Cached_SlotsEq mode fe1 fe2 lv ==>
          CL_Cached_formerNeverZeroI mode fe1 eager lv = CL_Cached_formerNeverZeroI mode fe2 eager lv))
Proof
  rpt strip_tac >>
  use_congr CL_Cached_formerSortLoopI_congr
    `CL_Cached_formerSortLoopI mode fe1 eager lv =
     CL_Cached_formerSortLoopI mode fe2 eager lv` >>
  ext `cv` >> ext `caps` >> ext `us` >>
  ONCE_REWRITE_TAC [CL_Cached_formerNeverZeroI_def] >> simp []
QED

(* Lean: ConLeche.Cached.familyNeverZeroI_congr  Verify_Cached_KnotCongr.lean:372 *)
Theorem CL_Cached_familyNeverZeroI_congr:
  !(mode:CL_CheckMode) (eager:bool) (fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(fe2:CL_FEnv).
       CL_FEnv_ok fe2 ==>
       (!(lv:num).
          CL_FEnv_findQ fe1 = CL_FEnv_findQ fe2 ==>
          CL_Cached_SlotsEq mode fe1 fe2 lv ==>
          CL_Cached_familyNeverZeroI mode fe1 eager lv = CL_Cached_familyNeverZeroI mode fe2 eager lv))
Proof
  rpt strip_tac >>
  use_congr CL_Cached_formerNeverZeroI_congr
    `CL_Cached_formerNeverZeroI mode fe1 eager lv =
     CL_Cached_formerNeverZeroI mode fe2 eager lv` >>
  ext `cv` >> ext `caps` >> ext `us` >>
  ONCE_REWRITE_TAC [CL_Cached_familyNeverZeroI_def] >> simp []
QED

(* Lean: ConLeche.Cached.iotaCase3I_congr  Verify_Cached_KnotCongr.lean:377 *)
Theorem CL_Cached_iotaCase3I_congr:
  !(mode:CL_CheckMode) (eager:bool) (fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(fe2:CL_FEnv).
       CL_FEnv_ok fe2 ==>
       (!(lv:num).
          CL_FEnv_findQ fe1 = CL_FEnv_findQ fe2 ==>
          CL_Cached_SlotsEq mode fe1 fe2 lv ==>
          CL_Cached_iotaCase3I mode fe1 eager lv = CL_Cached_iotaCase3I mode fe2 eager lv))
Proof
  rpt strip_tac >>
  use_congr CL_Cached_formerNeverZeroI_congr
    `CL_Cached_formerNeverZeroI mode fe1 eager lv =
     CL_Cached_formerNeverZeroI mode fe2 eager lv` >>
  ext `findQ` >> ext `isK` >> ext `cv` >> ext `us` >>
  ONCE_REWRITE_TAC [CL_Cached_iotaCase3I_def] >> simp []
QED

(* Lean: ConLeche.Cached.majorToCtorI_congr  Verify_Cached_KnotCongr.lean:383 *)
Theorem CL_Cached_majorToCtorI_congr:
  !(mode:CL_CheckMode) (eager:bool) (fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(fe2:CL_FEnv).
       CL_FEnv_ok fe2 ==>
       (!(lv:num).
          CL_FEnv_findQ fe1 = CL_FEnv_findQ fe2 ==>
          CL_FEnv_findTableQ fe1 = CL_FEnv_findTableQ fe2 ==>
          CL_Cached_SlotsEq mode fe1 fe2 lv ==>
          CL_Cached_majorToCtorI mode fe1 eager lv = CL_Cached_majorToCtorI mode fe2 eager lv))
Proof
  rpt strip_tac >>
  use_congr CL_Cached_ctorViewC_congr
    `CL_Cached_ctorViewC fe1 = CL_Cached_ctorViewC fe2` >>
  use_congr CL_Cached_andRescueSlotsF_congr
    `CL_FEnv_andRescueSlotsF fe1 = CL_FEnv_andRescueSlotsF fe2` >>
  use_congr CL_Cached_familyNeverZeroI_congr
    `CL_Cached_familyNeverZeroI mode fe1 eager lv =
     CL_Cached_familyNeverZeroI mode fe2 eager lv` >>
  use_congr CL_Cached_proofIrrelI_congr
    `CL_Cached_proofIrrelI mode fe1 eager lv =
     CL_Cached_proofIrrelI mode fe2 eager lv` >>
  slots >> ext `depth` >> ext `recName` >> ext `isK` >> ext `rules` >> ext `major` >>
  ONCE_REWRITE_TAC [CL_Cached_majorToCtorI_def] >> simp []
QED

(* Lean: ConLeche.Cached.litMajorToCtorI_congr  Verify_Cached_KnotCongr.lean:391 *)
Theorem CL_Cached_litMajorToCtorI_congr:
  !(mode:CL_CheckMode) (eager:bool) (fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(fe2:CL_FEnv).
       CL_FEnv_ok fe2 ==>
       (!(lv:num).
          CL_FEnv_findQ fe1 = CL_FEnv_findQ fe2 ==>
          CL_Cached_SlotsEq mode fe1 fe2 lv ==>
          CL_Cached_litMajorToCtorI mode fe1 eager lv = CL_Cached_litMajorToCtorI mode fe2 eager lv))
Proof
  rpt strip_tac >>
  use_congr CL_FEnv_strLit_congr `fe1.strLit <=> fe2.strLit` >>
  use_congr CL_Cached_litToCtorIfNatI_congr
    `CL_Cached_litToCtorIfNatI fe1 = CL_Cached_litToCtorIfNatI fe2` >>
  slots >> ext `depth` >> ext `e` >>
  ONCE_REWRITE_TAC [CL_Cached_litMajorToCtorI_def] >> simp []
QED
