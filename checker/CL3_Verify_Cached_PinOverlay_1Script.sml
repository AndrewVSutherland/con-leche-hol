Theory CL3_Verify_Cached_PinOverlay_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_Basis_Names CLT3_Kernel_DeclCheck CLT3_Kernel_FEnv
  CLT_Kernel_CoreDefs CLT3_Kernel_CoreDefs CLT3_Kernel_StdAxioms CLT3_Kernel_TrustAxioms CLT3_Kernel_Error
  CLT3_Kernel_NatOpPinSet CLT3_Kernel_Name CLT3_Kernel_CheckerBase CL3_Kernel_DeclCheck_1
  CL3_Verify_Cached_BlockOverlay_1 CL3_Verify_Cached_BlockOverlay_2 CL3_Verify_Cached_BlockOverlay_3
  CL3_Verify_Cached_BlockOverlay_4 CL3_Verify_Cached_BlockOverlay_5 CL3_Verify_Cached_BlockOverlay_6
  CL3_Verify_Cached_BlockOverlay_7
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.natOpCodF_congr  Verify_Cached_PinOverlay.lean:31 *)
Theorem CL_Cached_natOpCodF_congr:
  !(fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(fe2:CL_FEnv).
       CL_FEnv_ok fe2 ==>
       CL_FEnv_findQ fe1 = CL_FEnv_findQ fe2 ==>
       (!(c:CL_Name) (e:CL_Expr). CL_natOpCodF fe1 c e <=> CL_natOpCodF fe2 c e))
Proof
  rpt strip_tac >> asm_rewrite_tac [CL_natOpCodF_def]
QED

(* Lean: ConLeche.Cached.natOpTyPinnedF_congr  Verify_Cached_PinOverlay.lean:35 *)
Theorem CL_Cached_natOpTyPinnedF_congr:
  !(fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(fe2:CL_FEnv).
       CL_FEnv_ok fe2 ==>
       CL_FEnv_findQ fe1 = CL_FEnv_findQ fe2 ==>
       (!(c:CL_Name) (ty:CL_Expr). CL_natOpTyPinnedF fe1 c ty <=> CL_natOpTyPinnedF fe2 c ty))
Proof
  rpt strip_tac >>
  `!c e. CL_natOpCodF fe1 c e <=> CL_natOpCodF fe2 c e` by
    metis_tac [CL_Cached_natOpCodF_congr] >>
  asm_rewrite_tac [CL_natOpTyPinnedF_def]
QED

(* Lean: ConLeche.Cached.natOpStoredOkF_congr  Verify_Cached_PinOverlay.lean:39 *)
Theorem CL_Cached_natOpStoredOkF_congr:
  !(fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(fe2:CL_FEnv).
       CL_FEnv_ok fe2 ==>
       CL_FEnv_findQ fe1 = CL_FEnv_findQ fe2 ==>
       CL_natOpStoredOkF fe1 = CL_natOpStoredOkF fe2)
Proof
  rpt strip_tac >>
  `!c ty. CL_natOpTyPinnedF fe1 c ty <=> CL_natOpTyPinnedF fe2 c ty` by
    metis_tac [CL_Cached_natOpTyPinnedF_congr] >>
  asm_rewrite_tac [FUN_EQ_THM, CL_natOpStoredOkF_def]
QED

(* Lean: ConLeche.Cached.natOpGuardF_congr  Verify_Cached_PinOverlay.lean:43 *)
Theorem CL_Cached_natOpGuardF_congr:
  !(fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(fe2:CL_FEnv).
       CL_FEnv_ok fe2 ==> CL_FEnv_findQ fe1 = CL_FEnv_findQ fe2 ==> CL_natOpGuardF fe1 = CL_natOpGuardF fe2)
Proof
  rpt strip_tac >>
  asm_rewrite_tac [FUN_EQ_THM, CL_natOpGuardF_def, CL_natLitSupportedF_def]
QED

(* Lean: ConLeche.Cached.divModEnvGuardF_congr  Verify_Cached_PinOverlay.lean:47 *)
Theorem CL_Cached_divModEnvGuardF_congr:
  !(fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(fe2:CL_FEnv).
       CL_FEnv_ok fe2 ==>
       CL_FEnv_findQ fe1 = CL_FEnv_findQ fe2 ==>
       CL_divModEnvGuardF fe1 = CL_divModEnvGuardF fe2)
Proof
  rpt strip_tac >>
  `CL_natOpGuardF fe1 = CL_natOpGuardF fe2` by
    metis_tac [CL_Cached_natOpGuardF_congr] >>
  `CL_natOpStoredOkF fe1 = CL_natOpStoredOkF fe2` by
    metis_tac [CL_Cached_natOpStoredOkF_congr] >>
  asm_rewrite_tac [FUN_EQ_THM, CL_divModEnvGuardF_def]
QED

(* Lean: ConLeche.Cached.reduceStoredOkF_congr  Verify_Cached_PinOverlay.lean:52 *)
Theorem CL_Cached_reduceStoredOkF_congr:
  !(fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(fe2:CL_FEnv).
       CL_FEnv_ok fe2 ==>
       CL_FEnv_findQ fe1 = CL_FEnv_findQ fe2 ==>
       CL_reduceStoredOkF fe1 = CL_reduceStoredOkF fe2)
Proof
  rpt strip_tac >> asm_rewrite_tac [FUN_EQ_THM, CL_reduceStoredOkF_def]
QED

(* Lean: ConLeche.Cached.checkDivModPinF_congr2  Verify_Cached_PinOverlay.lean:58 *)
Theorem CL_Cached_checkDivModPinF_congr2_CheckCM:
  !(fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(fe2:CL_FEnv).
       CL_FEnv_ok fe2 ==>
       (!(ops:CL_CheckerOps) (pins:CL_NatOpPinSet list) (fe:CL_FEnv).
          CL_FEnv_ok fe ==>
          CL_FEnv_findQ fe1 = CL_FEnv_findQ fe2 ==>
          (!(c:CL_Name).
             CL_checkDivModPinF_CheckCM ops pins fe fe1 c = CL_checkDivModPinF_CheckCM ops pins fe fe2 c)))
Proof
  rpt strip_tac >>
  `CL_divModEnvGuardF fe1 = CL_divModEnvGuardF fe2` by
    metis_tac [CL_Cached_divModEnvGuardF_congr] >>
  asm_rewrite_tac [CL_checkDivModPinF_CheckCM_def]
QED

(* Lean: ConLeche.Cached.checkReducePinF_congr2  Verify_Cached_PinOverlay.lean:63 *)
Theorem CL_Cached_checkReducePinF_congr2_CheckCM:
  !(fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(fe2:CL_FEnv).
       CL_FEnv_ok fe2 ==>
       (!(ops:CL_CheckerOps) (fe:CL_FEnv).
          CL_FEnv_ok fe ==>
          CL_FEnv_findQ fe1 = CL_FEnv_findQ fe2 ==>
          (!(c:CL_Name) (value:CL_Expr).
             CL_checkReducePinF_CheckCM ops fe fe1 c value = CL_checkReducePinF_CheckCM ops fe fe2 c value)))
Proof
  rpt strip_tac >>
  `CL_reduceStoredOkF fe1 = CL_reduceStoredOkF fe2` by
    metis_tac [CL_Cached_reduceStoredOkF_congr] >>
  asm_rewrite_tac [CL_checkReducePinF_CheckCM_def]
QED

(* Lean: ConLeche.Cached.find?_overlay_push  Verify_Cached_PinOverlay.lean:70 *)
Theorem CL_Cached_findQ_overlay_push:
  !(fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    fe.ovl = [] ==>
    (!(ci:CL_ConstantInfo). CL_FEnv_findQ (CL_FEnv_overlay fe [ci]) = CL_FEnv_findQ (CL_FEnv_push fe ci))
Proof
  rpt strip_tac >>
  drule_all CL_Cached_findQ_overlay_pushAll >>
  disch_then (qspec_then `[ci]` mp_tac) >>
  simp [CL_FEnv_pushAll_def]
QED
