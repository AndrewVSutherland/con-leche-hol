Theory CL3_Verify_Cached_BridgeC_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Kernel_Name CLT3_Kernel_FEnv CLT3_Kernel_DeclCheck CLT3_Kernel_Error CLT_Kernel_Expr
  CLT3_Kernel_CheckerBase CLT3_Cached_StateC CLT3_Kernel_NatOpPinSet CLT3_Kernel_Env CLT3_Cached_CheckerC
  CLT3_Cached_ParsedC CL3_Verify_Cached_PinOverlay_1 CL3_Verify_CheckerF_1 CL3_Verify_CheckerF_2
  CL3_Verify_CheckerF_3 CL3_Verify_EnvBound_1 CL3_Kernel_CoreDefs_1 CL3_Kernel_Checker_1 CL3_Kernel_DeclCheck_1
  CL3_Verify_Cached_PinsC_1 CL3_Verify_Cached_BridgeC_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem overlay_mkFEnv_find_fun[local]:
  !env ci.
    CL_FEnv_findQ (CL_FEnv_overlay (CL_mkFEnv env) [ci]) =
    CL_FEnv_findQ (CL_mkFEnv <| consts := ci :: env.consts; tables := env.tables |>)
Proof
  rpt gen_tac >>
  `(CL_mkFEnv env).ovl = []` by simp [CL_mkFEnv_def, CL_FEnv_ofParts_def] >>
  mp_tac (Q.SPEC `CL_mkFEnv env` CL_Cached_findQ_overlay_push) >>
  simp [CL_FEnv_ok_mkFEnv, CL_push_mkFEnv] >>
  metis_tac []
QED

(* Lean: ConLeche.Cached.find?_overlay_mkFEnv  Verify_Cached_BridgeC.lean:97 *)
Theorem CL_Cached_findQ_overlay_mkFEnv:
  !(env:CL_Env) (ci:CL_ConstantInfo) (n:CL_Name).
    CL_FEnv_findQ (CL_FEnv_overlay (CL_mkFEnv env) [ci]) n =
      CL_Env_findQ <| consts := (ci :: env.consts) ; tables := env.tables |> n
Proof
  rpt gen_tac >>
  simp [overlay_mkFEnv_find_fun, CL_mkFEnv_findQ]
QED

(* Lean: ConLeche.Cached.natOpGuardF_overlay  Verify_Cached_BridgeC.lean:101 *)
Theorem CL_Cached_natOpGuardF_overlay:
  !(env:CL_Env) (ci:CL_ConstantInfo) (c:CL_Name).
    CL_natOpGuardF (CL_FEnv_overlay (CL_mkFEnv env) [ci]) c <=>
      CL_natOpGuard <| consts := (ci :: env.consts) ; tables := env.tables |> c
Proof
  rpt gen_tac >>
  `CL_natOpGuardF (CL_FEnv_overlay (CL_mkFEnv env) [ci]) =
   CL_natOpGuardF (CL_mkFEnv <| consts := ci :: env.consts; tables := env.tables |>)` by
    (irule CL_Cached_natOpGuardF_congr >>
     simp [CL_FEnv_ok_overlay, CL_FEnv_ok_mkFEnv, overlay_mkFEnv_find_fun]) >>
  simp [CL_natOpGuardF_eq]
QED

(* Lean: ConLeche.Cached.natOpStoredOkF_overlay  Verify_Cached_BridgeC.lean:106 *)
Theorem CL_Cached_natOpStoredOkF_overlay:
  !(env:CL_Env) (ci:CL_ConstantInfo) (n:CL_Name).
    CL_natOpStoredOkF (CL_FEnv_overlay (CL_mkFEnv env) [ci]) n <=>
      CL_natOpStoredOk <| consts := (ci :: env.consts) ; tables := env.tables |> n
Proof
  rpt gen_tac >>
  `CL_natOpStoredOkF (CL_FEnv_overlay (CL_mkFEnv env) [ci]) =
   CL_natOpStoredOkF (CL_mkFEnv <| consts := ci :: env.consts; tables := env.tables |>)` by
    (irule CL_Cached_natOpStoredOkF_congr >>
     simp [CL_FEnv_ok_overlay, CL_FEnv_ok_mkFEnv, overlay_mkFEnv_find_fun]) >>
  simp [CL_natOpStoredOkF_eq]
QED

(* Lean: ConLeche.Cached.checkReducePinF_overlay  Verify_Cached_BridgeC.lean:112 *)
Theorem CL_Cached_checkReducePinF_overlay:
  !(ops:CL_CheckerOps) (env:CL_Env) (ci:CL_ConstantInfo) (c:CL_Name) (value:CL_Expr).
    CL_checkReducePinF_CheckCM ops (CL_mkFEnv env) (CL_FEnv_overlay (CL_mkFEnv env) [ci]) c value =
      CL_checkReducePin_CheckCM ops env <| consts := (ci :: env.consts) ; tables := env.tables |> c value
Proof
  rpt gen_tac >>
  simp [GSYM CL_checkReducePinF_eq_CheckCM] >>
  irule CL_Cached_checkReducePinF_congr2_CheckCM >>
  simp [CL_FEnv_ok_overlay, CL_FEnv_ok_mkFEnv, overlay_mkFEnv_find_fun]
QED

(* Lean: ConLeche.Cached.checkDivModPinF_overlay  Verify_Cached_BridgeC.lean:119 *)
Theorem CL_Cached_checkDivModPinF_overlay:
  !(pins:CL_NatOpPinSet list) (ops:CL_CheckerOps) (env:CL_Env) (ci:CL_ConstantInfo) (c:CL_Name).
    CL_checkDivModPinF_CheckCM ops pins (CL_mkFEnv env) (CL_FEnv_overlay (CL_mkFEnv env) [ci]) c =
      CL_checkDivModPin_CheckCM ops pins env <| consts := (ci :: env.consts) ; tables := env.tables |> c
Proof
  rpt gen_tac >>
  simp [GSYM CL_checkDivModPinF_eq_CheckCM] >>
  irule CL_Cached_checkDivModPinF_congr2_CheckCM >>
  simp [CL_FEnv_ok_overlay, CL_FEnv_ok_mkFEnv, overlay_mkFEnv_find_fun]
QED

(* Lean: ConLeche.Cached.checkReducePinC_overlay  Verify_Cached_BridgeC.lean:126 *)
Theorem CL_Cached_checkReducePinC_overlay:
  !(mode:CL_CheckMode) (env:CL_Env) (ci:CL_ConstantInfo) (c:CL_Name) (value:CL_Expr).
    CL_Cached_checkReducePinC mode (CL_mkFEnv env) (CL_FEnv_overlay (CL_mkFEnv env) [ci]) c value =
      CL_checkReducePin_CheckCM (CL_Cached_sharedOpsC mode (CL_mkFEnv env)) env
        <| consts := (ci :: env.consts) ; tables := env.tables |>
        c
        value
Proof
  simp [CL_Cached_checkReducePinC_eq, CL_FEnv_ok_overlay, CL_FEnv_ok_mkFEnv,
        CL_Cached_checkReducePinF_overlay]
QED

(* Lean: ConLeche.Cached.checkDivModPinC_overlay  Verify_Cached_BridgeC.lean:133 *)
Theorem CL_Cached_checkDivModPinC_overlay:
  !(pins:CL_NatOpPinSet list) (mode:CL_CheckMode) (env:CL_Env) (ci:CL_ConstantInfo) (c:CL_Name).
    CL_Cached_checkDivModPinC mode pins (CL_mkFEnv env) (CL_FEnv_overlay (CL_mkFEnv env) [ci]) c =
      CL_checkDivModPin_CheckCM (CL_Cached_sharedOpsC mode (CL_mkFEnv env)) pins env
        <| consts := (ci :: env.consts) ; tables := env.tables |>
        c
Proof
  simp [CL_Cached_checkDivModPinC_eq, CL_FEnv_ok_overlay, CL_FEnv_ok_mkFEnv,
        CL_Cached_checkDivModPinF_overlay]
QED
