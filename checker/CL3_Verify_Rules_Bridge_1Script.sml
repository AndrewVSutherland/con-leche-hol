Theory CL3_Verify_Rules_Bridge_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT3_Kernel_Env CLT_Kernel_Env CLT3_Kernel_Error CLT_Rules_Rel CL3_Verify_Rules_Defs_1
  CL3_Verify_Rules_InferBridge_1 CL3_Verify_Rules_RedBridge_1 CL3_Verify_Rules_RedBridge_2
  CL3_Verify_Rules_RedBridge_3 CL3_Verify_Rules_DefEqBridge_1 CL3_Verify_Rules_DefEqBridge_2
  CL3_Verify_Rules_DefEqBridge_3 CL3_Verify_Rules_DefEqBridge_4 CL3_Kernel_TypeChecker_1 CL3_Kernel_CoreIO_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Rules.bridgeAt  Verify_Rules_Bridge.lean:24 *)
Theorem CL_Rules_bridgeAt:
  !(env:CL_Env) (fuel:num) (eager:bool).
    CL_Rules_WhnfCoreBridge CL_CheckMode_verified eager env fuel /\
    CL_Rules_WhnfBridge CL_CheckMode_verified eager env fuel /\
    CL_Rules_DefEqBridge CL_CheckMode_verified eager env fuel /\
    CL_Rules_InferBridge CL_CheckMode_verified eager env fuel /\
    CL_Rules_InferIOBridge CL_CheckMode_verified eager env fuel
Proof
  gen_tac >> Induct
  >- simp [CL_Rules_whnfCore_bridge_zero, CL_Rules_whnf_bridge_zero,
           CL_Rules_defeq_bridge_zero, CL_Rules_infer_bridge_zero,
           CL_Rules_inferIO_bridge_zero] >>
  gen_tac >>
  first_x_assum (fn ih =>
    strip_assume_tac (SPEC T ih) >>
    strip_assume_tac (Q.SPEC `eager` ih)) >>
  rewrite_tac [ADD1] >> rpt conj_tac
  >- (irule CL_Rules_whnfCore_bridge_succ >> simp [])
  >- (irule CL_Rules_whnf_bridge_succ >> simp [])
  >- (irule CL_Rules_defeq_bridge_succ >> simp [])
  >- (irule CL_Rules_infer_bridge_succ >> simp [])
  >- (irule CL_Rules_inferIO_bridge_succ >> simp [])
QED

(* Lean: ConLeche.Rules.bridge  Verify_Rules_Bridge.lean:48 *)
Theorem CL_Rules_bridge:
  !(env:CL_Env) (fuel:num).
    CL_Rules_WhnfCoreBridge CL_CheckMode_verified F env fuel /\
    CL_Rules_WhnfBridge CL_CheckMode_verified F env fuel /\
    CL_Rules_DefEqBridge CL_CheckMode_verified F env fuel /\
    CL_Rules_InferBridge CL_CheckMode_verified F env fuel /\
    CL_Rules_InferIOBridge CL_CheckMode_verified F env fuel
Proof
  simp [CL_Rules_bridgeAt]
QED

(* Lean: ConLeche.Rules.whnfCore_bridge  Verify_Rules_Bridge.lean:55 *)
Theorem CL_Rules_whnfCore_bridge:
  !(env:CL_Env) (fuel:num) (d:num) (e:CL_Expr) (e':CL_Expr).
    CL_whnfCore CL_CheckMode_verified F env fuel d e F = CL_Except_ok e' ==> CL_Rules_Red env d e e'
Proof
  rpt gen_tac >>
  mp_tac (Q.SPECL [`env`, `fuel`] CL_Rules_bridge) >>
  simp [CL_Rules_WhnfCoreBridge_def] >> metis_tac []
QED

(* Lean: ConLeche.Rules.whnf_bridge  Verify_Rules_Bridge.lean:59 *)
Theorem CL_Rules_whnf_bridge:
  !(env:CL_Env) (fuel:num) (d:num) (e:CL_Expr) (e':CL_Expr).
    CL_whnf CL_CheckMode_verified F env fuel d e = CL_Except_ok e' ==> CL_Rules_Red env d e e'
Proof
  rpt gen_tac >>
  mp_tac (Q.SPECL [`env`, `fuel`] CL_Rules_bridge) >>
  simp [CL_Rules_WhnfBridge_def] >> metis_tac []
QED

(* Lean: ConLeche.Rules.isDefEqCore_bridge  Verify_Rules_Bridge.lean:63 *)
Theorem CL_Rules_isDefEqCore_bridge:
  !(env:CL_Env) (fuel:num) (d:num) (a:CL_Expr) (b:CL_Expr).
    CL_isDefEqCore CL_CheckMode_verified F env fuel d a b = CL_Except_ok T ==> CL_Rules_DefEq env d a b
Proof
  rpt gen_tac >>
  mp_tac (Q.SPECL [`env`, `fuel`] CL_Rules_bridge) >>
  simp [CL_Rules_DefEqBridge_def] >> metis_tac []
QED

(* Lean: ConLeche.Rules.inferTypeCore_bridge  Verify_Rules_Bridge.lean:67 *)
Theorem CL_Rules_inferTypeCore_bridge:
  !(env:CL_Env) (fuel:num) (d:num) (e:CL_Expr) (t:CL_Expr).
    CL_inferTypeCore CL_CheckMode_verified F env fuel d e = CL_Except_ok t ==>
    CL_Rules_Infer env CL_Rules_Grade_full d e t
Proof
  rpt gen_tac >>
  mp_tac (Q.SPECL [`env`, `fuel`] CL_Rules_bridge) >>
  simp [CL_Rules_InferBridge_def] >> metis_tac []
QED

(* Lean: ConLeche.Rules.inferTypeCoreIO_bridge  Verify_Rules_Bridge.lean:71 *)
Theorem CL_Rules_inferTypeCoreIO_bridge:
  !(env:CL_Env) (fuel:num) (d:num) (e:CL_Expr) (t:CL_Expr).
    CL_inferTypeCoreIO CL_CheckMode_verified F env fuel d e = CL_Except_ok t ==>
    CL_Rules_Infer env CL_Rules_Grade_io d e t
Proof
  rpt gen_tac >>
  mp_tac (Q.SPECL [`env`, `fuel`] CL_Rules_bridge) >>
  simp [CL_Rules_InferIOBridge_def] >> metis_tac []
QED
