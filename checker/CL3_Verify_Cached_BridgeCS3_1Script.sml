Theory CL3_Verify_Cached_BridgeCS3_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_ExprOps CLT_Kernel_CoreDefs CLT_Kernel_Expr
  CLT_Verify_Shift CLT3_Cached_CheckerC CLT3_Cached_StateC CLT3_Kernel_Env CLT3_Kernel_FEnv
  CLT3_Kernel_Inductives_SumInstall CLT_Kernel_Env CLT_Kernel_ExprOps CLT_Kernel_Name CLT_Verify_EnvWF
  CL_T3Triple CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS
  CL_Verify_Denote_IndFrame_1 CL3_Kernel_Inductives_StructInstall_1 CL3_Kernel_Inductives_SumInstall_1
  CL3_Verify_BridgeDecl_1 CL3_Verify_BridgeDecl_2 CL3_Verify_BridgeDecl_3 CL3_Verify_BridgeDecl_4
  CL3_Verify_BridgeDecl_5 CL3_Verify_BridgeDecl_6 CL3_Verify_BridgeDecl_7 CL3_Verify_BridgeDecl_8
  CL3_Verify_BridgeDecl_9 CL3_Verify_BridgeDecl_10 CL3_Verify_BridgeDecl_11 CL3_Verify_BridgeDecl_12
  CL3_Verify_BridgeDecl_13 CL3_Verify_BridgeDecl_14 CL3_Verify_BridgeDecl_15 CL3_Verify_BridgeDecl_16
  CL3_Verify_BridgeDecl_17 CL3_Verify_BridgeDecl_18 CL3_Verify_BridgeDecl_19 CL3_Verify_Cached_Grind_1
  CL3_Verify_Cached_Grind_2 CL3_Verify_Cached_Grind_3 CL3_Verify_Cached_Grind_4 CL3_Verify_Cached_Grind_5
  CL3_Verify_Cached_Grind_6 CL3_Verify_Cached_Grind_7 CL3_Verify_Cached_Grind_8 CL3_Verify_Cached_SimC_1
  CL3_Verify_Cached_SimC_2 CL3_Verify_Cached_SimC_3 CL3_Verify_Cached_SimC_4 CL3_Verify_Cached_SimC_5
  CL3_Verify_Cached_SimC_6
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Prefer the trusted T3 constant over the same-named T2 constant. *)
val _ = Parse.temp_overload_on_by_nametype "CL_Expr_fvarTypeD"
  {Thy = "CLT3_Kernel_ExprOps", Name = "CL_Expr_fvarTypeD"};

(* Lean: ConLeche.Cached.openers_fvarTypeD_WScoped  Verify_Cached_BridgeCS3.lean:43 *)
Theorem CL_Cached_openers_fvarTypeD_WScoped:
  !(n:num) (off:num) (e:CL_Expr) (fvs:CL_Expr list) (body:CL_Expr).
    CL_openPisAtFvars n e off = SOME (fvs, body) ==>
    CL_Expr_WScoped off e ==>
    (!(i:num) (x:CL_Expr). oEL i fvs = SOME x ==> CL_Expr_WScoped (off + i) (CL_Expr_fvarTypeD x))
Proof
  rpt strip_tac >>
  `MEM x fvs` by metis_tac [oEL_EQ_EL, MEM_EL] >>
  `CL_Expr_WScoped (off + n) x` by metis_tac [CL_openPisAtFvars_WScoped] >>
  `?ty. x = CL_Expr_fvar (off + i) ty` by metis_tac [CL_openPisAtFvars_index] >>
  gvs [CL_Expr_WScoped_def, CLT3_Kernel_ExprOpsTheory.CL_Expr_fvarTypeD_def]
QED

(* Lean: ConLeche.Cached.openers_doms_WScoped  Verify_Cached_BridgeCS3.lean:57 *)
Theorem CL_Cached_openers_doms_WScoped:
  !(n:num) (off:num) (e:CL_Expr) (fvs:CL_Expr list) (body:CL_Expr).
    CL_openPisAtFvars n e off = SOME (fvs, body) ==>
    CL_Expr_WScoped off e ==>
    (!(i:num) (x:CL_Expr).
       oEL i (MAP CL_Expr_fvarTypeD fvs) = SOME x ==> (!(d:num). d = off + i ==> CL_Expr_WScoped d x))
Proof
  rpt strip_tac >> gvs [oEL_EQ_EL, EL_MAP] >>
  qspecl_then [`n`, `off`, `e`, `fvs`, `body`] mp_tac
    CL_Cached_openers_fvarTypeD_WScoped >>
  simp [oEL_EQ_EL] >> disch_then (qspec_then `i` mp_tac) >> simp []
QED

(* Lean: ConLeche.Cached.openers_body_WScoped  Verify_Cached_BridgeCS3.lean:71 *)
Theorem CL_Cached_openers_body_WScoped:
  !(n:num) (off:num) (e:CL_Expr) (fvs:CL_Expr list) (body:CL_Expr).
    CL_openPisAtFvars n e off = SOME (fvs, body) ==>
    CL_Expr_WScoped off e ==>
    CL_Expr_WScoped (off + n) body
Proof
  rpt strip_tac >>
  qspecl_then [`n`, `e`, `off`, `fvs`, `body`] mp_tac CL_openPisAtFvars_WScoped >>
  simp []
QED
