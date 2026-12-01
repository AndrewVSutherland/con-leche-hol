Theory CL3_Verify_Cached_NestPosC_7
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Verify_Shift CLT3_Kernel_Inductives_Positivity CLT_Kernel_Name CL_Verify_InstLevels_1 CLT_Kernel_Level
  CLT_Kernel_Env CLT_Kernel_ExprOps CL3_Kernel_Inductives_Positivity_1 CL3_Verify_Inductives_NestCallSyn_1
  CL3_Verify_Inductives_NestCallSyn_2 CL3_Verify_Cached_Grind_1 CL3_Verify_Cached_Grind_2
  CL3_Verify_Cached_Grind_3 CL3_Verify_Cached_Grind_4 CL3_Verify_Cached_Grind_5 CL3_Verify_Cached_Grind_6
  CL3_Verify_Cached_Grind_7 CL3_Verify_Cached_Grind_8 CL3_Verify_Inductives_ReplaceApps_1
  CL3_Verify_Inductives_ReplaceApps_2 CL3_Verify_Inductives_ReplaceApps_3 CL3_Verify_Inductives_ReplaceApps_4
  CL3_Verify_Cached_NestPosC_1 CL3_Verify_Cached_NestPosC_2 CL3_Verify_Cached_NestPosC_3
  CL3_Verify_Cached_NestPosC_4 CL3_Verify_Cached_NestPosC_5 CL3_Verify_Cached_NestPosC_6
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.closeTelescope_wscopedA  Verify_Cached_NestPosC.lean:325 *)
Theorem CL_Cached_closeTelescope_wscopedA:
  !(nds:CL_Expr list) (i:num) (body:CL_Expr).
    CL_Cached_TeleWS i nds ==>
    CL_Expr_WScoped (i + LENGTH nds) body ==>
    CL_Expr_WScoped i (CL_closeTelescope nds i body)
Proof
  simp [CL_Cached_TeleWS_def, CL_closeTelescope_wscoped]
QED

(* Lean: ConLeche.Cached.OutWS  Verify_Cached_NestPosC.lean:332 *)
Definition CL_Cached_OutWS_def:
  (CL_Cached_OutWS : num -> CL_NestFieldKind list # CL_Expr -> bool) (hi:num)
    (oo:CL_NestFieldKind list # CL_Expr) <=>
    CL_Expr_WScoped hi (SND oo)
End

(* Lean: ConLeche.Cached.OutWS.eq  Verify_Cached_NestPosC.lean:335 *)
Theorem CL_Cached_OutWS_eq:
  !(hi:num) (ks:CL_NestFieldKind list) (e:CL_Expr). CL_Cached_OutWS hi (ks, e) <=> CL_Expr_WScoped hi e
Proof
  simp [CL_Cached_OutWS_def]
QED

(* Lean: ConLeche.Cached.wscoped_nestCrest  Verify_Cached_NestPosC.lean:338 *)
Theorem CL_Cached_wscoped_nestCrest:
  !(names:CL_Name list) (us:CL_Level list) (ds:CL_Expr list) (holes:CL_Expr list) (d:num) (cv:CL_ConstantVal) (ks:CL_Name list) (crest:CL_Expr).
    ~CL_Expr_hasFvar cv.type ==>
    LENGTH names <= LENGTH holes ==>
    CL_Cached_AllWS d ds ==>
    CL_Cached_AllWS d holes ==>
    CL_nestCrest names us ds holes (CL_Expr_instantiateLevelParams ks us cv.type) = SOME crest ==>
    CL_Expr_WScoped d crest
Proof
  rpt strip_tac
  >> irule CL_WScoped_nestCrest
  >> qexistsl_tac [`CL_Expr_instantiateLevelParams ks us cv.type`, `ds`, `holes`, `names`, `us`]
  >> fs [CL_Expr_hasFvar_instantiateLevelParams, CL_Cached_AllWS_def, MEM_APPEND]
  >> metis_tac []
QED
