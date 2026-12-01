Theory CL3_Verify_Cached_NestPosC_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Kernel_ExprOps CLT_Kernel_Name CLT3_Kernel_Inductives_Positivity CLT_Kernel_Expr CLT_Verify_Shift
  CL_Verify_Shift_1 CL_Verify_InstLevels_1 CLT_Kernel_Level CL3_Verify_Inductives_NestScope_1
  CL3_Verify_Inductives_NestScope_2 CL3_Verify_Cached_Grind_1 CL3_Verify_Cached_Grind_2
  CL3_Verify_Cached_Grind_3 CL3_Verify_Cached_Grind_4 CL3_Verify_Cached_Grind_5 CL3_Verify_Cached_Grind_6
  CL3_Verify_Cached_Grind_7 CL3_Verify_Cached_Grind_8 CL3_Kernel_Inductives_Positivity_1
  CL3_Verify_Inductives_ReplaceApps_1 CL3_Verify_Inductives_ReplaceApps_2 CL3_Verify_Inductives_ReplaceApps_3
  CL3_Verify_Inductives_ReplaceApps_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.CtorClosed  Verify_Cached_NestPosC.lean:55 *)
Definition CL_Cached_CtorClosed_def:
  (CL_Cached_CtorClosed : CL_ConstantVal # num -> bool) (c:CL_ConstantVal # num) <=>
    ~CL_Expr_hasFvar (FST c).type
End

(* Lean: ConLeche.Cached.CtorClosed.eq  Verify_Cached_NestPosC.lean:58 *)
Theorem CL_Cached_CtorClosed_eq:
  !(cv:CL_ConstantVal) (n:num). CL_Cached_CtorClosed (cv, n) <=> ~CL_Expr_hasFvar cv.type
Proof
  simp [CL_Cached_CtorClosed_def]
QED

(* Lean: ConLeche.Cached.nestContainer_closed  Verify_Cached_NestPosC.lean:61 *)
Theorem CL_Cached_nestContainer_closed:
  !(ctx:CL_NestCtx).
    CL_NestCtxOk ctx ==>
    (!(CC:CL_Name) (n:num) (L:(CL_ConstantVal # num) list).
       CL_nestContainer ctx CC = SOME (n, L) ==> CL_Cached_ListAll CL_Cached_CtorClosed L)
Proof
  rw [CL_Cached_ListAll_def, CL_Cached_CtorClosed_def, CL_NestCtxOk_def] >>
  metis_tac [CL_nestContainer_mem, CL_ConstantInfo_toConstantVal_def]
QED

(* Lean: ConLeche.Cached.InstWS  Verify_Cached_NestPosC.lean:68 *)
Definition CL_Cached_InstWS_def:
  (CL_Cached_InstWS : CL_Expr list -> CL_Expr -> bool) (ds:CL_Expr list) (e:CL_Expr) <=>
    !(d:num). CL_Cached_AllWS d ds ==> CL_Expr_WScoped d e
End

(* Lean: ConLeche.Cached.GrpWS  Verify_Cached_NestPosC.lean:72 *)
Definition CL_Cached_GrpWS_def:
  (CL_Cached_GrpWS : CL_Expr list -> CL_Name # CL_Expr -> bool) (ds:CL_Expr list) (x:CL_Name # CL_Expr) <=>
    CL_Cached_InstWS ds (SND x)
End

(* Lean: ConLeche.Cached.GrpWS.eq  Verify_Cached_NestPosC.lean:75 *)
Theorem CL_Cached_GrpWS_eq:
  !(ds:CL_Expr list) (n:CL_Name) (t:CL_Expr). CL_Cached_GrpWS ds (n, t) <=> CL_Cached_InstWS ds t
Proof
  simp [CL_Cached_GrpWS_def]
QED

(* Lean: ConLeche.Cached.nestCtx_find_closed  Verify_Cached_NestPosC.lean:78 *)
Theorem CL_Cached_nestCtx_find_closed:
  !(ctx:CL_NestCtx).
    CL_NestCtxOk ctx ==>
    (!(n:CL_Name) (cv:CL_ConstantVal) (caps:CL_IndCaps).
       ctx.findQ n = SOME (CL_ConstantInfo_indInfo cv caps) ==> ~CL_Expr_hasFvar cv.type)
Proof
  rw [CL_NestCtxOk_def] >>
  metis_tac [CL_ConstantInfo_toConstantVal_def]
QED

(* Lean: ConLeche.Cached.instWS_instPisWith  Verify_Cached_NestPosC.lean:82 *)
Theorem CL_Cached_instWS_instPisWith:
  !(ds:CL_Expr list) (ty:CL_Expr) (ks:CL_Name list) (us:CL_Level list) (r:CL_Expr).
    ~CL_Expr_hasFvar ty ==>
    CL_instPisWith ds (CL_Expr_instantiateLevelParams ks us ty) = SOME r ==>
    CL_Cached_InstWS ds r
Proof
  rw [CL_Cached_InstWS_def, CL_Cached_AllWS_def] >>
  irule CL_wscoped_instPisWith >>
  qexistsl_tac [`ds`, `CL_Expr_instantiateLevelParams ks us ty`] >>
  simp [CL_Expr_WScoped_of_not_hasFvar, CL_Expr_hasFvar_instantiateLevelParams]
QED
