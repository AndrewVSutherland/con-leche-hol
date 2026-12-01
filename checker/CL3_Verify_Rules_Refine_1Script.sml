Theory CL3_Verify_Rules_Refine_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Kernel_ExprOps CLT_Rules_Rel CLT_Kernel_Env CLT3_Kernel_Error CLT_Kernel_Name CLT3_Kernel_Env
  CLT3_Kernel_CheckerBase CL3_Kernel_Inductives_Positivity_1 CL3_Kernel_CheckerBase_1 CL3_Verify_Rules_Bridge_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Rules.TeleRed  Verify_Rules_Refine.lean:46 *)
Definition CL_Rules_TeleRed_def:
  ((CL_Rules_TeleRed : CL_Env -> num -> num -> CL_Expr -> CL_Expr list -> CL_Level -> bool) (env:CL_Env)
     (i:num)
     0
     (e:CL_Expr)
     []
     (s:CL_Level) <=>
     CL_Rules_Red env i e (CL_Expr_sort s)) /\
  ((CL_Rules_TeleRed : CL_Env -> num -> num -> CL_Expr -> CL_Expr list -> CL_Level -> bool) (env:CL_Env)
     (i:num)
     (SUC (n:num))
     (e:CL_Expr)
     ((dom:CL_Expr) :: (bs:CL_Expr list))
     (s:CL_Level) <=>
     (?(body:CL_Expr).
        CL_Rules_Red env i e (CL_Expr_forallE dom body) /\
        CL_Rules_TeleRed env (i + 1) n (CL_Expr_instantiate1 body (CL_Expr_fvar i dom) 0) bs s)) /\
  ((CL_Rules_TeleRed : CL_Env -> num -> num -> CL_Expr -> CL_Expr list -> CL_Level -> bool) (env:CL_Env) _ _
     _
     _
     _ <=>
     F)
End

(* Lean: ConLeche.Rules.whnfTelescope_teleRed  Verify_Rules_Refine.lean:65 *)
Theorem CL_Rules_whnfTelescope_teleRed:
  !(env:CL_Env) (FF:num) (i:num) (n:num) (e:CL_Expr) (bs:CL_Expr list) (s:CL_Level).
    CL_whnfTelescope_CheckM (CL_fueledOps CL_CheckMode_verified FF) env i n e = CL_Except_ok (bs, s) ==>
    CL_Rules_TeleRed env i n e bs s
Proof
  gen_tac >> gen_tac >> Induct_on `n` >>
  rpt gen_tac >>
  simp [Once CL_whnfTelescope_CheckM_def, CL_fueledOps_def,
        CL_Except_bind_ok] >>
  strip_tac >> rename1 `CL_whnf _ _ _ _ _ _ = CL_Except_ok w` >>
  Cases_on `w` >> gvs [CL_Except_bind_ok] >-
    (simp [CL_Rules_TeleRed_def] >> metis_tac [CL_Rules_whnf_bridge]) >>
  rename1 `CL_whnfTelescope_CheckM _ _ _ _ _ = CL_Except_ok p` >>
  PairCases_on `p` >> gvs [CL_Rules_TeleRed_def, GSYM CL_fueledOps_def] >>
  metis_tac [CL_Rules_whnf_bridge]
QED
