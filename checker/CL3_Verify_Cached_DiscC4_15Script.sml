Theory CL3_Verify_Cached_DiscC4_15
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT3_Kernel_Env CLT_Kernel_Env CLT_Verify_Shift CL3_Verify_Fueled_1 CL3_Verify_Fueled_2 CL3_Verify_Fueled_3
  CL3_Verify_Fueled_4 CL3_Verify_Fueled_5 CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Verify_Cached_Grind_1
  CL3_Verify_Cached_Grind_2 CL3_Verify_Cached_Grind_3 CL3_Verify_Cached_Grind_4 CL3_Verify_Cached_Grind_5
  CL3_Verify_Cached_Grind_6 CL3_Verify_Cached_Grind_7 CL3_Verify_Cached_Grind_8 CL3_Verify_Cached_DiscC4_1
  CL3_Verify_Cached_DiscC4_2 CL3_Verify_Cached_DiscC4_3 CL3_Verify_Cached_DiscC4_5 CL3_Verify_Cached_DiscC4_6
  CL3_Verify_Cached_DiscC4_7 CL3_Verify_Cached_DiscC4_9 CL3_Verify_Cached_DiscC4_10 CL3_Verify_Cached_DiscC4_11
  CL3_Verify_Cached_DiscC4_12 CL3_Verify_Cached_DiscC4_13 CL3_Verify_Cached_DiscC4_14
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.PendOK  Verify_Cached_DiscC4.lean:527 *)
Definition CL_Cached_PendOK_def:
  (CL_Cached_PendOK : CL_CheckMode -> bool -> CL_Env -> bool -> num -> CL_Expr list -> CL_Expr -> bool)
    (mode:CL_CheckMode)
    (eager:bool)
    (env:CL_Env)
    (c:bool)
    (d:num)
    (pend:CL_Expr list)
    (e:CL_Expr) <=>
    !(k:CL_Expr).
      MEM k pend ==>
      CL_Expr_WScoped d k /\
      (!(v:CL_Expr).
         CL_Cached_Runs ((CL_fueledFns mode eager env).whnfCore c d e) v ==>
         CL_Cached_Runs ((CL_fueledFns mode eager env).whnfCore c d k) v)
End

(* Lean: ConLeche.Cached.PendOK.nil  Verify_Cached_DiscC4.lean:534 *)
Theorem CL_Cached_PendOK_nil:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (c:bool) (d:num) (e:CL_Expr).
    CL_Cached_PendOK mode eager env c d [] e
Proof
  simp [CL_Cached_PendOK_def]
QED

(* Lean: ConLeche.Cached.PendOK.self  Verify_Cached_DiscC4.lean:538 *)
Theorem CL_Cached_PendOK_self:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (c:bool) (d:num) (pend:CL_Expr list) (e:CL_Expr).
    CL_Cached_PendOK mode eager env c d pend e ==>
    CL_Expr_WScoped d e ==>
    CL_Cached_PendOK mode eager env c d (e :: pend) e
Proof
  simp [CL_Cached_PendOK_def] >>
  rpt gen_tac >> disch_tac >> disch_tac >> gen_tac >>
  strip_tac >> fs []
QED
