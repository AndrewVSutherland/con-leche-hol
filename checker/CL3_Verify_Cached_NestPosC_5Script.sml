Theory CL3_Verify_Cached_NestPosC_5
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Verify_Shift CL3_Verify_Cached_NestPosC_1 CL3_Verify_Cached_NestPosC_2 CL3_Verify_Cached_NestPosC_3
  CL3_Verify_Cached_NestPosC_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.TeleWS  Verify_Cached_NestPosC.lean:283 *)
Definition CL_Cached_TeleWS_def:
  (CL_Cached_TeleWS : num -> CL_Expr list -> bool) (i:num) (nds:CL_Expr list) <=>
    !(k:num) (nd:CL_Expr). oEL k nds = SOME nd ==> CL_Expr_WScoped (i + k) nd
End

(* Lean: ConLeche.Cached.TeleWS.nil_eq  Verify_Cached_NestPosC.lean:288 *)
Theorem CL_Cached_TeleWS_nil_eq:
  !(i:num). CL_Cached_TeleWS i [] <=> T
Proof
  simp [CL_Cached_TeleWS_def, oEL_def]
QED

(* Lean: ConLeche.Cached.TeleWS.cons_eq  Verify_Cached_NestPosC.lean:291 *)
Theorem CL_Cached_TeleWS_cons_eq:
  !(i:num) (x:CL_Expr) (xs:CL_Expr list).
    CL_Cached_TeleWS i (x :: xs) <=> CL_Expr_WScoped i x /\ CL_Cached_TeleWS (i + 1) xs
Proof
  rpt gen_tac >> simp [CL_Cached_TeleWS_def]
  >> PURE_ONCE_REWRITE_TAC [BETA_RULE (Q.SPEC
       ‘\k. !nd. oEL k (x::xs) = SOME nd ==> CL_Expr_WScoped (i + k) nd’
       FORALL_NUM)]
  >> ‘!k:num. i + SUC k = i + (k + 1)’ by decide_tac
  >> asm_simp_tac (srw_ss ()) [oEL_def]
QED
