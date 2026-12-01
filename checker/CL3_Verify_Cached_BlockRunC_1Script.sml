Theory CL3_Verify_Cached_BlockRunC_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL_Verify_Shift_1 CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Verify_Shift CLT_Kernel_Env CL3_Verify_Shift_1
  CL3_Verify_Shift_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem fvarsBelow_zero_no_fvar[local]:
  !e. CL_Expr_fvarsBelow 0 e ==> ~CL_Expr_hasFvar e
Proof
  Induct >> simp [CL_Expr_fvarsBelow_def, CL_Expr_hasFvar_def] >> metis_tac []
QED

(* Lean: ConLeche.Cached.ws0_hasFvar  Verify_Cached_BlockRunC.lean:59 *)
Theorem CL_Cached_ws0_hasFvar:
  !(e:CL_Expr). CL_Expr_WScoped 0 e ==> ~CL_Expr_hasFvar e
Proof
  metis_tac [CL_Expr_WScoped_fvarsBelow, fvarsBelow_zero_no_fvar]
QED

(* Lean: ConLeche.Cached.ws_of_ws0  Verify_Cached_BlockRunC.lean:62 *)
Theorem CL_Cached_ws_of_ws0:
  !(d:num) (e:CL_Expr). CL_Expr_WScoped 0 e ==> CL_Expr_WScoped d e
Proof
  metis_tac [CL_Cached_ws0_hasFvar, CL_Expr_WScoped_of_not_hasFvar]
QED

(* Lean: ConLeche.Cached.CvsWS  Verify_Cached_BlockRunC.lean:65 *)
Definition CL_Cached_CvsWS_def:
  (CL_Cached_CvsWS : CL_ConstantVal list -> bool) (l:CL_ConstantVal list) <=>
    !(cv:CL_ConstantVal). MEM cv l ==> CL_Expr_WScoped 0 cv.type
End

(* Lean: ConLeche.Cached.CvsWS.nil_eq  Verify_Cached_BlockRunC.lean:68 *)
Theorem CL_Cached_CvsWS_nil_eq:
  CL_Cached_CvsWS [] <=> T
Proof
  simp [CL_Cached_CvsWS_def]
QED

(* Lean: ConLeche.Cached.CvsWS.cons_eq  Verify_Cached_BlockRunC.lean:71 *)
Theorem CL_Cached_CvsWS_cons_eq:
  !(cv:CL_ConstantVal) (l:CL_ConstantVal list).
    CL_Cached_CvsWS (cv :: l) <=> CL_Expr_WScoped 0 cv.type /\ CL_Cached_CvsWS l
Proof
  simp [CL_Cached_CvsWS_def] >> metis_tac []
QED
