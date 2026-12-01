Theory CL3_Verify_Cached_Grind_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Prelude CLT_Verify_Shift CL_Verify_Shift_1 CLT3_Kernel_Core
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.AllWS  Verify_Cached_Grind.lean:226 *)
Definition CL_Cached_AllWS_def:
  (CL_Cached_AllWS : num -> CL_Expr list -> bool) (d:num) (xs:CL_Expr list) <=>
    !(x:CL_Expr). MEM x xs ==> CL_Expr_WScoped d x
End

(* Lean: ConLeche.Cached.AllWS.nil_eq  Verify_Cached_Grind.lean:229 *)
Theorem CL_Cached_AllWS_nil_eq:
  !(d:num). CL_Cached_AllWS d [] <=> T
Proof
  simp [CL_Cached_AllWS_def]
QED

(* Lean: ConLeche.Cached.AllWS.cons_eq  Verify_Cached_Grind.lean:232 *)
Theorem CL_Cached_AllWS_cons_eq:
  !(d:num) (x:CL_Expr) (xs:CL_Expr list).
    CL_Cached_AllWS d (x :: xs) <=> CL_Expr_WScoped d x /\ CL_Cached_AllWS d xs
Proof
  simp [CL_Cached_AllWS_def, DISJ_IMP_THM, FORALL_AND_THM]
QED

(* Lean: ConLeche.Cached.AllWS.reverse_eq  Verify_Cached_Grind.lean:236 *)
Theorem CL_Cached_AllWS_reverse_eq:
  !(d:num) (xs:CL_Expr list). CL_Cached_AllWS d (REVERSE xs) <=> CL_Cached_AllWS d xs
Proof
  simp [CL_Cached_AllWS_def, MEM_REVERSE]
QED

(* Lean: ConLeche.Cached.AllWS.append  Verify_Cached_Grind.lean:240 *)
Theorem CL_Cached_AllWS_append:
  !(d:num) (xs:CL_Expr list) (ys:CL_Expr list).
    CL_Cached_AllWS d xs ==> CL_Cached_AllWS d ys ==> CL_Cached_AllWS d (xs ++ ys)
Proof
  rw [CL_Cached_AllWS_def] >> metis_tac []
QED

(* Lean: ConLeche.Cached.AllWS.take  Verify_Cached_Grind.lean:248 *)
Theorem CL_Cached_AllWS_take:
  !(d:num) (xs:CL_Expr list). CL_Cached_AllWS d xs ==> (!(k:num). CL_Cached_AllWS d (TAKE k xs))
Proof
  rw [CL_Cached_AllWS_def] >> metis_tac [MEM_TAKE]
QED

(* Lean: ConLeche.Cached.AllWS.drop  Verify_Cached_Grind.lean:254 *)
Theorem CL_Cached_AllWS_drop:
  !(d:num) (xs:CL_Expr list). CL_Cached_AllWS d xs ==> (!(k:num). CL_Cached_AllWS d (DROP k xs))
Proof
  rw [CL_Cached_AllWS_def] >> metis_tac [MEM_DROP_IMP]
QED

(* Lean: ConLeche.Cached.AllWS.getD  Verify_Cached_Grind.lean:260 *)
Theorem CL_Cached_AllWS_getD:
  !(d:num) (xs:CL_Expr list).
    CL_Cached_AllWS d xs ==> (!(n:num). CL_Expr_WScoped d (CL_List_getD xs n (CL_Expr_bvar 0)))
Proof
  rw [CL_Cached_AllWS_def, CL_List_getD_def, oEL_THM] >>
  IF_CASES_TAC >> fs [CL_Option_getD_def, CL_Expr_WScoped_def] >>
  metis_tac [EL_MEM]
QED

(* Lean: ConLeche.Cached.AllWS.mono  Verify_Cached_Grind.lean:265 *)
Theorem CL_Cached_AllWS_mono:
  !(d:num) (d':num) (xs:CL_Expr list). d <= d' ==> CL_Cached_AllWS d xs ==> CL_Cached_AllWS d' xs
Proof
  rw [CL_Cached_AllWS_def] >> metis_tac [CL_Expr_WScoped_mono]
QED

(* Lean: ConLeche.Cached.OptWS  Verify_Cached_Grind.lean:268 *)
Definition CL_Cached_OptWS_def:
  ((CL_Cached_OptWS : num -> CL_Expr option -> bool) (d:num) NONE <=> T) /\
  ((CL_Cached_OptWS : num -> CL_Expr option -> bool) (d:num) (SOME (e:CL_Expr)) <=> CL_Expr_WScoped d e)
End

(* Lean: ConLeche.Cached.OptWS.none_eq  Verify_Cached_Grind.lean:273 *)
Theorem CL_Cached_OptWS_none_eq:
  !(d:num). CL_Cached_OptWS d NONE <=> T
Proof
  simp [CL_Cached_OptWS_def]
QED

(* Lean: ConLeche.Cached.OptWS.some_eq  Verify_Cached_Grind.lean:275 *)
Theorem CL_Cached_OptWS_some_eq:
  !(d:num) (e:CL_Expr). CL_Cached_OptWS d (SOME e) <=> CL_Expr_WScoped d e
Proof
  simp [CL_Cached_OptWS_def]
QED

(* Lean: ConLeche.Cached.StepWS  Verify_Cached_Grind.lean:278 *)
Definition CL_Cached_StepWS_def:
  ((CL_Cached_StepWS : num -> CL_WhnfStep -> bool) (d:num) (CL_WhnfStep_done e) <=> CL_Expr_WScoped d e) /\
  ((CL_Cached_StepWS : num -> CL_WhnfStep -> bool) (d:num) (CL_WhnfStep_cont e) <=> CL_Expr_WScoped d e)
End

(* Lean: ConLeche.Cached.StepWS.done_eq  Verify_Cached_Grind.lean:283 *)
Theorem CL_Cached_StepWS_done_eq:
  !(d:num) (e:CL_Expr). CL_Cached_StepWS d (CL_WhnfStep_done e) <=> CL_Expr_WScoped d e
Proof
  simp [CL_Cached_StepWS_def]
QED

(* Lean: ConLeche.Cached.StepWS.cont_eq  Verify_Cached_Grind.lean:286 *)
Theorem CL_Cached_StepWS_cont_eq:
  !(d:num) (e:CL_Expr). CL_Cached_StepWS d (CL_WhnfStep_cont e) <=> CL_Expr_WScoped d e
Proof
  simp [CL_Cached_StepWS_def]
QED

(* Lean: ConLeche.Cached.ListAll  Verify_Cached_Grind.lean:289 *)
Definition CL_Cached_ListAll_def:
  (CL_Cached_ListAll : ('alpha -> bool) -> 'alpha list -> bool) (P:'alpha -> bool) (xs:'alpha list) <=>
    !(x:'alpha). MEM x xs ==> P x
End

(* Lean: ConLeche.Cached.ListAll.nil_eq  Verify_Cached_Grind.lean:294 *)
Theorem CL_Cached_ListAll_nil_eq:
  !(P:'alpha -> bool). CL_Cached_ListAll P [] <=> T
Proof
  simp [CL_Cached_ListAll_def]
QED

(* Lean: ConLeche.Cached.ListAll.cons_eq  Verify_Cached_Grind.lean:298 *)
Theorem CL_Cached_ListAll_cons_eq:
  !(P:'alpha -> bool) (x:'alpha) (xs:'alpha list).
    CL_Cached_ListAll P (x :: xs) <=> P x /\ CL_Cached_ListAll P xs
Proof
  simp [CL_Cached_ListAll_def, DISJ_IMP_THM, FORALL_AND_THM]
QED
