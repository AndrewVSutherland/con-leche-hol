Theory CL3_Verify_Cached_Grind_5
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Verify_Shift CLT_Kernel_Name CL_Verify_Shift_1 CLT_Kernel_ExprOps CL3_Verify_Cached_Grind_1
  CL3_Verify_Cached_Grind_2 CL3_Verify_Cached_Grind_3 CL3_Verify_Cached_Grind_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.ListAll.append_eq  Verify_Cached_Grind.lean:302 *)
Theorem CL_Cached_ListAll_append_eq:
  !(P:'alpha -> bool) (xs:'alpha list) (ys:'alpha list).
    CL_Cached_ListAll P (xs ++ ys) <=> CL_Cached_ListAll P xs /\ CL_Cached_ListAll P ys
Proof
  simp [CL_Cached_ListAll_def, MEM_APPEND] >> metis_tac []
QED

(* Lean: ConLeche.Cached.ListAll.reverse_eq  Verify_Cached_Grind.lean:308 *)
Theorem CL_Cached_ListAll_reverse_eq:
  !(P:'alpha -> bool) (xs:'alpha list). CL_Cached_ListAll P (REVERSE xs) <=> CL_Cached_ListAll P xs
Proof
  simp [CL_Cached_ListAll_def, MEM_REVERSE]
QED

(* Lean: ConLeche.Cached.wscoped_app_eq  Verify_Cached_Grind.lean:314 *)
Theorem CL_Cached_wscoped_app_eq:
  !(d:num) (g:CL_Expr) (a:CL_Expr).
    CL_Expr_WScoped d (CL_Expr_app g a) <=> CL_Expr_WScoped d g /\ CL_Expr_WScoped d a
Proof
  simp [CL_Expr_WScoped_def]
QED

(* Lean: ConLeche.Cached.wscoped_lam_eq  Verify_Cached_Grind.lean:318 *)
Theorem CL_Cached_wscoped_lam_eq:
  !(d:num) (ty:CL_Expr) (body:CL_Expr).
    CL_Expr_WScoped d (CL_Expr_lam ty body) <=> CL_Expr_WScoped d ty /\ CL_Expr_WScoped d body
Proof
  simp [CL_Expr_WScoped_def]
QED

(* Lean: ConLeche.Cached.wscoped_forallE_eq  Verify_Cached_Grind.lean:322 *)
Theorem CL_Cached_wscoped_forallE_eq:
  !(d:num) (ty:CL_Expr) (body:CL_Expr).
    CL_Expr_WScoped d (CL_Expr_forallE ty body) <=> CL_Expr_WScoped d ty /\ CL_Expr_WScoped d body
Proof
  simp [CL_Expr_WScoped_def]
QED

(* Lean: ConLeche.Cached.wscoped_letE_eq  Verify_Cached_Grind.lean:326 *)
Theorem CL_Cached_wscoped_letE_eq:
  !(d:num) (ty:CL_Expr) (v:CL_Expr) (b:CL_Expr).
    CL_Expr_WScoped d (CL_Expr_letE ty v b) <=>
      CL_Expr_WScoped d ty /\ CL_Expr_WScoped d v /\ CL_Expr_WScoped d b
Proof
  simp [CL_Expr_WScoped_def]
QED

(* Lean: ConLeche.Cached.wscoped_fvar_eq  Verify_Cached_Grind.lean:331 *)
Theorem CL_Cached_wscoped_fvar_eq:
  !(k:num) (i:num) (ty:CL_Expr). CL_Expr_WScoped k (CL_Expr_fvar i ty) <=> i < k /\ CL_Expr_WScoped i ty
Proof
  simp [CL_Expr_WScoped_def]
QED

(* Lean: ConLeche.Cached.wscoped_proj_eq  Verify_Cached_Grind.lean:335 *)
Theorem CL_Cached_wscoped_proj_eq:
  !(d:num) (sn:CL_Name) (i:num) (e:CL_Expr). CL_Expr_WScoped d (CL_Expr_proj sn i e) <=> CL_Expr_WScoped d e
Proof
  simp [CL_Expr_WScoped_def]
QED

(* Lean: ConLeche.Cached.wscoped_sort_eq  Verify_Cached_Grind.lean:339 *)
Theorem CL_Cached_wscoped_sort_eq:
  !(d:num) (u:CL_Level). CL_Expr_WScoped d (CL_Expr_sort u) <=> T
Proof
  simp [CL_Expr_WScoped_def]
QED

(* Lean: ConLeche.Cached.wscoped_const_eq  Verify_Cached_Grind.lean:343 *)
Theorem CL_Cached_wscoped_const_eq:
  !(d:num) (n:CL_Name) (us:CL_Level list). CL_Expr_WScoped d (CL_Expr_const n us) <=> T
Proof
  simp [CL_Expr_WScoped_def]
QED

(* Lean: ConLeche.Cached.wscoped_lit_eq  Verify_Cached_Grind.lean:347 *)
Theorem CL_Cached_wscoped_lit_eq:
  !(d:num) (l:CL_Literal). CL_Expr_WScoped d (CL_Expr_lit l) <=> T
Proof
  simp [CL_Expr_WScoped_def]
QED

(* Lean: ConLeche.Cached.wscoped_of_hasFvar_false  Verify_Cached_Grind.lean:351 *)
Theorem CL_Cached_wscoped_of_hasFvar_false:
  !(d:num) (e:CL_Expr). ~CL_Expr_hasFvar e ==> CL_Expr_WScoped d e
Proof
  metis_tac [CL_Expr_WScoped_of_not_hasFvar]
QED

(* Lean: ConLeche.Cached.wscoped_succ  Verify_Cached_Grind.lean:360 *)
Theorem CL_Cached_wscoped_succ:
  !(d:num) (e:CL_Expr). CL_Expr_WScoped d e ==> CL_Expr_WScoped (d + 1) e
Proof
  rpt strip_tac >> irule CL_Expr_WScoped_mono >>
  qexists_tac `d` >> simp []
QED

(* Lean: ConLeche.Cached.wscoped_instantiate1_gen  Verify_Cached_Grind.lean:365 *)
Theorem CL_Cached_wscoped_instantiate1_gen:
  !(d:num) (e:CL_Expr) (v:CL_Expr) (k:num).
    CL_Expr_WScoped d v ==> CL_Expr_WScoped d e ==> CL_Expr_WScoped d (CL_Expr_instantiate1 e v k)
Proof
  metis_tac [CL_Expr_WScoped_instantiate1_gen]
QED
