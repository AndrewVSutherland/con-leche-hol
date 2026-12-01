Theory Frag_WellDenoted_1
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Lib_1 Frag_Lib_2 Frag_Lib_3
  Frag_Lib_4 Frag_Lib_5 Frag_Syntax_1 Frag_Syntax_2 Frag_Interp_1 Frag_Interp_2

(* Lean: Fragment.WellDenoted  WellDenoted.lean:58 *)
Definition WellDenoted_def:
  (WellDenoted (L : 'V lib) (M : Name -> num list -> 'V) (phi : Name -> num)
     (rho : num -> 'V) (Expr_bvar i) <=> T) /\
  (WellDenoted L M phi rho (Expr_sort u) <=> T) /\
  (WellDenoted L M phi rho (Expr_const c ls) <=> T) /\
  (WellDenoted L M phi rho (Expr_app f a) <=>
     WellDenoted L M phi rho f /\ WellDenoted L M phi rho a /\
     SetLib_AppliesTo L (interp L M phi rho f) (interp L M phi rho a)) /\
  (WellDenoted L M phi rho (Expr_lam A b) <=>
     WellDenoted L M phi rho A /\ SetLib_IsTy L (interp L M phi rho A) /\
     (!x. L.Mem x (interp L M phi rho A) ==> WellDenoted L M phi (cons x rho) b)) /\
  (WellDenoted L M phi rho (Expr_pi A B) <=>
     WellDenoted L M phi rho A /\ SetLib_IsTy L (interp L M phi rho A) /\
     (!x. L.Mem x (interp L M phi rho A) ==> WellDenoted L M phi (cons x rho) B) /\
     (!x. L.Mem x (interp L M phi rho A) ==> SetLib_IsTy L (interp L M phi (cons x rho) B))) /\
  (WellDenoted L M phi rho (Expr_letE TT v b) <=>
     WellDenoted L M phi rho v /\ WellDenoted L M phi (cons (interp L M phi rho v) rho) b)
End

(* Lean: Fragment.WellDenoted_bvar  WellDenoted.lean:77 *)
Theorem WellDenoted_bvar:
  !L M phi rho i. SetLib L ==> WellDenoted L M phi rho (Expr_bvar i)
Proof
  simp[WellDenoted_def]
QED

(* Lean: Fragment.WellDenoted_sort  WellDenoted.lean:78 *)
Theorem WellDenoted_sort:
  !L M phi rho u. SetLib L ==> WellDenoted L M phi rho (Expr_sort u)
Proof
  simp[WellDenoted_def]
QED

(* Lean: Fragment.WellDenoted_const  WellDenoted.lean:79 *)
Theorem WellDenoted_const:
  !L M phi rho c ls. SetLib L ==> WellDenoted L M phi rho (Expr_const c ls)
Proof
  simp[WellDenoted_def]
QED

(* Lean: Fragment.WellDenoted_app  WellDenoted.lean:82 *)
Theorem WellDenoted_app:
  !L M phi rho f a. SetLib L ==>
    (WellDenoted L M phi rho (Expr_app f a) <=>
     WellDenoted L M phi rho f /\ WellDenoted L M phi rho a /\
     SetLib_AppliesTo L (interp L M phi rho f) (interp L M phi rho a))
Proof
  simp[WellDenoted_def]
QED

(* Lean: Fragment.WellDenoted_lam  WellDenoted.lean:88 *)
Theorem WellDenoted_lam:
  !L M phi rho A b. SetLib L ==>
    (WellDenoted L M phi rho (Expr_lam A b) <=>
     WellDenoted L M phi rho A /\ SetLib_IsTy L (interp L M phi rho A) /\
     (!x. L.Mem x (interp L M phi rho A) ==> WellDenoted L M phi (cons x rho) b))
Proof
  simp[WellDenoted_def]
QED

(* Lean: Fragment.WellDenoted_pi  WellDenoted.lean:94 *)
Theorem WellDenoted_pi:
  !L M phi rho A B. SetLib L ==>
    (WellDenoted L M phi rho (Expr_pi A B) <=>
     WellDenoted L M phi rho A /\ SetLib_IsTy L (interp L M phi rho A) /\
     (!x. L.Mem x (interp L M phi rho A) ==> WellDenoted L M phi (cons x rho) B) /\
     (!x. L.Mem x (interp L M phi rho A) ==> SetLib_IsTy L (interp L M phi (cons x rho) B)))
Proof
  simp[WellDenoted_def]
QED

(* Lean: Fragment.WellDenoted_letE  WellDenoted.lean:101 *)
Theorem WellDenoted_letE:
  !L M phi rho TT v b. SetLib L ==>
    (WellDenoted L M phi rho (Expr_letE TT v b) <=>
     WellDenoted L M phi rho v /\ WellDenoted L M phi (cons (interp L M phi rho v) rho) b)
Proof
  simp[WellDenoted_def]
QED

(* Lean: Fragment.WellDenoted_liftN  WellDenoted.lean:106 *)
Theorem WellDenoted_liftN:
  !L M phi n e k rho. SetLib L ==>
    (WellDenoted L M phi rho (Expr_liftN n e k) <=> WellDenoted L M phi (shiftE n k rho) e)
Proof
  ntac 4 gen_tac >> strip_tac >> Induct_on `e` >>
  simp[Expr_liftN_def, WellDenoted_def, interp_liftN,
       GSYM cons_shiftE]
QED

(* Lean: Fragment.WellDenoted_inst  WellDenoted.lean:135 *)
Theorem WellDenoted_inst:
  !L M phi e a k rho. SetLib L ==>
    WellDenoted L M phi (shiftE k 0 rho) a ==>
    (WellDenoted L M phi rho (Expr_inst e a k) <=>
     WellDenoted L M phi (instE k (interp L M phi (shiftE k 0 rho) a) rho) e)
Proof
  ntac 3 gen_tac >> strip_tac >> Induct_on `e` >>
  simp[Expr_inst_def, WellDenoted_def, interp_inst, shiftE_succ_cons,
       GSYM cons_instE] >>
  rpt strip_tac >> rpt COND_CASES_TAC >>
  gvs[WellDenoted_liftN, WellDenoted_def]
QED

(* Lean: Fragment.WellDenoted_inst0  WellDenoted.lean:182 *)
Theorem WellDenoted_inst0:
  !L M phi e a rho. SetLib L ==>
    WellDenoted L M phi rho a ==>
    (WellDenoted L M phi rho (Expr_inst e a 0) <=>
     WellDenoted L M phi (cons (interp L M phi rho a) rho) e)
Proof
  rpt gen_tac >>
  qspecl_then [`L`, `M`, `phi`, `e`, `a`, `0`, `rho`] mp_tac WellDenoted_inst >>
  simp[shiftE_zero_zero, instE_zero]
QED

(* Lean: Fragment.WellDenoted_instL  WellDenoted.lean:187 *)
Theorem WellDenoted_instL:
  !L M phi ps ls e rho. SetLib L ==>
    (WellDenoted L M phi rho (Expr_instL ps ls e) <=>
     WellDenoted L M (Level_substVal phi ps ls) rho e)
Proof
  ntac 5 gen_tac >> strip_tac >> Induct_on `e` >>
  simp[Expr_instL_def, WellDenoted_def, interp_instL]
QED

(* Lean: Fragment.Sat  WellDenoted.lean:234 *)
Definition Sat_def:
  (Sat (L : 'V lib) (M : Name -> num list -> 'V) (phi : Name -> num)
     ([] : Expr list) (rho : num -> 'V) <=> T) /\
  (Sat L M phi (A :: Gamma) rho <=>
     Sat L M phi Gamma (\i. rho (i + 1)) /\
     WellDenoted L M phi (\i. rho (i + 1)) A /\
     SetLib_IsTy L (interp L M phi (\i. rho (i + 1)) A) /\
     L.Mem (rho 0) (interp L M phi (\i. rho (i + 1)) A))
End

(* Lean: Fragment.Sat_nil  WellDenoted.lean:243 *)
Theorem Sat_nil:
  !L M phi rho. SetLib L ==> Sat L M phi [] rho
Proof
  simp[Sat_def]
QED

(* Lean: Fragment.Sat_cons  WellDenoted.lean:245 *)
Theorem Sat_cons:
  !L M phi Gamma A rho x. SetLib L ==>
    (Sat L M phi (A :: Gamma) (cons x rho) <=>
     Sat L M phi Gamma rho /\ WellDenoted L M phi rho A /\
     SetLib_IsTy L (interp L M phi rho A) /\ L.Mem x (interp L M phi rho A))
Proof
  simp[Sat_def, GSYM ADD1, cons_def, ETA_THM]
QED

(* Lean: Fragment.Sat_get  WellDenoted.lean:249 *)
Theorem Sat_get:
  !L M phi Gamma rho i A. SetLib L ==>
    Sat L M phi Gamma rho ==> oEL i Gamma = SOME A ==>
    WellDenoted L M phi (shiftE (i + 1) 0 rho) A /\
    SetLib_IsTy L (interp L M phi (shiftE (i + 1) 0 rho) A) /\
    L.Mem (rho i) (interp L M phi (shiftE (i + 1) 0 rho) A)
Proof
  ntac 3 gen_tac >> strip_tac >> Induct_on `Gamma`
  >- simp[oEL_THM] >>
  rpt gen_tac >> Cases_on `i` >>
  simp[Sat_def, shiftE_zero, oEL_THM, GSYM ADD1, ADD_CLAUSES] >>
  disch_tac >> rpt (disch_then strip_assume_tac) >> gvs[] >>
  first_x_assum (qspecl_then [`\j. rho (SUC j)`, `n`, `EL n Gamma`] mp_tac) >>
  simp[shiftE_zero, oEL_THM, GSYM ADD1, ADD_CLAUSES]
QED
