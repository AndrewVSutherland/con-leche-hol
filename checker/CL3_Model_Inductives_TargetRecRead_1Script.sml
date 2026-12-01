Theory CL3_Model_Inductives_TargetRecRead_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Kernel_ExprOps
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.LocList  Model_Inductives_TargetRecRead.lean:40 *)
Definition CL_Model_LocList_def:
  (CL_Model_LocList : num -> num -> CL_Expr list -> bool) (B:num) (d:num) (xs:CL_Expr list) <=>
    LENGTH xs = d /\
    (!(j:num). j < d ==> (?(ty:CL_Expr). oEL j xs = SOME (CL_Expr_fvar (B + d - 1 - j) ty)))
End

(* Lean: ConLeche.Model.LocList.nil  Model_Inductives_TargetRecRead.lean:47 *)
Theorem CL_Model_LocList_nil:
  !(B:num). CL_Model_LocList B 0 []
Proof
  simp [CL_Model_LocList_def]
QED

(* Lean: ConLeche.Model.LocList.cons  Model_Inductives_TargetRecRead.lean:50 *)
Theorem CL_Model_LocList_cons:
  !(B:num) (d:num) (xs:CL_Expr list).
    CL_Model_LocList B d xs ==> (!(ty:CL_Expr). CL_Model_LocList B (d + 1) (CL_Expr_fvar (B + d) ty :: xs))
Proof
  rpt gen_tac >> REWRITE_TAC [CL_Model_LocList_def] >> strip_tac >>
  gen_tac >> conj_tac >- (simp [] >> numLib.ARITH_TAC) >>
  rpt gen_tac >> strip_tac >> Cases_on ‘j’
  >- (qexists_tac ‘ty’ >> simp [oEL_def] >> numLib.ARITH_TAC) >>
  ‘n < d’ by (qpat_x_assum ‘SUC n < d + 1’ mp_tac >> numLib.ARITH_TAC) >>
  ‘B + (d + 1) - 1 - SUC n = B + d - 1 - n’ by numLib.ARITH_TAC >>
  qpat_x_assum ‘!k. k < d ==> _’ (qspec_then ‘n’ mp_tac) >>
  simp [oEL_def]
QED

(* Lean: ConLeche.Model.LocList.bvar_lt  Model_Inductives_TargetRecRead.lean:61 *)
Theorem CL_Model_LocList_bvar_lt:
  !(B:num) (d:num) (j:num) (xs:CL_Expr list).
    CL_Model_LocList B d xs ==>
    j < d ==>
    (?(ty:CL_Expr). CL_Expr_instantiateList (CL_Expr_bvar j) xs 0 = CL_Expr_fvar (B + d - 1 - j) ty)
Proof
  rpt gen_tac >> REWRITE_TAC [CL_Model_LocList_def] >> rpt strip_tac >>
  qpat_x_assum ‘!k. k < d ==> _’ (qspec_then ‘j’ mp_tac) >>
  simp [oEL_EQ_EL] >> strip_tac >>
  qexists_tac ‘ty’ >> simp [Once CL_Expr_instantiateList_def] >>
  qpat_x_assum ‘CL_Expr_fvar _ _ = EL _ _’ (PURE_ONCE_REWRITE_TAC o single o SYM) >>
  simp [CL_Expr_instantiateList_def]
QED

(* Lean: ConLeche.Model.LocList.bvar_ge  Model_Inductives_TargetRecRead.lean:71 *)
Theorem CL_Model_LocList_bvar_ge:
  !(B:num) (d:num) (j:num) (xs:CL_Expr list).
    CL_Model_LocList B d xs ==>
    d <= j ==>
    CL_Expr_instantiateList (CL_Expr_bvar j) xs 0 = CL_Expr_bvar (j - d)
Proof
  rw [CL_Model_LocList_def] >>
  simp [Once CL_Expr_instantiateList_def, NOT_LESS]
QED
