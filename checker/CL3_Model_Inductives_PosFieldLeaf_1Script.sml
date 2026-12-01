Theory CL3_Model_Inductives_PosFieldLeaf_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Kernel_ExprOps CL_Kernel_ExprOps_1 CL_Verify_Subst_1 CL_Verify_InstList_1
  CL3_Kernel_Inductives_FieldTele_1 CL3_Kernel_Inductives_FieldTele_2 CL3_Kernel_Inductives_FieldTele_3
  CL3_Model_Inductives_NestPosOut_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.absTele  Model_Inductives_PosFieldLeaf.lean:31 *)
Definition CL_Model_absTele_def:
  (CL_Model_absTele : num -> num -> CL_Expr list -> CL_Expr list) (d:num) _ [] = [] /\
  (CL_Model_absTele : num -> num -> CL_Expr list -> CL_Expr list) (d:num) (k:num)
    ((t:CL_Expr) :: (r:CL_Expr list)) =
    CL_Expr_abstract1 t d k :: CL_Model_absTele d (k + 1) r
End

(* Lean: ConLeche.Model.absTele_length  Model_Inductives_PosFieldLeaf.lean:37 *)
Theorem CL_Model_absTele_length:
  !(d:num) (k:num) (tele:CL_Expr list). LENGTH (CL_Model_absTele d k tele) = LENGTH tele
Proof
  gen_tac >> Induct_on `tele` >> simp [CL_Model_absTele_def]
QED

(* Lean: ConLeche.Model.mkPisOf_abstract1  Model_Inductives_PosFieldLeaf.lean:42 *)
Theorem CL_Model_mkPisOf_abstract1:
  !(d:num) (tele:CL_Expr list) (X:CL_Expr) (k:num).
    CL_Expr_abstract1 (CL_Expr_mkPisOf tele X) d k =
      CL_Expr_mkPisOf (CL_Model_absTele d k tele) (CL_Expr_abstract1 X d (k + LENGTH tele))
Proof
  gen_tac >> Induct_on `tele` >>
  simp [CL_Expr_mkPisOf_def, CL_Model_absTele_def, CL_Expr_abstract1_def] >>
  rpt gen_tac >> AP_TERM_TAC >> AP_TERM_TAC >> decide_tac
QED

(* Lean: ConLeche.Model.looseBVarsBounded_mkPisOf_body  Model_Inductives_PosFieldLeaf.lean:52 *)
Theorem CL_Model_looseBVarsBounded_mkPisOf_body:
  !(tele:CL_Expr list) (X:CL_Expr) (k:num).
    CL_Expr_looseBVarsBounded k (CL_Expr_mkPisOf tele X) ==> CL_Expr_looseBVarsBounded (k + LENGTH tele) X
Proof
  Induct_on `tele` >>
  simp [CL_Expr_mkPisOf_def, CL_Expr_looseBVarsBounded_def] >>
  rpt strip_tac >>
  `k + SUC (LENGTH tele) = (k + 1) + LENGTH tele` by decide_tac >>
  PURE_ASM_REWRITE_TAC [] >> first_x_assum irule >> simp []
QED

(* Lean: ConLeche.Model.erasedEq_instantiateList  Model_Inductives_PosFieldLeaf.lean:61 *)
Theorem CL_Model_erasedEq_instantiateList:
  !(vs:CL_Expr list) (e:CL_Expr) (e':CL_Expr) (d:num).
    CL_Expr_ErasedEq e e' ==>
    CL_Expr_ErasedEq (CL_Expr_instantiateList e vs d) (CL_Expr_instantiateList e' vs d)
Proof
  Induct_on `vs` >>
  simp [CL_Expr_instantiateList_nil, CL_Expr_instantiateList_cons] >>
  metis_tac [CL_Expr_ErasedEq_instantiate1, CL_Expr_ErasedEq_rfl]
QED

(* Lean: ConLeche.Model.abstract1_instantiateList_erasedEq  Model_Inductives_PosFieldLeaf.lean:68 *)
Theorem CL_Model_abstract1_instantiateList_erasedEq:
  !(d:num) (n:num) (X:CL_Expr).
    CL_Expr_looseBVarsBounded n X ==>
    (!(os:CL_Expr list).
       LENGTH os = n ==>
       (!(ty:CL_Expr).
          CL_Expr_ErasedEq (CL_Expr_instantiateList (CL_Expr_abstract1 X d n) (os ++ [CL_Expr_fvar d ty]) 0)
            (CL_Expr_instantiateList X os 0)))
Proof
  rpt strip_tac >> simp [CL_Expr_instantiateList_append_one] >>
  irule CL_Model_erasedEq_instantiateList >>
  irule CL_Model_erasedEq_abstract1_instantiate1 >> simp []
QED
