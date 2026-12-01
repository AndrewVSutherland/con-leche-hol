Theory CL3_Model_Inductives_NestPosMono_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Kernel_Name CLT_Kernel_ExprOps CLT_Term_Syntax CLT_Verify_Denote_VClosed CLT_Verify_Denote
  CL3_Semantics_NoBVar_1 CL3_Kernel_Inductives_Positivity_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.holeP  Model_Inductives_NestPosMono.lean:51 *)
Definition CL_Model_holeP_def:
  (CL_Model_holeP : num -> num -> num -> num -> bool) (d:num) (lo:num) (hi:num) (j:num) <=>
    j < d /\ lo <= d - 1 - j /\ d - 1 - j < hi
End

(* Lean: ConLeche.Model.holeP_succ  Model_Inductives_NestPosMono.lean:55 *)
Theorem CL_Model_holeP_succ:
  !(d:num) (lo:num) (hi:num) (i:num).
    CL_Semantics_shiftP (CL_Model_holeP d lo hi) i ==> CL_Model_holeP (d + 1) lo hi i
Proof
  rpt gen_tac >> Cases_on `i` >>
  simp [CL_Semantics_shiftP_def, CL_Model_holeP_def, GSYM ADD1] >>
  decide_tac
QED

(* Lean: ConLeche.Model.nestOcc_instantiate1_fvar  Model_Inductives_NestPosMono.lean:63 *)
Theorem CL_Model_nestOcc_instantiate1_fvar:
  !(names:CL_Name list) (lo:num) (hi:num) (d:num).
    ~(lo <= d /\ d < hi) ==>
    (!(ty:CL_Expr) (e:CL_Expr) (k:num).
       CL_Expr_nestOcc names lo hi (CL_Expr_instantiate1 e (CL_Expr_fvar d ty) k) <=>
         CL_Expr_nestOcc names lo hi e)
Proof
  rpt gen_tac >> strip_tac >> gen_tac >> Induct_on `e` >>
  simp [CL_Expr_instantiate1_def, CL_Expr_nestOcc_def] >>
  rpt gen_tac >> rpt COND_CASES_TAC >>
  gvs [CL_Expr_nestOcc_def]
QED

Theorem shiftP_above[local]:
  !P k. (!i. P i ==> k <= i) ==>
    !i. CL_Semantics_shiftP P i ==> k + 1 <= i
Proof
  rpt gen_tac >> strip_tac >> Cases_on `i` >>
  simp [CL_Semantics_shiftP_def, GSYM ADD1]
QED

Theorem noBVar_above[local]:
  !e k P. CL_Term_Term_bvarsBelow k e /\ (!i. P i ==> k <= i) ==>
    CL_Semantics_NoBVar P e
Proof
  Induct >> simp [CL_Term_Term_bvarsBelow_def, CL_Semantics_NoBVar_def] >>
  metis_tac [shiftP_above, NOT_LESS]
QED

(* Lean: ConLeche.Model.noBVar_of_closed  Model_Inductives_NestPosMono.lean:92 *)
Theorem CL_Model_noBVar_of_closed:
  !(ea:CL_Term_Term). CL_Term_Term_bvarsBelow 0 ea ==> (!(P:num -> bool). CL_Semantics_NoBVar P ea)
Proof
  rpt strip_tac >>
  irule noBVar_above >>
  qexists_tac `0` >> simp []
QED

(* Lean: ConLeche.Model.noBVar_projNV  Model_Inductives_NestPosMono.lean:97 *)
Theorem CL_Model_noBVar_projNV:
  !(P:num -> bool) (k:num) (e:CL_Term_Term).
    CL_Semantics_NoBVar P e ==> CL_Semantics_NoBVar P (CL_Verify_projNV k e)
Proof
  gen_tac >> Induct_on `k` >>
  simp [CL_Verify_projNV_def, CL_Semantics_NoBVar_def] >>
  metis_tac [CL_Semantics_NoBVar_def]
QED
