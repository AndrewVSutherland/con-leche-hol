Theory CL3_Model_Inductives_BlockHoleGrade_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Kernel_CoreDefs CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_ExprOps CL3_Verify_Inductives_NfMemberFree_1
  CL3_Verify_Inductives_NfMemberFree_2 CL3_Verify_Inductives_NfMemberFree_3
  CL3_Verify_Inductives_NfMemberFree_4 CL3_Verify_Inductives_NfMemberFree_5
  CL3_Verify_Inductives_NfMemberFree_6 CL3_Verify_Inductives_NfMemberFree_7
  CL3_Verify_Inductives_NfMemberFree_8 CL3_Kernel_Inductives_Positivity_1 CL3_Model_Inductives_BlockHoleGrade_1
  CL3_Model_Inductives_BlockHoleGrade_2 CL3_Model_Inductives_BlockHoleGrade_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.occDeep_openPisAtFvars  Model_Inductives_BlockHoleGrade.lean:284 *)
Theorem CL_Model_occDeep_openPisAtFvars:
  !(names:CL_Name list) (n:num) (e:CL_Expr) (i:num) (fvs:CL_Expr list) (r:CL_Expr).
    ~CL_Expr_occDeep names e ==>
    CL_openPisAtFvars n e i = SOME (fvs, r) ==>
    (!(x:CL_Expr). MEM x fvs ==> ~CL_Expr_occDeep names x)
Proof
  gen_tac >> Induct_on `n`
  >- simp [CL_openPisAtFvars_def]
  >> gen_tac >> Cases_on `e`
  >> simp [CL_openPisAtFvars_def, CL_Expr_occDeep_def]
  >> rpt gen_tac >> strip_tac
  >> gvs [AllCaseEqs(), CL_Expr_occDeep_def]
  >> strip_tac >> gvs []
  >> rpt strip_tac >> gvs [CL_Expr_occDeep_def]
  >> qmatch_asmsub_rename_tac
       `CL_openPisAtFvars n (CL_Expr_instantiate1 body (CL_Expr_fvar i dom) 0)
          (i + 1) = SOME (tail,r)`
  >> qpat_x_assum `!e i fvs r. _`
       (qspecl_then [`CL_Expr_instantiate1 body (CL_Expr_fvar i dom) 0`,
                     `i + 1`, `tail`, `r`] mp_tac)
  >> impl_tac
  >- (irule CL_Expr_occDeep_instantiate1 >> simp [CL_Expr_occDeep_def])
  >> disch_then (fn ih =>
       qpat_x_assum `CL_openPisAtFvars n _ _ = SOME (tail,r)`
         (fn h => qspec_then `x` mp_tac (MP ih h)))
  >> simp []
QED

(* Lean: ConLeche.Model.occDeep_instPisWith  Model_Inductives_BlockHoleGrade.lean:313 *)
Theorem CL_Model_occDeep_instPisWith:
  !(names:CL_Name list) (args:CL_Expr list) (e:CL_Expr) (r:CL_Expr).
    (!(a:CL_Expr). MEM a args ==> ~CL_Expr_occDeep names a) ==>
    ~CL_Expr_occDeep names e ==>
    CL_instPisWith args e = SOME r ==>
    ~CL_Expr_occDeep names r
Proof
  gen_tac >> Induct_on `args`
  >- simp [CL_instPisWith_def]
  >> gen_tac >> Cases_on `e`
  >> simp [CL_instPisWith_def, CL_Expr_occDeep_def]
  >> simp [DISJ_IMP_THM, FORALL_AND_THM]
  >> rpt strip_tac
  >> qmatch_asmsub_rename_tac
       `CL_instPisWith tail (CL_Expr_instantiate1 body head 0) = SOME r`
  >> `~CL_Expr_occDeep names (CL_Expr_instantiate1 body head 0)` by
       (irule CL_Expr_occDeep_instantiate1 >> simp [])
  >> qpat_x_assum `!e r. _`
       (qspecl_then [`CL_Expr_instantiate1 body head 0`, `r`] mp_tac)
  >> simp []
QED
