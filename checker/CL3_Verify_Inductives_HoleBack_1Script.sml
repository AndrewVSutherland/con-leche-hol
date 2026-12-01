Theory CL3_Verify_Inductives_HoleBack_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Prelude CLT3_Prelude CLT3_Kernel_Inductives_Positivity CL_Verify_InferLemmas_1 CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_ExprOps
  CLT_Verify_Shift CL_Verify_Subst_1 CL3_Verify_SubstFvars_1 CL3_Verify_SubstFvars_2 CL3_Verify_SubstFvars_3
  CL3_Kernel_Inductives_Positivity_1 CL3_Verify_Inductives_ReplaceApps_1 CL3_Verify_Inductives_ReplaceApps_2
  CL3_Verify_Inductives_ReplaceApps_3 CL3_Verify_Inductives_ReplaceApps_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem holeBack_oEL_snoc[local]:
  !xs q a. oEL q (xs ++ [a]) = if q = LENGTH xs then SOME a else oEL q xs
Proof
  Induct >> rpt gen_tac >> Cases_on `q` >> simp [oEL_def]
QED

Theorem holeBack_phApp_zero[local]:
  !b e c v. CL_Expr_phAppQ b e 0 = SOME (c,v) ==> e = CL_Expr_const c v
Proof
  rpt gen_tac >> Cases_on `e` >> simp [CL_Expr_phAppQ_def]
  >> rename1 `CL_Expr_phAppQ b (CL_Expr_app f x) 0 <> _`
  >> Cases_on `x` >> simp [CL_Expr_phAppQ_def]
QED

Theorem holeBack_phApp_succ[local]:
  !b k e c v. CL_Expr_phAppQ b e (SUC k) = SOME (c,v) ==>
    ?f ty. e = CL_Expr_app f (CL_Expr_fvar (b + k) ty) /\
           CL_Expr_phAppQ b f k = SOME (c,v)
Proof
  rpt gen_tac >> Cases_on `e` >> simp [CL_Expr_phAppQ_def]
  >> rename1 `CL_Expr_phAppQ b (CL_Expr_app f x) (SUC k) = _`
  >> Cases_on `x` >> rw [CL_Expr_phAppQ_def] >> fs []
QED

(* Lean: ConLeche.Expr.phApp?_spine  Verify_Inductives_HoleBack.lean:22 *)
Theorem CL_Expr_phAppQ_spine:
  !(b:num) (n:num) (e:CL_Expr) (c:CL_Name) (v:CL_Level list).
    CL_Expr_phAppQ b e n = SOME (c, v) ==>
    (?(args:CL_Expr list).
       e = CL_Expr_mkAppN (CL_Expr_const c v) args /\
       LENGTH args = n /\
       (!(q:num) (x:CL_Expr). oEL q args = SOME x ==> (?(ty:CL_Expr). x = CL_Expr_fvar (b + q) ty)))
Proof
  gen_tac >> Induct_on `n` >> rpt gen_tac >> strip_tac
  >- (drule holeBack_phApp_zero >> strip_tac >>
      qexists_tac `[]` >> simp [CL_Expr_mkAppN_def, oEL_def])
  >> drule holeBack_phApp_succ
  >> strip_tac
  >> first_x_assum drule >> strip_tac
  >> qexists_tac `args ++ [CL_Expr_fvar (b + LENGTH args) ty]`
  >> simp [CL_Expr_mkAppN_append_one, holeBack_oEL_snoc]
  >> rpt gen_tac >> IF_CASES_TAC >> simp [] >> metis_tac []
QED

Theorem holeBack_findIdx_go[local]:
  !c xs i m. CL_List_findIdxQ_go (\x. x = c) xs i = SOME m ==>
    ?k. m = i + k /\ k < LENGTH xs /\ oEL k xs = SOME c
Proof
  gen_tac >> Induct_on `xs` >> simp [CL_List_findIdxQ_go_def]
  >> rpt gen_tac >> IF_CASES_TAC >> simp [oEL_def] >> strip_tac
  >> first_x_assum drule >> strip_tac
  >> qexists_tac `SUC k` >> simp [oEL_def] >> decide_tac
QED

Theorem holeBack_nestCanonSub_some[local]:
  !names us n c v h. CL_nestCanonSub names us n c v = SOME h ==>
    ?m. m < LENGTH names /\ oEL m names = SOME c /\ v = us /\
        h = CL_Expr_fvar (n + m) (CL_Expr_sort CL_Level_zero)
Proof
  rpt gen_tac >> rw [CL_nestCanonSub_def, CL_List_findIdxQ_def,
                     optionTheory.OPTION_MAP_EQ_SOME, AllCaseEqs()]
  >> drule holeBack_findIdx_go >> simp [] >> metis_tac []
QED

(* Lean: ConLeche.Expr.substFvars_replaceApps_erasedEq  Verify_Inductives_HoleBack.lean:43 *)
Theorem CL_Expr_substFvars_replaceApps_erasedEq:
  !(names:CL_Name list) (us:CL_Level list) (n:num) (b:num) (D:num) (s:num -> CL_Expr).
    n + LENGTH names <= b ==>
    (!(i:num). i < n ==> (?(ty:CL_Expr). s i = CL_Expr_fvar i ty)) ==>
    (!(m:num).
       m < LENGTH names ==>
       (!(args:CL_Expr list).
          LENGTH args = n ==>
          (!(p:num) (x:CL_Expr). oEL p args = SOME x ==> (?(ty:CL_Expr). x = CL_Expr_fvar p ty)) ==>
          CL_Expr_ErasedEq (s (n + m))
            (CL_Expr_mkAppN (CL_Expr_const (CL_List_getD names m CL_Name_anonymous) us) args))) ==>
    (!(e:CL_Expr).
       CL_Expr_fvarsBelow n e ==>
       CL_Expr_ErasedEq (CL_Expr_substFvars b D s (CL_Expr_replaceApps (CL_nestCanonSub names us n) 0 n e))
         e)
Proof
  rpt gen_tac >> rpt disch_tac
  >> `!e h. CL_Expr_appHoleQ (CL_nestCanonSub names us n) 0 n e = SOME h ==>
        CL_Expr_ErasedEq (CL_Expr_substFvars b D s h) e` by
    (rpt gen_tac >> Cases_on `CL_Expr_phAppQ 0 e n`
     >> simp [CL_Expr_appHoleQ_def]
     >> rename1 `CL_Expr_phAppQ 0 e n = SOME p`
     >> PairCases_on `p` >> simp [] >> strip_tac
     >> drule holeBack_nestCanonSub_some >> strip_tac >> gvs []
     >> `n + m < b` by decide_tac
     >> drule CL_Expr_phAppQ_spine >> strip_tac
     >> `CL_List_getD names m CL_Name_anonymous = p0` by
          simp [CL_List_getD_def, CL_Option_getD_def]
     >> gvs [CL_Expr_substFvars_def]
     >> metis_tac [])
  >> Induct
  >> simp [CL_Expr_fvarsBelow_def, CL_Expr_replaceApps_def, CL_Option_getD_def,
           CL_Expr_substFvars_def, CL_Expr_ErasedEq_def]
  >> rpt strip_tac
  >~ [`CL_Expr_ErasedEq _ (CL_Expr_fvar _ _)`] >-
    (qpat_x_assum `!j. j < n ==> _` drule >> strip_tac
     >> simp [CL_Expr_ErasedEq_def])
  >> BasicProvers.TOP_CASE_TAC
  >> fs [CL_Expr_substFvars_def, CL_Expr_ErasedEq_def]
  >> metis_tac []
QED
