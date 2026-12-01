Theory CL3_Verify_Inductives_RecCheckScope_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Prelude CLT_Kernel_Name CLT_Verify_Shift CLT_Kernel_ExprOps CL3_Kernel_Inductives_Positivity_1
  CL3_Kernel_Inductives_RecCheck_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.targetCanonParams_WScoped  Verify_Inductives_RecCheckScope.lean:32 *)
Theorem CL_targetCanonParams_WScoped:
  !(pfvs:CL_Expr list) (D:num).
    (!(x:CL_Expr). MEM x pfvs ==> CL_Expr_WScoped D x) ==>
    (!(e:CL_Expr). CL_Expr_fvarsBelow (LENGTH pfvs) e ==> CL_Expr_WScoped D (CL_targetCanonParams pfvs e))
Proof
  rpt gen_tac >> strip_tac >> simp [CL_targetCanonParams_def] >> Induct >>
  simp [CL_Expr_replaceFVars_def, CL_Expr_fvarsBelow_def, CL_Expr_WScoped_def] >>
  rpt strip_tac >> fs [] >>
  qmatch_asmsub_rename_tac `i < LENGTH pfvs` >>
  fs [oEL_THM, CL_Option_getD_def] >>
  `MEM (EL i pfvs) pfvs` by (simp [MEM_EL] >> qexists_tac `i` >> simp []) >>
  metis_tac []
QED

Theorem recCheckScope_targetAbs_const[local]:
  !names lvls holes n us.
    CL_targetAbs names lvls holes (CL_Expr_const n us) = CL_Expr_const n us \/
    MEM (CL_targetAbs names lvls holes (CL_Expr_const n us)) holes
Proof
  rpt gen_tac >> simp [CL_targetAbs_def] >> IF_CASES_TAC >> simp [] >>
  Cases_on `CL_List_findIdxQ (\x. x = n) names` >> simp [CL_List_getD_def, oEL_THM] >>
  rw [CL_Option_getD_def] >> disj2_tac >> simp [MEM_EL] >>
  qexists_tac `x` >> simp []
QED

(* Keep the constant case folded for recCheckScope_targetAbs_const. *)
val recCheckScope_targetAbs_nonconst =
  CL_targetAbs_def |> CONJUNCTS |> filter
    (fn th => not (can (find_term (same_const ``CL_List_findIdxQ``)) (concl th)))
  |> LIST_CONJ;

(* Lean: ConLeche.targetAbs_fvarLeaves  Verify_Inductives_RecCheckScope.lean:90 *)
Theorem CL_targetAbs_fvarLeaves:
  !(names:CL_Name list) (lvls:CL_Level list) (holes:CL_Expr list) (e:CL_Expr) (l:num # CL_Expr).
    MEM l (CL_Expr_fvarLeaves (CL_targetAbs names lvls holes e)) ==>
    MEM l (CL_Expr_fvarLeaves e) \/ (?(h:CL_Expr). MEM h holes /\ MEM l (CL_Expr_fvarLeaves h))
Proof
  rpt gen_tac >> qid_spec_tac `l` >> Induct_on `e` >>
  simp [recCheckScope_targetAbs_nonconst, CL_Expr_fvarLeaves_def, MEM_APPEND]
  >- (rpt gen_tac >> disch_tac >>
      qspecl_then [`names`, `lvls`, `holes`, `C`, `l`] strip_assume_tac
        recCheckScope_targetAbs_const >> fs [CL_Expr_fvarLeaves_def] >>
      qexists_tac `CL_targetAbs names lvls holes (CL_Expr_const C l)` >> simp []) >>
  metis_tac []
QED

(* Lean: ConLeche.targetAbs_WScoped  Verify_Inductives_RecCheckScope.lean:161 *)
Theorem CL_targetAbs_WScoped:
  !(names:CL_Name list) (lvls:CL_Level list) (holes:CL_Expr list) (D:num).
    (!(h:CL_Expr). MEM h holes ==> CL_Expr_WScoped D h) ==>
    (!(e:CL_Expr). CL_Expr_WScoped D e ==> CL_Expr_WScoped D (CL_targetAbs names lvls holes e))
Proof
  rpt gen_tac >> strip_tac >> Induct >>
  simp [recCheckScope_targetAbs_nonconst, CL_Expr_WScoped_def] >>
  TRY (rpt strip_tac >> fs [] >> NO_TAC) >>
  rpt gen_tac >>
  qspecl_then [`names`, `lvls`, `holes`, `C`, `l`] strip_assume_tac
    recCheckScope_targetAbs_const >> fs [CL_Expr_WScoped_def]
QED

(* Lean: ConLeche.replaceFVars_WScoped_of_below  Verify_Inductives_RecCheckScope.lean:194 *)
Theorem CL_replaceFVars_WScoped_of_below:
  !(g:num -> CL_Expr option) (d:num).
    (!(i:num) (r:CL_Expr). g i = SOME r ==> CL_Expr_WScoped d r) ==>
    (!(i:num). i < d ==> IS_SOME (g i)) ==>
    (!(e:CL_Expr).
       CL_Expr_fvarsBelow d (CL_Expr_replaceFVars g e) ==> CL_Expr_WScoped d (CL_Expr_replaceFVars g e))
Proof
  rpt gen_tac >> rpt disch_tac >> Induct >>
  simp [CL_Expr_replaceFVars_def, CL_Expr_fvarsBelow_def, CL_Expr_WScoped_def] >>
  rpt strip_tac >> fs [] >>
  qmatch_goalsub_rename_tac `CL_Option_getD (g i) _` >>
  Cases_on `g i` >> fs [CL_Option_getD_def, CL_Expr_fvarsBelow_def] >>
  metis_tac [optionTheory.IS_SOME_DEF]
QED

Theorem recCheckScope_instantiate[local]:
  !v e k.
    CL_Expr_looseBVarsBounded k (CL_Expr_instantiate1 e v k) ==>
    CL_Expr_looseBVarsBounded (k + 1) e
Proof
  gen_tac >> Induct >>
  simp [CL_Expr_instantiate1_def, CL_Expr_looseBVarsBounded_def] >>
  rpt strip_tac >> fs [] >>
  qmatch_asmsub_rename_tac `CL_Expr_looseBVarsBounded k (if i = k then _ else _)` >>
  Cases_on `i = k` >> Cases_on `k < i` >>
  fs [CL_Expr_looseBVarsBounded_def] >> intLib.ARITH_TAC
QED

(* Lean: ConLeche.looseBVarsBounded_of_instantiate1_fvar  Verify_Inductives_RecCheckScope.lean:230 *)
Theorem CL_looseBVarsBounded_of_instantiate1_fvar:
  !(d:num) (ty:CL_Expr) (e:CL_Expr) (k:num).
    CL_Expr_looseBVarsBounded k (CL_Expr_instantiate1 e (CL_Expr_fvar d ty) k) ==>
    CL_Expr_looseBVarsBounded (k + 1) e
Proof
  metis_tac [recCheckScope_instantiate]
QED

(* Lean: ConLeche.looseBVarsBounded_of_instantiate1  Verify_Inductives_RecCheckScope.lean:245 *)
Theorem CL_looseBVarsBounded_of_instantiate1:
  !(v:CL_Expr) (e:CL_Expr) (k:num).
    CL_Expr_looseBVarsBounded k (CL_Expr_instantiate1 e v k) ==> CL_Expr_looseBVarsBounded (k + 1) e
Proof
  metis_tac [recCheckScope_instantiate]
QED
