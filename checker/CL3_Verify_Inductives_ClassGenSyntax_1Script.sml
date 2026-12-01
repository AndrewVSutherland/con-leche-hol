Theory CL3_Verify_Inductives_ClassGenSyntax_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Kernel_Name CLT_Kernel_ExprOps CLT_Kernel_CoreDefs CL_Verify_Subst_1 CL3_Kernel_Inductives_Positivity_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SameDoms  Verify_Inductives_ClassGenSyntax.lean:32 *)
Definition CL_SameDoms_def:
  ((CL_SameDoms : num -> CL_Expr -> CL_Expr -> bool) 0 _ _ <=> T) /\
  ((CL_SameDoms : num -> CL_Expr -> CL_Expr -> bool) (SUC (n:num)) (CL_Expr_forallE A b)
     (CL_Expr_forallE A' b') <=>
     A = A' /\ CL_SameDoms n b b') /\
  ((CL_SameDoms : num -> CL_Expr -> CL_Expr -> bool) (SUC _) _ _ <=> F)
End

(* Lean: ConLeche.SameDoms.abstract1  Verify_Inductives_ClassGenSyntax.lean:39 *)
Theorem CL_SameDoms_abstract1:
  !(d:num) (n:num) (e1:CL_Expr) (e2:CL_Expr) (k:num).
    CL_SameDoms n e1 e2 ==> CL_SameDoms n (CL_Expr_abstract1 e1 d k) (CL_Expr_abstract1 e2 d k)
Proof
  gen_tac >> Induct_on `n` >- simp [CL_SameDoms_def] >>
  Cases_on `e1` >> Cases_on `e2` >>
  rw [CL_SameDoms_def, CL_Expr_abstract1_def] >>
  first_x_assum irule >> simp []
QED

(* Lean: ConLeche.SameDoms.instantiate1  Verify_Inductives_ClassGenSyntax.lean:47 *)
Theorem CL_SameDoms_instantiate1:
  !(v:CL_Expr) (n:num) (e1:CL_Expr) (e2:CL_Expr) (k:num).
    CL_SameDoms n e1 e2 ==> CL_SameDoms n (CL_Expr_instantiate1 e1 v k) (CL_Expr_instantiate1 e2 v k)
Proof
  gen_tac >> Induct_on `n` >- simp [CL_SameDoms_def] >>
  Cases_on `e1` >> Cases_on `e2` >>
  rw [CL_SameDoms_def, CL_Expr_instantiate1_def] >>
  first_x_assum irule >> simp []
QED

(* Lean: ConLeche.SameDoms.closeTelescope_append  Verify_Inductives_ClassGenSyntax.lean:55 *)
Theorem CL_SameDoms_closeTelescope_append:
  !(P:CL_Expr list) (X1:CL_Expr list) (X2:CL_Expr list) (i:num) (B1:CL_Expr) (B2:CL_Expr).
    CL_SameDoms (LENGTH P) (CL_closeTelescope (P ++ X1) i B1) (CL_closeTelescope (P ++ X2) i B2)
Proof
  Induct_on `P` >> simp [CL_SameDoms_def, CL_closeTelescope_def] >>
  rpt strip_tac >> irule CL_SameDoms_abstract1 >> simp []
QED

(* Lean: ConLeche.SameDoms.open  Verify_Inductives_ClassGenSyntax.lean:65 *)
Theorem CL_SameDoms_open:
  !(n:num) (d:num) (e1:CL_Expr) (e2:CL_Expr) (fvs1:CL_Expr list) (fvs2:CL_Expr list) (o1:CL_Expr) (o2:CL_Expr).
    CL_SameDoms n e1 e2 ==>
    CL_openPisAtFvars n e1 d = SOME (fvs1, o1) ==>
    CL_openPisAtFvars n e2 d = SOME (fvs2, o2) ==>
    fvs1 = fvs2
Proof
  Induct_on `n` >- simp [CL_openPisAtFvars_def] >>
  Cases_on `e1` >> Cases_on `e2` >>
  simp [CL_SameDoms_def, CL_openPisAtFvars_def] >>
  rpt strip_tac >> gvs [AllCaseEqs()] >>
  metis_tac [CL_SameDoms_instantiate1]
QED

(* Lean: ConLeche.SameDoms.open_isSome  Verify_Inductives_ClassGenSyntax.lean:86 *)
Theorem CL_SameDoms_open_isSome:
  !(n:num) (d:num) (e:CL_Expr).
    CL_SameDoms n e e ==> (?(fvs:CL_Expr list) (oo:CL_Expr). CL_openPisAtFvars n e d = SOME (fvs, oo))
Proof
  Induct_on `n` >- simp [CL_openPisAtFvars_def] >>
  Cases_on `e` >> simp [CL_SameDoms_def, CL_openPisAtFvars_def] >>
  rpt strip_tac >>
  simp [AllCaseEqs(), PULL_EXISTS] >>
  metis_tac [CL_SameDoms_instantiate1]
QED

(* Lean: ConLeche.EndsInSort  Verify_Inductives_ClassGenSyntax.lean:100 *)
Definition CL_EndsInSort_def:
  ((CL_EndsInSort : num -> CL_Level -> CL_Expr -> bool) 0 (u:CL_Level) (e:CL_Expr) <=> e = CL_Expr_sort u) /\
  ((CL_EndsInSort : num -> CL_Level -> CL_Expr -> bool) (SUC (m:num)) (u:CL_Level) (CL_Expr_forallE _ b) <=>
     CL_EndsInSort m u b) /\
  ((CL_EndsInSort : num -> CL_Level -> CL_Expr -> bool) (SUC _) _ _ <=> F)
End

(* Lean: ConLeche.EndsInSort.of_erasedEq  Verify_Inductives_ClassGenSyntax.lean:106 *)
Theorem CL_EndsInSort_of_erasedEq:
  !(u:CL_Level) (m:num) (e:CL_Expr) (e':CL_Expr).
    CL_Expr_ErasedEq e e' ==> CL_EndsInSort m u e' ==> CL_EndsInSort m u e
Proof
  gen_tac >> Induct_on `m`
  >- (simp [CL_EndsInSort_def] >> rpt strip_tac >> gvs [] >>
      Cases_on `e` >> gvs [CL_Expr_ErasedEq_def]) >>
  Cases_on `e'` >> simp [CL_EndsInSort_def] >>
  Cases_on `e` >> simp [CL_EndsInSort_def, CL_Expr_ErasedEq_def] >>
  metis_tac []
QED

(* Lean: ConLeche.EndsInSort.abstract1  Verify_Inductives_ClassGenSyntax.lean:123 *)
Theorem CL_EndsInSort_abstract1:
  !(u:CL_Level) (d:num) (m:num) (e:CL_Expr) (k:num).
    CL_EndsInSort m u e ==> CL_EndsInSort m u (CL_Expr_abstract1 e d k)
Proof
  gen_tac >> gen_tac >> Induct_on `m`
  >- rw [CL_EndsInSort_def, CL_Expr_abstract1_def] >>
  Cases_on `e` >> rw [CL_EndsInSort_def, CL_Expr_abstract1_def] >>
  first_x_assum irule >> simp []
QED

(* Lean: ConLeche.EndsInSort.instantiate1'  Verify_Inductives_ClassGenSyntax.lean:130 *)
Theorem CL_EndsInSort_instantiate1':
  !(u:CL_Level) (v:CL_Expr) (m:num) (e:CL_Expr) (k:num).
    CL_EndsInSort m u e ==> CL_EndsInSort m u (CL_Expr_instantiate1 e v k)
Proof
  gen_tac >> gen_tac >> Induct_on `m`
  >- rw [CL_EndsInSort_def, CL_Expr_instantiate1_def] >>
  Cases_on `e` >> rw [CL_EndsInSort_def, CL_Expr_instantiate1_def] >>
  first_x_assum irule >> simp []
QED

(* Lean: ConLeche.EndsInSort.stripPis  Verify_Inductives_ClassGenSyntax.lean:137 *)
Theorem CL_EndsInSort_stripPis:
  !(u:CL_Level) (m:num) (e:CL_Expr).
    CL_EndsInSort m u e ==> (?(bs:CL_Expr list). CL_Expr_stripPis m e = SOME (bs, CL_Expr_sort u))
Proof
  gen_tac >> Induct_on `m` >- simp [CL_EndsInSort_def, CL_Expr_stripPis_def] >>
  Cases_on `e` >> rw [CL_EndsInSort_def, CL_Expr_stripPis_def] >>
  first_x_assum drule >> strip_tac >> simp []
QED
