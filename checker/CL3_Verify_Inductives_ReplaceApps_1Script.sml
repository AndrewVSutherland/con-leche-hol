Theory CL3_Verify_Inductives_ReplaceApps_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Inductives_Positivity CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_ExprOps CL_Verify_Shift_2
  CL_Verify_Subst_1 CL3_Kernel_Inductives_Positivity_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Expr.appHole?_some  Verify_Inductives_ReplaceApps.lean:29 *)
Theorem CL_Expr_appHoleQ_some:
  !(f:CL_Name -> CL_Level list -> CL_Expr option) (b:num) (n:num) (e:CL_Expr) (h:CL_Expr).
    CL_Expr_appHoleQ f b n e = SOME h ==> (?(c:CL_Name) (us:CL_Level list). f c us = SOME h)
Proof
  rpt gen_tac >> simp [CL_Expr_appHoleQ_def] >>
  Cases_on `CL_Expr_phAppQ b e n` >> simp [] >> metis_tac []
QED

(* Lean: ConLeche.Expr.replaceApps_app  Verify_Inductives_ReplaceApps.lean:36 *)
Theorem CL_Expr_replaceApps_app:
  !(f:CL_Name -> CL_Level list -> CL_Expr option) (b:num) (n:num) (a:CL_Expr) (x:CL_Expr).
    CL_Expr_replaceApps f b n (CL_Expr_app a x) =
      (case CL_Expr_appHoleQ f b n (CL_Expr_app a x) of
         SOME (h:CL_Expr) => h
       | NONE => CL_Expr_app (CL_Expr_replaceApps f b n a) (CL_Expr_replaceApps f b n x))
Proof
  rpt gen_tac >> simp [CL_Expr_replaceApps_def, CL_Option_getD_def] >>
  Cases_on `CL_Expr_appHoleQ f b n (CL_Expr_app a x)` >> simp []
QED

(* Lean: ConLeche.Expr.replaceApps_const  Verify_Inductives_ReplaceApps.lean:45 *)
Theorem CL_Expr_replaceApps_const:
  !(f:CL_Name -> CL_Level list -> CL_Expr option) (b:num) (n:num) (c:CL_Name) (us:CL_Level list).
    CL_Expr_replaceApps f b n (CL_Expr_const c us) =
      (case CL_Expr_appHoleQ f b n (CL_Expr_const c us) of
         SOME (h:CL_Expr) => h
       | NONE => CL_Expr_const c us)
Proof
  rpt gen_tac >> simp [CL_Expr_replaceApps_def, CL_Option_getD_def] >>
  Cases_on `CL_Expr_appHoleQ f b n (CL_Expr_const c us)` >> simp []
QED

val replaceApps_structural = List.drop (CONJUNCTS CL_Expr_replaceApps_def, 2);

(* Lean: ConLeche.Expr.looseBVarsBounded_replaceApps  Verify_Inductives_ReplaceApps.lean:56 *)
Theorem CL_Expr_looseBVarsBounded_replaceApps:
  !(f:CL_Name -> CL_Level list -> CL_Expr option) (b:num) (n:num).
    (!(c:CL_Name) (us:CL_Level list) (h:CL_Expr). f c us = SOME h ==> CL_Expr_looseBVarsBounded 0 h) ==>
    (!(e:CL_Expr) (k:num).
       CL_Expr_looseBVarsBounded k e ==> CL_Expr_looseBVarsBounded k (CL_Expr_replaceApps f b n e))
Proof
  rpt gen_tac >> disch_tac >> Induct_on `e` >>
  simp (replaceApps_structural @
        [CL_Expr_replaceApps_app, CL_Expr_replaceApps_const, CL_Expr_looseBVarsBounded_def]) >>
  rpt gen_tac >> BasicProvers.CASE_TAC >> gvs [CL_Expr_looseBVarsBounded_def] >>
  drule CL_Expr_appHoleQ_some >> rpt strip_tac >>
  irule (Q.SPEC `0` CL_Expr_looseBVarsBounded_mono) >>
  simp [] >> metis_tac []
QED

(* Lean: ConLeche.Expr.fvarLeaves_replaceApps  Verify_Inductives_ReplaceApps.lean:101 *)
Theorem CL_Expr_fvarLeaves_replaceApps:
  !(f:CL_Name -> CL_Level list -> CL_Expr option) (b:num) (n:num) (e:CL_Expr) (l:num # CL_Expr).
    MEM l (CL_Expr_fvarLeaves (CL_Expr_replaceApps f b n e)) ==>
    MEM l (CL_Expr_fvarLeaves e) \/
    (?(c:CL_Name) (us:CL_Level list) (h:CL_Expr). f c us = SOME h /\ MEM l (CL_Expr_fvarLeaves h))
Proof
  ntac 3 gen_tac >> Induct_on `e` >>
  simp (replaceApps_structural @
        [CL_Expr_replaceApps_app, CL_Expr_replaceApps_const, CL_Expr_fvarLeaves_def, MEM_APPEND]) >>
  rpt gen_tac >> TRY BasicProvers.CASE_TAC >> gvs [CL_Expr_fvarLeaves_def, MEM_APPEND] >>
  TRY (drule CL_Expr_appHoleQ_some >> strip_tac) >> metis_tac []
QED

(* Lean: ConLeche.Expr.phApp?_erasedEq  Verify_Inductives_ReplaceApps.lean:156 *)
Theorem CL_Expr_phAppQ_erasedEq:
  !(b:num) (n:num) (e:CL_Expr) (e':CL_Expr).
    CL_Expr_ErasedEq e e' ==> CL_Expr_phAppQ b e n = CL_Expr_phAppQ b e' n
Proof
  gen_tac >> Induct_on `n` >> rpt gen_tac >> Cases_on `e` >> Cases_on `e'` >>
  simp [CL_Expr_ErasedEq_def, CL_Expr_phAppQ_def] >>
  rename1 `CL_Expr_phAppQ b (CL_Expr_app aa x) _ =
           CL_Expr_phAppQ b (CL_Expr_app aa' x') _` >>
  Cases_on `x` >> Cases_on `x'` >>
  rw [CL_Expr_ErasedEq_def, CL_Expr_phAppQ_def] >> simp []
QED
