Theory CL3_Model_Inductives_ContN2_9
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Kernel_Name CLT3_Kernel_Inductives_FieldTele CLT_Kernel_ExprOps CLT_Term_Syntax CL_Verify_Denote_Lemmas_1
  CLT_Semantics_Tower_TowerKit CL_Verify_Denote_1 CLT_Kernel_Level CLT_Kernel_Env CLT_SetTheory_Core
  CLT_Model_Env_EnvModel CLT_Verify_Denote CL3_Model_Inductives_ContN2_1 CL3_Model_Inductives_ContN2_2
  CL3_Model_Inductives_ContN2_3 CL3_Model_Inductives_ContN2_4 CL3_Model_Inductives_ContN2_5
  CL3_Model_Inductives_ContN2_6 CL3_Model_Inductives_ContN2_7 CL3_Model_Inductives_ContN2_8
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.PiEndsSort  Model_Inductives_ContN2.lean:630 *)
Definition CL_Model_PiEndsSort_def:
  ((CL_Model_PiEndsSort : CL_Level -> CL_Expr -> bool) (s:CL_Level) (CL_Expr_forallE _ b) <=>
     CL_Model_PiEndsSort s b) /\
  ((CL_Model_PiEndsSort : CL_Level -> CL_Expr -> bool) (s:CL_Level) (CL_Expr_sort s') <=> s' = s) /\
  ((CL_Model_PiEndsSort : CL_Level -> CL_Expr -> bool) (s:CL_Level) _ <=> F)
End

(* Lean: ConLeche.Model.piEndsSort_of_binders  Model_Inductives_ContN2.lean:636 *)
Theorem CL_Model_piEndsSort_of_binders:
  !(s:CL_Level) (e:CL_Expr). SND (CL_Expr_piBinders e) = CL_Expr_sort s ==> CL_Model_PiEndsSort s e
Proof
  gen_tac >> Induct >> simp [CL_Expr_piBinders_def, CL_Model_PiEndsSort_def] >>
  Cases_on `CL_Expr_piBinders e'` >> fs []
QED

(* Lean: ConLeche.Model.PiEndsSort.instantiate1  Model_Inductives_ContN2.lean:650 *)
Theorem CL_Model_PiEndsSort_instantiate1:
  !(s:CL_Level) (v:CL_Expr) (e:CL_Expr) (k:num).
    CL_Model_PiEndsSort s e ==> CL_Model_PiEndsSort s (CL_Expr_instantiate1 e v k)
Proof
  rpt gen_tac >> qid_spec_tac `k` >> qid_spec_tac `e` >>
  Induct >> simp [CL_Model_PiEndsSort_def, CL_Expr_instantiate1_def]
QED

(* Lean: ConLeche.Model.denote_piEndsSort  Model_Inductives_ContN2.lean:658 *)
Theorem CL_Model_denote_piEndsSort:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(phi:CL_Name -> num) (s:CL_Level) (n:num) (e:CL_Expr) (d:num) (ea:CL_Term_Term).
          CL_Model_piCount e = n ==>
          CL_Model_PiEndsSort s e ==>
          CL_Verify_denote m env phi d e = SOME ea ==>
          (?(ab:CL_Term_Term list). ea = CL_Semantics_mkPisAV ab (CL_Term_Term_sort (CL_Level_eval phi s)))))
Proof
  gen_tac >> disch_tac >> ntac 2 gen_tac >> disch_tac >> ntac 2 gen_tac >>
  Induct_on `n` >> rpt gen_tac >> Cases_on `e` >>
  gvs [CL_Model_piCount_def, CL_Model_PiEndsSort_def, GSYM ADD1,
       CL_Verify_denote_sort, CL_Semantics_mkPisAV_def]
  >- (rpt strip_tac >> qexists_tac `[]` >> gvs [CL_Semantics_mkPisAV_def]) >>
  rpt strip_tac >>
  rename1 `CL_Verify_denote m env phi d (CL_Expr_forallE ty b) = SOME ea` >>
  drule_then strip_assume_tac CL_Verify_denote_forallE_inv >>
  `CL_Model_PiEndsSort s (CL_Expr_instantiate1 b (CL_Expr_fvar d ty) 0)` by
    metis_tac [CL_Model_PiEndsSort_instantiate1] >>
  first_x_assum (qspecl_then [`CL_Expr_instantiate1 b (CL_Expr_fvar d ty) 0`,
                             `d + 1`, `ba`] mp_tac) >>
  simp [CL_Model_piCount_instantiate1_fvar] >>
  strip_tac >> qexists_tac `ta :: ab` >> simp [CL_Semantics_mkPisAV_def]
QED
