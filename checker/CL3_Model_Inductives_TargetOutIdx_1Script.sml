Theory CL3_Model_Inductives_TargetOutIdx_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Inductives_FieldTele CLT_Kernel_Env
  CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Name CLT_Semantics_Tower_TowerKit
  CLT_Term_Syntax CLT_Verify_Denote CLT_Verify_Level CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS
  CL_T3Triple CL_Verify_Denote_Lemmas_1 CL_Verify_Denote_1 CL3_Kernel_Inductives_Positivity_1
  CL3_Model_Inductives_ContN2_1 CL3_Model_Inductives_ContN2_2 CL3_Model_Inductives_ContN2_3
  CL3_Model_Inductives_ContN2_4 CL3_Model_Inductives_ContN2_5 CL3_Model_Inductives_ContN2_6
  CL3_Model_Inductives_ContN2_7 CL3_Model_Inductives_ContN2_8 CL3_Model_Inductives_ContN2_9
  CL3_Model_Inductives_ContN2_10
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.piTail  Model_Inductives_TargetOutIdx.lean:34 *)
Definition CL_Model_piTail_def:
  (CL_Model_piTail : CL_Expr -> CL_Expr) (CL_Expr_forallE _ b) = CL_Model_piTail b /\
  (CL_Model_piTail : CL_Expr -> CL_Expr) (e:CL_Expr) = e
End

(* Lean: ConLeche.Model.piBinders_snd_eq  Model_Inductives_TargetOutIdx.lean:39 *)
Theorem CL_Model_piBinders_snd_eq:
  !(e:CL_Expr). SND (CL_Expr_piBinders e) = CL_Model_piTail e
Proof
  Induct_on `e` >> simp [CL_Expr_piBinders_def, CL_Model_piTail_def] >>
  simp [pairTheory.ELIM_UNCURRY]
QED

(* Lean: ConLeche.Model.TailOk  Model_Inductives_TargetOutIdx.lean:45 *)
Definition CL_Model_TailOk_def:
  (CL_Model_TailOk : CL_Expr -> bool) (e:CL_Expr) <=>
    case CL_Model_piTail e of CL_Expr_bvar _ => F | CL_Expr_fvar _ _ => F | _ => T
End

(* Lean: ConLeche.Model.SortTail  Model_Inductives_TargetOutIdx.lean:52 *)
Definition CL_Model_SortTail_def:
  (CL_Model_SortTail : CL_Expr -> bool) (e:CL_Expr) <=>
    case CL_Model_piTail e of CL_Expr_sort _ => T | _ => F
End

(* Lean: ConLeche.Model.tailOk_of_sortTail  Model_Inductives_TargetOutIdx.lean:58 *)
Theorem CL_Model_tailOk_of_sortTail:
  !(e:CL_Expr). CL_Model_SortTail e ==> CL_Model_TailOk e
Proof
  simp [CL_Model_SortTail_def, CL_Model_TailOk_def] >>
  gen_tac >> Cases_on `CL_Model_piTail e` >> simp []
QED

(* Lean: ConLeche.Model.tail_instantiate1  Model_Inductives_TargetOutIdx.lean:62 *)
Theorem CL_Model_tail_instantiate1:
  !(v:CL_Expr) (e:CL_Expr) (k:num).
    CL_Model_TailOk e ==>
    CL_Model_piCount (CL_Expr_instantiate1 e v k) = CL_Model_piCount e /\
    (CL_Model_SortTail (CL_Expr_instantiate1 e v k) <=> CL_Model_SortTail e) /\
    CL_Model_TailOk (CL_Expr_instantiate1 e v k)
Proof
  gen_tac >> Induct_on `e` >>
  fs [CL_Expr_instantiate1_def, CL_Model_piCount_def,
        CL_Model_TailOk_def, CL_Model_SortTail_def, CL_Model_piTail_def] >>
  metis_tac []
QED

(* Lean: ConLeche.Model.tailOk_of_instantiate1_fvar  Model_Inductives_TargetOutIdx.lean:85 *)
Theorem CL_Model_tailOk_of_instantiate1_fvar:
  !(d:num) (ty:CL_Expr) (e:CL_Expr) (k:num).
    CL_Model_TailOk (CL_Expr_instantiate1 e (CL_Expr_fvar d ty) k) ==> CL_Model_TailOk e
Proof
  rpt gen_tac >> qid_spec_tac `k` >> Induct_on `e` >>
  fs [CL_Expr_instantiate1_def, CL_Model_TailOk_def, CL_Model_piTail_def] >>
  rpt gen_tac >> rpt COND_CASES_TAC >> simp [CL_Model_piTail_def] >> metis_tac []
QED

(* Lean: ConLeche.Model.tail_instantiateLevelParams  Model_Inductives_TargetOutIdx.lean:107 *)
Theorem CL_Model_tail_instantiateLevelParams:
  !(ks:CL_Name list) (us:CL_Level list) (e:CL_Expr).
    CL_Model_piCount (CL_Expr_instantiateLevelParams ks us e) = CL_Model_piCount e /\
    (CL_Model_SortTail (CL_Expr_instantiateLevelParams ks us e) <=> CL_Model_SortTail e) /\
    (CL_Model_TailOk (CL_Expr_instantiateLevelParams ks us e) <=> CL_Model_TailOk e)
Proof
  ntac 2 gen_tac >> Induct_on `e` >>
  fs [CL_Expr_instantiateLevelParams_def, CL_Model_piCount_def,
        CL_Model_TailOk_def, CL_Model_SortTail_def, CL_Model_piTail_def]
QED

(* Lean: ConLeche.Model.tail_instPisWith  Model_Inductives_TargetOutIdx.lean:128 *)
Theorem CL_Model_tail_instPisWith:
  !(ds:CL_Expr list) (e:CL_Expr) (ty:CL_Expr).
    CL_Model_TailOk e ==>
    CL_instPisWith ds e = SOME ty ==>
    CL_Model_piCount e = LENGTH ds + CL_Model_piCount ty /\ (CL_Model_SortTail ty <=> CL_Model_SortTail e)
Proof
  Induct_on `ds` >- simp [CL_instPisWith_def] >>
  gen_tac >> Cases_on `e` >> simp [CL_instPisWith_def] >>
  rpt gen_tac >>
  rename1 `CL_Model_TailOk (CL_Expr_forallE a b) ==> CL_instPisWith ds (CL_Expr_instantiate1 b x 0) = SOME ty ==> _` >>
  strip_tac >> strip_tac >>
  `CL_Model_TailOk b` by fs [CL_Model_TailOk_def, CL_Model_piTail_def] >>
  mp_tac (Q.SPECL [`x`,`b`,`0`] CL_Model_tail_instantiate1) >> simp [] >> strip_tac >>
  qpat_x_assum `!e ty. _` (qspecl_then [`CL_Expr_instantiate1 b x 0`,`ty`] mp_tac) >>
  simp [] >> strip_tac >>
  fs [CL_Model_piCount_def, CL_Model_SortTail_def, CL_Model_piTail_def,
      GSYM ADD1, ADD_CLAUSES]
QED

(* Lean: ConLeche.Model.tailOk_of_read  Model_Inductives_TargetOutIdx.lean:151 *)
Theorem CL_Model_tailOk_of_read:
  !(env:CL_Env) (phi:CL_Name -> num) (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (n:num) (e:CL_Expr) (d:num) (ab:CL_Term_Term list) (u:num).
    CL_Model_piCount e = n ==>
    CL_Verify_denote acval env phi d e = SOME (CL_Semantics_mkPisAV ab (CL_Term_Term_sort u)) ==>
    CL_Model_TailOk e
Proof
  rpt gen_tac >> qid_spec_tac `u` >> qid_spec_tac `ab` >>
  qid_spec_tac `d` >> qid_spec_tac `e` >> Induct_on `n` >-
    (gen_tac >> Cases_on `e` >>
     simp [CL_Model_piCount_def, CL_Model_TailOk_def, CL_Model_piTail_def,
           CL_Verify_denote_bvar, CL_Verify_denote_fvar] >>
     gen_tac >> Cases_on `ab` >> simp [CL_Semantics_mkPisAV_def]) >>
  gen_tac >> Cases_on `e` >> simp [CL_Model_piCount_def, ADD1] >>
  rpt gen_tac >> strip_tac >> disch_then (strip_assume_tac o MATCH_MP CL_Verify_denote_forallE_inv) >>
  Cases_on `ab` >> gvs [CL_Semantics_mkPisAV_def] >>
  metis_tac [CL_Model_tailOk_of_instantiate1_fvar, CL_Model_piCount_instantiate1_fvar,
             CL_Model_TailOk_def, CL_Model_piTail_def]
QED

(* Lean: ConLeche.Model.read_of_sortTail  Model_Inductives_TargetOutIdx.lean:188 *)
Theorem CL_Model_read_of_sortTail:
  !(env:CL_Env) (phi:CL_Name -> num) (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (n:num) (e:CL_Expr) (d:num) (ea:CL_Term_Term).
    CL_Model_piCount e = n ==>
    CL_Model_SortTail e ==>
    CL_Verify_denote acval env phi d e = SOME ea ==>
    (?(ab:CL_Term_Term list) (u:num). ea = CL_Semantics_mkPisAV ab (CL_Term_Term_sort u) /\ LENGTH ab = n)
Proof
  rpt gen_tac >> qid_spec_tac `ea` >> qid_spec_tac `d` >>
  qid_spec_tac `e` >> Induct_on `n` >-
    (gen_tac >> Cases_on `e` >>
     simp [CL_Model_piCount_def, CL_Model_SortTail_def, CL_Model_piTail_def,
           CL_Verify_denote_sort, CL_Semantics_mkPisAV_def]) >>
  gen_tac >> Cases_on `e` >> simp [CL_Model_piCount_def, ADD1] >>
  rpt gen_tac >> strip_tac >> strip_tac >>
  disch_then (strip_assume_tac o MATCH_MP CL_Verify_denote_forallE_inv) >>

  rename1 `CL_Verify_denote acval env phi (d + 1) (CL_Expr_instantiate1 b (CL_Expr_fvar d a) 0) = SOME ba` >>
  `CL_Model_SortTail b` by fs [CL_Model_SortTail_def, CL_Model_piTail_def] >>
  `CL_Model_SortTail (CL_Expr_instantiate1 b (CL_Expr_fvar d a) 0)` by
     metis_tac [CL_Model_tail_instantiate1, CL_Model_tailOk_of_sortTail] >>
  `?ab u. ba = CL_Semantics_mkPisAV ab (CL_Term_Term_sort u) /\ LENGTH ab = n` by
     metis_tac [CL_Model_piCount_instantiate1_fvar] >>
  qexistsl_tac [`ta::ab`, `u`] >> simp [CL_Semantics_mkPisAV_def]
QED

(* Lean: ConLeche.Model.instPis_count_of_read  Model_Inductives_TargetOutIdx.lean:214 *)
Theorem CL_Model_instPis_count_of_read:
  !(env:CL_Env) (phi:CL_Name -> num) (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (e:CL_Expr) (d:num) (ab:CL_Term_Term list) (u:num).
    CL_Verify_denote acval env phi d e = SOME (CL_Semantics_mkPisAV ab (CL_Term_Term_sort u)) ==>
    (!(ks:CL_Name list) (us:CL_Level list) (ds:CL_Expr list) (ty:CL_Expr) (s:CL_Level).
       CL_instPisWith ds (CL_Expr_instantiateLevelParams ks us e) = SOME ty ==>
       SND (CL_Expr_piBinders ty) = CL_Expr_sort s ==>
       LENGTH ds + LENGTH (FST (CL_Expr_piBinders ty)) = LENGTH ab)
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  simp [CL_Model_piBinders_snd_eq, GSYM CL_Model_piCount_eq_length] >> strip_tac >>
  `CL_Model_SortTail ty` by simp [CL_Model_SortTail_def] >>
  `CL_Model_TailOk e` by metis_tac [CL_Model_tailOk_of_read] >>
  strip_assume_tac (Q.SPECL [`ks`,`us`,`e`] CL_Model_tail_instantiateLevelParams) >>
  `CL_Model_TailOk (CL_Expr_instantiateLevelParams ks us e)` by fs [] >>
  drule_all CL_Model_tail_instPisWith >> strip_tac >>
  `CL_Model_SortTail e` by metis_tac [] >>
  `?ab' u'. CL_Semantics_mkPisAV ab (CL_Term_Term_sort u) =
            CL_Semantics_mkPisAV ab' (CL_Term_Term_sort u') /\ LENGTH ab' = CL_Model_piCount e` by
    metis_tac [CL_Model_read_of_sortTail] >>
  drule CL_Model_mkPisAV_sort_eq >> strip_tac >> fs []
QED

(* Lean: ConLeche.Model.piTail_instantiate1_sort  Model_Inductives_TargetOutIdx.lean:239 *)
Theorem CL_Model_piTail_instantiate1_sort:
  !(v:CL_Expr) (l:CL_Level) (e:CL_Expr) (k:num).
    CL_Model_piTail e = CL_Expr_sort l ==> CL_Model_piTail (CL_Expr_instantiate1 e v k) = CL_Expr_sort l
Proof
  ntac 2 gen_tac >> Induct_on `e` >>
  fs [CL_Expr_instantiate1_def, CL_Model_piTail_def]
QED

(* Lean: ConLeche.Model.piTail_instantiateLevelParams_sort  Model_Inductives_TargetOutIdx.lean:256 *)
Theorem CL_Model_piTail_instantiateLevelParams_sort:
  !(ks:CL_Name list) (us:CL_Level list) (l:CL_Level) (e:CL_Expr).
    CL_Model_piTail e = CL_Expr_sort l ==>
    CL_Model_piTail (CL_Expr_instantiateLevelParams ks us e) = CL_Expr_sort (CL_Level_subst ks us l)
Proof
  ntac 3 gen_tac >> Induct_on `e` >>
  fs [CL_Expr_instantiateLevelParams_def, CL_Model_piTail_def]
QED
