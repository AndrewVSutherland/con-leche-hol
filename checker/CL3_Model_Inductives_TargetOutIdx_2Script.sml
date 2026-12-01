Theory CL3_Model_Inductives_TargetOutIdx_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Kernel_Name CLT_Kernel_ExprOps CLT_Term_Syntax CL_Verify_Denote_Lemmas_1 CLT_Semantics_Tower_TowerKit
  CL_Verify_Denote_1 CLT_Kernel_Level CLT_Kernel_Env CLT_Verify_Denote CLT3_Kernel_Inductives_FieldTele
  CL_Verify_Level_1 CLT_Verify_Level CL3_Kernel_Inductives_Positivity_1 CL3_Model_Inductives_ContN2_1
  CL3_Model_Inductives_ContN2_2 CL3_Model_Inductives_ContN2_3 CL3_Model_Inductives_ContN2_4
  CL3_Model_Inductives_ContN2_5 CL3_Model_Inductives_ContN2_6 CL3_Model_Inductives_ContN2_7
  CL3_Model_Inductives_ContN2_8 CL3_Model_Inductives_ContN2_9 CL3_Model_Inductives_ContN2_10
  CL3_Model_Inductives_TargetOutIdx_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.piTail_instPisWith_sort  Model_Inductives_TargetOutIdx.lean:274 *)
Theorem CL_Model_piTail_instPisWith_sort:
  !(l:CL_Level) (ds:CL_Expr list) (e:CL_Expr) (ty:CL_Expr).
    CL_Model_piTail e = CL_Expr_sort l ==>
    CL_instPisWith ds e = SOME ty ==>
    CL_Model_piTail ty = CL_Expr_sort l
Proof
  gen_tac >> Induct_on `ds`
  >- (rw [CL_instPisWith_def] >> fs []) >>
  rpt gen_tac >> Cases_on `e` >>
  simp [CL_instPisWith_def, CL_Model_piTail_def] >> rpt strip_tac >>
  rename1 `CL_instPisWith ds (CL_Expr_instantiate1 bd a 0) = SOME ty` >>
  `CL_Model_piTail (CL_Expr_instantiate1 bd a 0) = CL_Expr_sort l` by
    (irule CL_Model_piTail_instantiate1_sort >> simp []) >>
  first_x_assum (qspecl_then [`CL_Expr_instantiate1 bd a 0`, `ty`] mp_tac) >>
  simp []
QED

(* Lean: ConLeche.Model.read_sortTail_eval  Model_Inductives_TargetOutIdx.lean:291 *)
Theorem CL_Model_read_sortTail_eval:
  !(env:CL_Env) (phi:CL_Name -> num) (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (l:CL_Level) (n:num) (e:CL_Expr) (d:num) (ab:CL_Term_Term list) (u:num).
    CL_Model_piCount e = n ==>
    CL_Model_piTail e = CL_Expr_sort l ==>
    CL_Verify_denote acval env phi d e = SOME (CL_Semantics_mkPisAV ab (CL_Term_Term_sort u)) ==>
    u = CL_Level_eval phi l
Proof
  ntac 4 gen_tac >> Induct_on `n`
  >- (rpt gen_tac >> Cases_on `e` >>
      simp [CL_Model_piCount_def, CL_Model_piTail_def, CL_Verify_denote_sort] >>
      Cases_on `ab` >> simp [CL_Semantics_mkPisAV_def]) >>
  rpt gen_tac >> Cases_on `e` >>
  simp [CL_Model_piCount_def, CL_Model_piTail_def, GSYM ADD1] >>
  rpt strip_tac >> drule CL_Verify_denote_forallE_inv >> strip_tac >>
  Cases_on `ab` >> gvs [CL_Semantics_mkPisAV_def] >>
  rename1 `CL_Verify_denote acval env phi (d + 1)
     (CL_Expr_instantiate1 bd (CL_Expr_fvar d a) 0) =
     SOME (CL_Semantics_mkPisAV rest (CL_Term_Term_sort u))` >>
  `CL_Model_piTail (CL_Expr_instantiate1 bd (CL_Expr_fvar d a) 0) = CL_Expr_sort l` by
    (irule CL_Model_piTail_instantiate1_sort >> simp []) >>
  first_x_assum (qspecl_then
    [`CL_Expr_instantiate1 bd (CL_Expr_fvar d a) 0`, `d + 1`, `rest`, `u`] mp_tac) >>
  simp [CL_Model_piCount_instantiate1_fvar]
QED

(* Lean: ConLeche.Model.instPis_sort_of_read  Model_Inductives_TargetOutIdx.lean:324 *)
Theorem CL_Model_instPis_sort_of_read:
  !(env:CL_Env) (phi:CL_Name -> num) (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (e:CL_Expr) (d:num) (ab:CL_Term_Term list) (u:num) (ks:CL_Name list) (us:CL_Level list).
    CL_Verify_denote acval env (CL_Level_substFn phi ks us) d e =
      SOME (CL_Semantics_mkPisAV ab (CL_Term_Term_sort u)) ==>
    (!(ds:CL_Expr list) (ty:CL_Expr) (s:CL_Level).
       CL_instPisWith ds (CL_Expr_instantiateLevelParams ks us e) = SOME ty ==>
       SND (CL_Expr_piBinders ty) = CL_Expr_sort s ==>
       u = CL_Level_eval phi s)
Proof
  rpt strip_tac >> fs [CL_Model_piBinders_snd_eq] >>
  `CL_Model_TailOk e` by metis_tac [CL_Model_tailOk_of_read] >>
  `CL_Model_TailOk (CL_Expr_instantiateLevelParams ks us e)` by
    metis_tac [CL_Model_tail_instantiateLevelParams] >>
  `CL_Model_SortTail ty` by simp [CL_Model_SortTail_def] >>
  `CL_Model_SortTail (CL_Expr_instantiateLevelParams ks us e)` by
    metis_tac [CL_Model_tail_instPisWith] >>
  `CL_Model_SortTail e` by metis_tac [CL_Model_tail_instantiateLevelParams] >>
  `?l. CL_Model_piTail e = CL_Expr_sort l` by
    (qpat_x_assum `CL_Model_SortTail e` mp_tac >>
     simp [CL_Model_SortTail_def] >> Cases_on `CL_Model_piTail e` >> simp []) >>
  `CL_Model_piTail (CL_Expr_instantiateLevelParams ks us e) =
     CL_Expr_sort (CL_Level_subst ks us l)` by
    metis_tac [CL_Model_piTail_instantiateLevelParams_sort] >>
  `CL_Model_piTail ty = CL_Expr_sort (CL_Level_subst ks us l)` by
    metis_tac [CL_Model_piTail_instPisWith_sort] >>
  `s = CL_Level_subst ks us l` by fs [] >>
  simp [CL_Level_eval_subst] >> metis_tac [CL_Model_read_sortTail_eval]
QED
