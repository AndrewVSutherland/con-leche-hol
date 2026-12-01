Theory CL3_Model_Inductives_ContN2_5
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Prelude CL_SetModel_Ops_2 CLT_Term_Syntax CLT_Semantics_Interp CLT_Semantics_Tower_TowerKit CLT_SetTheory_Core
  CLT_SetModel_Ops CL_Semantics_Interp_1 CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_Inductives_FieldTele
  CLT_SetTheory_Derive_Pt CLT_Kernel_ExprOps CL3_Semantics_NoBVar_1 CL3_Semantics_Inductives_HoleMono_1
  CL3_Semantics_Inductives_HoleMono_2 CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
  CL3_Semantics_SubstAV_1 CL3_Semantics_SubstAV_2 CL3_Verify_SubstFvars_1 CL3_Verify_SubstFvars_2
  CL3_Verify_SubstFvars_3 CL3_Model_Reading_SubstFvars_1 CL3_Model_Inductives_ContSubst_1
  CL3_Model_Inductives_ContN2_1 CL3_Model_Inductives_ContN2_2 CL3_Model_Inductives_ContN2_3
  CL3_Model_Inductives_ContN2_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.TeleEq.tower  Model_Inductives_ContN2.lean:287 *)
Theorem CL_Model_TeleEq_tower:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(B:CL_Term_Term) (Fs:CL_Term_Term list) (rho:num -> 'V) (rho':num -> 'V).
       CL_Model_TeleEq L rho rho' Fs ==>
       (!(sigma:num -> 'V) (sigma':num -> 'V).
          CL_Semantics_interp L sigma B = CL_Semantics_interp L sigma' B) ==>
       CL_Semantics_interp L rho (CL_Semantics_mkPisAV Fs B) =
         CL_Semantics_interp L rho' (CL_Semantics_mkPisAV Fs B))
Proof
  rpt gen_tac >> strip_tac >> gen_tac >> Induct_on `Fs` >-
    simp [CL_Semantics_mkPisAV_def] >>
  simp [CL_Model_TeleEq_def, CL_Semantics_mkPisAV_def] >>
  rpt strip_tac >> asm_simp_tac bool_ss [CL_Semantics_interp_pi] >>
  irule CL_SetModel_piV_congr >> simp [] >> metis_tac []
QED

(* Lean: ConLeche.Model.teleEq_of_noBVarTele  Model_Inductives_ContN2.lean:297 *)
Theorem CL_Model_teleEq_of_noBVarTele:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(Fs:CL_Term_Term list) (P:num -> bool) (rho:num -> 'V) (rho':num -> 'V).
       CL_Semantics_NoBVarTele P Fs ==> CL_Semantics_AgreeOff P rho rho' ==> CL_Model_TeleEq L rho rho' Fs)
Proof
  rpt gen_tac >> strip_tac >> Induct_on `Fs` >>
  simp [CL_Semantics_NoBVarTele_def, CL_Model_TeleEq_def] >>
  metis_tac [CL_Semantics_interp_congr_noBVar, CL_Semantics_agreeOff_cons]
QED

(* Lean: ConLeche.Model.piCount_eq_length  Model_Inductives_ContN2.lean:321 *)
Theorem CL_Model_piCount_eq_length:
  !(e:CL_Expr). CL_Model_piCount e = LENGTH (FST (CL_Expr_piBinders e))
Proof
  Induct >> simp [CL_Model_piCount_def, CL_Expr_piBinders_def,
                  pairTheory.UNCURRY_VAR]
QED

(* Lean: ConLeche.Model.mkPisAV_sort_eq  Model_Inductives_ContN2.lean:327 *)
Theorem CL_Model_mkPisAV_sort_eq:
  !(ab:CL_Term_Term list) (ab':CL_Term_Term list) (u:num) (u':num).
    CL_Semantics_mkPisAV ab (CL_Term_Term_sort u) = CL_Semantics_mkPisAV ab' (CL_Term_Term_sort u') ==>
    ab = ab' /\ u = u'
Proof
  Induct_on `ab` >> Cases_on `ab'` >>
  simp [CL_Semantics_mkPisAV_def] >> metis_tac []
QED

(* Lean: ConLeche.Model.consList_map_apply  Model_Inductives_ContN2.lean:340 *)
Theorem CL_Model_consList_map_apply:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(vs:'V list) (tau:num -> 'V) (q:num).
       CL_Semantics_consList vs tau q =
         (if q < LENGTH vs then
            CL_List_getD vs (LENGTH vs - 1 - q) (CL_SetTheory_pt L)
          else
            tau (q - LENGTH vs)))
Proof
  rpt strip_tac >> IF_CASES_TAC >> ASM_REWRITE_TAC []
  >- (drule_then irule CL_Semantics_consList_getD_of_lt >> simp []) >>
  `q - LENGTH vs + LENGTH vs = q` by decide_tac >>
  qspecl_then [`vs`, `tau`, `q - LENGTH vs`] mp_tac
    CL_Semantics_consList_apply_add >> ASM_REWRITE_TAC []
QED

(* Lean: ConLeche.Model.substTele_length  Model_Inductives_ContN2.lean:364 *)
Theorem CL_Model_substTele_length:
  !(tau:num -> CL_Term_Term) (k:num) (ab:CL_Term_Term list).
    LENGTH (CL_Term_Term_substTele tau k ab) = LENGTH ab
Proof
  gen_tac >> Induct_on `ab` >> simp [CL_Term_Term_substTele_def]
QED

(* Lean: ConLeche.Model.substFvars_of_not_hasFvar  Model_Inductives_ContN2.lean:369 *)
Theorem CL_Model_substFvars_of_not_hasFvar:
  !(b:num) (D:num) (s:num -> CL_Expr) (e:CL_Expr). ~CL_Expr_hasFvar e ==> CL_Expr_substFvars b D s e = e
Proof
  rpt gen_tac >> Induct_on `e` >>
  simp [CL_Expr_hasFvar_def, CL_Expr_substFvars_def] >> rw [] >> fs []
QED

(* Lean: ConLeche.Model.keyFrame  Model_Inductives_ContN2.lean:374 *)
Definition CL_Model_keyFrame_def:
  (CL_Model_keyFrame : 'V CL_SetTheory_ops -> CL_Term_Term list -> num -> (num -> 'V) -> num -> 'V)
    (L:'V CL_SetTheory_ops)
    (dsa:CL_Term_Term list)
    (hi:num)
    (rho:num -> 'V) =
    CL_Semantics_consList (MAP (CL_Semantics_interp L rho) dsa) (\(j:num). rho (j + hi))
End

(* Lean: ConLeche.Model.keyFrame_eq_substE  Model_Inductives_ContN2.lean:379 *)
Theorem CL_Model_keyFrame_eq_substE:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(dsa:CL_Term_Term list) (hi:num) (nP:num).
       LENGTH dsa = nP ==>
       (!(rho:num -> 'V).
          CL_Model_keyFrame L dsa hi rho =
            CL_Semantics_substE L
              (CL_Model_substTau nP hi (\(i:num). CL_List_getD dsa i CL_Term_instInhabitedTerm))
              0
              rho))
Proof
  rpt strip_tac >> gvs [] >>
  drule_then (qspecl_then [`LENGTH dsa`, `0`, `hi`,
    `\i. CL_List_getD dsa i CL_Term_instInhabitedTerm`, `rho`] mp_tac)
    CL_Model_substE_substTau >>
  simp_tac bool_ss [ADD_CLAUSES, COUNT_LIST_def, MAP, CL_Semantics_consList_def] >>
  disch_then SUBST1_TAC >>
  REWRITE_TAC [FUN_EQ_THM, CL_Model_keyFrame_def] >> Q.X_GEN_TAC `q` >>
  drule_then (qspecl_then [`MAP (CL_Semantics_interp L rho) dsa`,
    `\j. rho (j + hi)`, `q`] SUBST1_TAC) CL_Model_consList_map_apply >>
  REWRITE_TAC [LENGTH_MAP] >> Cases_on `q < LENGTH dsa` >> simp [] >>
  `LENGTH dsa - (q + 1) < LENGTH dsa` by
    (qpat_x_assum `q < LENGTH dsa` mp_tac >> decide_tac) >>
  ASM_SIMP_TAC bool_ss [CL_List_getD_def, CL_Option_getD_def, oEL_THM,
                        LENGTH_MAP, EL_MAP, option_case_def]
QED
