Theory CL3_SetModel_Value_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_SetTheory_Derive_Univ CLT_SetTheory_Core CLT_SetTheory_Derive_Empty CLT_SetTheory_Derive_Pt
  CL_SetTheory_Derive_Univ_1 CLT_SetModel_Value CLT_SetModel_Ops CL_SetTheory_Derive_Pt_1
  CLT_SetTheory_Derive_Graphs CL_SetTheory_Derive_Empty_1 CL_SetModel_Ops_1 CL_SetModel_Ops_3
  CLT_SetTheory_Derive_Choice CLT_SetTheory_Derive_LfpFam CLT_SetTheory_Derive_Sigma
  CL3_SetTheory_Derive_Univ_1 CL3_SetModel_Ops_1 CL3_SetModel_Ops_2 CL3_SetTheory_Derive_Empty_1
  CL3_SetTheory_Derive_Choice_1 CL3_SetTheory_Derive_LfpFam_1 CL3_SetTheory_Derive_LfpFam_2
  CL3_SetTheory_Derive_LfpFam_3 CL3_SetTheory_Derive_Sigma_1 CL3_SetTheory_Derive_Sigma_2 CL3_SetModel_Value_1
  CL3_SetModel_Value_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SetModel.empty_mem_univZero  SetModel_Value.lean:329 *)
Theorem CL_SetModel_empty_mem_univZero:
  !(L:'V CL_SetTheory_ops). CL_SetTheory L ==> L.Mem (CL_SetTheory_empty L) (CL_SetTheory_univZero L)
Proof
  metis_tac [CL_SetTheory_empty_mem_univ, CL_SetTheory_univ_zero]
QED

(* Lean: ConLeche.SetModel.piV_dneg_eq  SetModel_Value.lean:334 *)
Theorem CL_SetModel_piV_dneg_eq:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(A:'V).
       CL_SetModel_piV L (CL_SetModel_piV L A (\(x:'V). CL_SetTheory_empty L))
         (\(x:'V). CL_SetTheory_empty L) =
         CL_SetModel_dnegSpace L A)
Proof
  simp [CL_SetModel_piV_eq_zero, CL_SetModel_empty_mem_univZero,
        CL_SetModel_dnegSpace_def]
QED

(* Lean: ConLeche.SetModel.exists_mem_of_dneg  SetModel_Value.lean:340 *)
Theorem CL_SetModel_exists_mem_of_dneg:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==> (!(A:'V) (h:'V). L.Mem h (CL_SetModel_dnegSpace L A) ==> (?(x:'V). L.Mem x A))
Proof
  rpt strip_tac >> Cases_on `?x. L.Mem x A` >> simp [] >>
  `A = CL_SetTheory_empty L` by metis_tac [CL_SetTheory_eq_empty] >>
  `L.Mem (CL_SetTheory_pt L)
     (CL_SetModel_piR L 0 A (\x. CL_SetTheory_empty L))` by
    simp [CL_SetModel_piR_zero_empty, CL_SetTheory_pt_mem_unitSet] >>
  fs [CL_SetModel_dnegSpace_def] >>
  drule_then (qspecl_then
    [`0`, `CL_SetModel_piR L 0 A (\x. CL_SetTheory_empty L)`,
     `h`, `CL_SetTheory_pt L`, `\x. CL_SetTheory_empty L`] mp_tac)
    CL_SetModel_app_mem_piR >>
  simp [CL_SetModel_empty_mem_univZero, CL_SetTheory_not_mem_empty]
QED

(* Lean: ConLeche.SetModel.choiceV_app  SetModel_Value.lean:357 *)
Theorem CL_SetModel_choiceV_app:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(u:num) (A:'V) (h:'V).
       L.Mem A (CL_SetTheory_univ L u) ==>
       L.Mem h (CL_SetModel_dnegSpace L A) ==>
       CL_SetTheory_app L (CL_SetTheory_app L (CL_SetModel_choiceV L u) A) h = CL_SetTheory_schoice L A)
Proof
  simp [CL_SetModel_choiceV_def, CL_SetModel_app_lamV]
QED

(* Lean: ConLeche.SetModel.choiceV_mem  SetModel_Value.lean:361 *)
Theorem CL_SetModel_choiceV_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(u:num).
       L.Mem (CL_SetModel_choiceV L u)
         (CL_SetModel_piV L (CL_SetTheory_univ L u)
            (\(A:'V). CL_SetModel_piV L (CL_SetModel_dnegSpace L A) (\(x:'V). A))))
Proof
  rpt strip_tac >> REWRITE_TAC [CL_SetModel_choiceV_def] >>
  irule CL_SetModel_lamV_mem >>
  simp [CL_SetModel_IsTy_piV] >> rpt strip_tac >>
  irule CL_SetModel_lamV_mem >>
  rpt strip_tac >>
  metis_tac [CL_SetTheory_IsTy_of_mem_univ,
             CL_SetModel_exists_mem_of_dneg, CL_SetTheory_schoice_mem]
QED

(* Lean: ConLeche.SetModel.lfpFamSpace_eq  SetModel_Value.lean:390 *)
Theorem CL_SetModel_lfpFamSpace_eq:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (II:'V).
       CL_SetModel_lfpFamSpace L w II = CL_SetTheory_famSpaceIn L (CL_SetTheory_univ L w) II)
Proof
  rpt strip_tac >> REWRITE_TAC [CL_SetModel_lfpFamSpace_def] >>
  Cases_on `?i. L.Mem i II`
  >- (simp [CL_SetTheory_famSpaceIn_def] >>
      `CL_SetModel_piV L II (\x. CL_SetTheory_univ L w) =
       CL_SetModel_piR L (w + 1) II (\x. CL_SetTheory_univ L w)` by
        (irule CL_SetModel_piV_univ_eq_pos >> simp [] >> metis_tac []) >>
      fs [CL_SetModel_piR_pos]) >>
  fs [CL_SetTheory_famSpaceIn_def, CL_SetModel_piV_of_empty]
QED

(* Lean: ConLeche.SetModel.lfpFamSpace_eq_pos  SetModel_Value.lean:400 *)
Theorem CL_SetModel_lfpFamSpace_eq_pos:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (II:'V) (i:'V).
       L.Mem i II ==>
       CL_SetModel_lfpFamSpace L w II = CL_SetModel_piR L (w + 1) II (\(x:'V). CL_SetTheory_univ L w))
Proof
  rpt strip_tac >> REWRITE_TAC [CL_SetModel_lfpFamSpace_def] >>
  irule CL_SetModel_piV_univ_eq_pos >> simp [] >> metis_tac []
QED

(* Lean: ConLeche.SetModel.lamV_eq_famOf  SetModel_Value.lean:405 *)
Theorem CL_SetModel_lamV_eq_famOf:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(A:'V) (FF:'V -> 'V).
       (!(x:'V). L.Mem x A ==> FF x <> CL_SetTheory_pt L) ==>
       CL_SetModel_lamV L A FF = CL_SetTheory_famOf L FF A)
Proof
  rpt strip_tac >> Cases_on `?x. L.Mem x A` >>
  simp [CL_SetTheory_famOf_def]
  >- (irule CL_SetModel_lamV_eq_graph >>
      metis_tac [CL_SetModel_lamV_ne_pt_of]) >>
  irule CL_SetModel_lamV_of_empty >> metis_tac []
QED

(* Lean: ConLeche.SetModel.famOf_mem_lfpFamSpace  SetModel_Value.lean:417 *)
Theorem CL_SetModel_famOf_mem_lfpFamSpace:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (II:'V) (G:'V -> 'V).
       (!(i:'V). L.Mem i II ==> L.Mem (G i) (CL_SetTheory_univ L w)) ==>
       L.Mem (CL_SetTheory_famOf L G II) (CL_SetModel_lfpFamSpace L w II))
Proof
  simp [CL_SetModel_lfpFamSpace_eq, CL_SetTheory_famOf_mem_famSpaceIn]
QED

(* Lean: ConLeche.SetModel.famSpace_subset_lfpFamSpace  SetModel_Value.lean:422 *)
Theorem CL_SetModel_famSpace_subset_lfpFamSpace:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (II:'V).
       CL_SetTheory_Subset L (CL_SetTheory_famSpace L w II) (CL_SetModel_lfpFamSpace L w II))
Proof
  simp [CL_SetModel_lfpFamSpace_eq, CL_SetTheory_famSpace_subset_univ]
QED

(* Lean: ConLeche.SetModel.max_succ_ne_zero  SetModel_Value.lean:436 *)
Theorem CL_SetModel_max_succ_ne_zero:
  !(u:num) (w:num). MAX u (w + 1) <> 0
Proof
  rw [MAX_DEF] >> decide_tac
QED

(* Lean: ConLeche.SetModel.lfpFamSet_mem_space  SetModel_Value.lean:441 *)
Theorem CL_SetModel_lfpFamSet_mem_space:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (II:'V) (FF:'V). L.Mem (CL_SetTheory_lfpFamSet L w II FF) (CL_SetModel_lfpFamSpace L w II))
Proof
  rpt strip_tac >>
  metis_tac [CL_SetTheory_Subset_def, CL_SetModel_famSpace_subset_lfpFamSpace,
             CL_SetTheory_lfpFamSet_mem]
QED

(* Lean: ConLeche.SetModel.lfpFamV_mem  SetModel_Value.lean:444 *)
Theorem CL_SetModel_lfpFamV_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(u:num) (w:num).
       L.Mem (CL_SetModel_lfpFamV L u w)
         (CL_SetModel_piV L (CL_SetTheory_univ L u)
            (\(II:'V).
               CL_SetModel_piV L (CL_SetModel_lfpFamFunSpace L w II)
                 (\(x:'V). CL_SetModel_lfpFamSpace L w II))))
Proof
  rpt strip_tac >> REWRITE_TAC [CL_SetModel_lfpFamV_def] >>
  irule CL_SetModel_lamV_mem >>
  simp [CL_SetModel_IsTy_piV] >> rpt strip_tac >>
  irule CL_SetModel_lamV_mem >>
  simp [CL_SetModel_lfpFamSet_mem_space] >>
  simp [CL_SetModel_lfpFamSpace_def, CL_SetModel_IsTy_piV]
QED

(* Lean: ConLeche.SetModel.ndTowerSet_mem_univ  SetModel_Value.lean:473 *)
Theorem CL_SetModel_ndTowerSet_mem_univ:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(r:num) (FF:num -> 'V) (n:num) (s:num).
       (!(m:num). m < s + n ==> L.Mem (FF m) (CL_SetTheory_univ L r)) ==>
       L.Mem (CL_SetModel_ndTowerSet L r FF s n) (CL_SetTheory_univ L r))
Proof
  rpt strip_tac >> pop_assum mp_tac >>
  qid_spec_tac `s` >> qid_spec_tac `n` >>
  Induct_on `n` >>
  simp [CL_SetModel_ndTowerSet_def, CL_SetTheory_unitSetAt_mem_univ] >>
  rpt strip_tac >>
  drule_then (qspecl_then
    [`r`, `r`, `FF s`, `\x. CL_SetModel_ndTowerSet L r FF (s + 1) n`] mp_tac)
    CL_SetTheory_sigma_mem_univ >>
  simp [MAX_DEF] >> disch_then irule >>
  (conj_tac
   >- (first_x_assum irule >> decide_tac) >>
   first_x_assum irule >> rpt strip_tac >>
   first_x_assum irule >> decide_tac)
QED
