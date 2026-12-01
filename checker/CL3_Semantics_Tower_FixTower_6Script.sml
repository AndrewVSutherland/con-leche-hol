Theory CL3_Semantics_Tower_FixTower_6
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_SetModel_Value CL_SetModel_Ops_3 CLT_Semantics_Interp CLT_SetTheory_Derive_Univ
  CL_SetTheory_Derive_Univ_1 CL_Semantics_WellDenoted_1 CLT_Semantics_WellDenoted CLT_SetTheory_Core
  CLT_SetModel_Ops CL_Semantics_Interp_1 CLT_SetTheory_Derive_TypeU CL3_Semantics_Tower_FixTower_1
  CL3_Semantics_Tower_FixTower_2 CL3_Semantics_Tower_FixTower_3 CL3_Semantics_Tower_FixTower_4
  CL3_Semantics_Tower_FixTower_5
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.famTyAV_facts  Semantics_Tower_FixTower.lean:72 *)
Theorem CL_Semantics_famTyAV_facts:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(u:num) (w:num) (rhop:num -> 'V) (Ids:CL_Term_Term list).
       CL_Semantics_IdxOk L u rhop Ids ==>
       CL_Semantics_interp L rhop (CL_Semantics_famTyAV u w Ids) =
         CL_SetModel_lfpFamSpace L w (CL_Semantics_idxSet L u rhop Ids) /\
       L.Mem (CL_SetModel_lfpFamSpace L w (CL_Semantics_idxSet L u rhop Ids))
         (CL_SetTheory_univ L (MAX u (w + 1))) /\
       CL_Semantics_WellDenoted L rhop (CL_Semantics_famTyAV u w Ids))
Proof
  gen_tac >> disch_tac >> rpt gen_tac >> disch_tac >>
  drule_then (qspecl_then [`u`, `rhop`, `Ids`] mp_tac)
    CL_Semantics_idxTyAV_facts >>
  impl_tac >- first_assum ACCEPT_TAC >>
  strip_tac >>
  simp [CL_Semantics_famTyAV_def, CL_SetModel_lfpFamSpace_def,
        CL_Semantics_interp_pi, CL_Semantics_interp_sort,
        CL_Semantics_WellDenoted_pi, CL_Semantics_WellDenoted_sort,
        CL_SetTheory_IsTy_univ] >>
  conj_tac
  >- (mp_tac (Q.SPECL [`L`, `u`, `w + 1`,
                       `CL_Semantics_idxSet L u rhop Ids`,
                       `\x. CL_SetTheory_univ L w`] CL_SetModel_piV_mem_univ) >>
      simp [CL_SetTheory_univ_mem_univ])
  >- metis_tac [CL_SetTheory_IsTy_of_mem_univ]
QED
