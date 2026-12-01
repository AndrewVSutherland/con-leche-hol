Theory CL3_Model_Inductives_GenClsMinor_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Semantics_Interp CLT_Semantics_WellDenoted CLT_Semantics_Tower_TowerKit CLT_SetTheory_Core
  CLT_Model_Currency CLT_SetTheory_Derive_TypeU CLT_SetTheory_Derive_Pt CL_SetModel_Ops_3
  CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3
  CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6
  CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9
  CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12
  CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14 CL3_Model_Inductives_GenClsMinor_1
  CL3_Model_Inductives_GenClsMinor_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.isTy_of_wdTy_mkPisAV  Model_Inductives_GenClsMinor.lean:480 *)
Theorem CL_Model_isTy_of_wdTy_mkPisAV:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(B:CL_Term_Term) (tl:CL_Term_Term list) (rho:num -> 'V) (bs:'V list).
       CL_Model_WellDenotedTy L rho (CL_Semantics_mkPisAV tl B) ==>
       CL_Semantics_SpineFit L rho tl bs ==>
       CL_SetTheory_IsTy L (CL_Semantics_interp L (CL_Semantics_consList bs rho) B))
Proof
  rpt gen_tac >> strip_tac >> gen_tac >> Induct_on `tl`
  >- (rpt gen_tac >> Cases_on `bs` >> simp [CL_Semantics_mkPisAV_def,
        CL_Semantics_consList_def, CL_Semantics_SpineFit_def,
        CL_Model_WellDenotedTy_def])
  >> rpt gen_tac >> Cases_on `bs`
  >> simp [CL_Semantics_SpineFit_def, CL_Semantics_consList_def]
  >> rpt strip_tac >> first_x_assum irule
  >> fs [CL_Model_WellDenotedTy_def, CL_Semantics_mkPisAV_def,
         CL_Semantics_WellDenoted_def]
QED

(* Lean: ConLeche.Model.mkLamsAV_eq_pt  Model_Inductives_GenClsMinor.lean:490 *)
Theorem CL_Model_mkLamsAV_eq_pt:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(CC:CL_Term_Term) (lds:CL_Term_Term list) (rho:num -> 'V).
       (!(zs:'V list).
          CL_Semantics_SpineFit L rho lds zs ==>
          CL_Semantics_interp L (CL_Semantics_consList zs rho) CC = CL_SetTheory_pt L) ==>
       CL_Semantics_interp L rho (CL_Semantics_mkLamsAV lds CC) = CL_SetTheory_pt L)
Proof
  rpt gen_tac >> strip_tac >> gen_tac >> Induct_on `lds`
  >- (simp [CL_Semantics_mkLamsAV_def] >> rpt strip_tac >>
      first_x_assum (qspec_then `[]` mp_tac) >>
      simp [CL_Semantics_SpineFit_def, CL_Semantics_consList_def])
  >> simp [CL_Semantics_mkLamsAV_def, CL_Semantics_interp_def]
  >> rpt strip_tac >> irule CL_SetModel_lamV_eq_pt >> simp []
  >> gen_tac >> strip_tac
  >> qpat_x_assum `!rho. _ ==> _ = CL_SetTheory_pt L` match_mp_tac
  >> rpt strip_tac >> first_x_assum (qspec_then `x::zs` mp_tac)
  >> simp [CL_Semantics_SpineFit_def, CL_Semantics_consList_def]
QED
