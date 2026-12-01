Theory CL3_Semantics_SubstAV_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Semantics_Tower_TowerKit CLT_Semantics_Interp CLT_SetTheory_Core CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_Semantics_SubstAV_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Term.Term.substTele  Semantics_SubstAV.lean:192 *)
Definition CL_Term_Term_substTele_def:
  (CL_Term_Term_substTele : (num -> CL_Term_Term) -> num -> CL_Term_Term list -> CL_Term_Term list)
    (tau:num -> CL_Term_Term)
    _
    [] =
    [] /\
  (CL_Term_Term_substTele : (num -> CL_Term_Term) -> num -> CL_Term_Term list -> CL_Term_Term list)
    (tau:num -> CL_Term_Term)
    (k:num)
    ((d:CL_Term_Term) :: (ds:CL_Term_Term list)) =
    CL_Term_Term_substAV tau d k :: CL_Term_Term_substTele tau (k + 1) ds
End

(* Lean: ConLeche.Term.Term.substAV_mkPisAV  Semantics_SubstAV.lean:197 *)
Theorem CL_Term_Term_substAV_mkPisAV:
  !(tau:num -> CL_Term_Term) (B:CL_Term_Term) (ab:CL_Term_Term list) (k:num).
    CL_Term_Term_substAV tau (CL_Semantics_mkPisAV ab B) k =
      CL_Semantics_mkPisAV (CL_Term_Term_substTele tau k ab) (CL_Term_Term_substAV tau B (k + LENGTH ab))
Proof
  gen_tac >> gen_tac >> Induct_on `ab` >>
  simp [CL_Term_Term_substTele_def, CL_Semantics_mkPisAV_def,
        CL_Term_Term_substAV_def] >>
  simp [ADD1]
QED

(* Lean: ConLeche.Semantics.spineFit_substTele  Semantics_SubstAV.lean:218 *)
Theorem CL_Semantics_spineFit_substTele:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(tau:num -> CL_Term_Term) (ab:CL_Term_Term list) (k:num) (rho:num -> 'V) (fs:'V list).
       CL_Semantics_SpineFit L rho (CL_Term_Term_substTele tau k ab) fs <=>
         CL_Semantics_SpineFit L (CL_Semantics_substE L tau k rho) ab fs)
Proof
  gen_tac >> disch_tac >> gen_tac >>
  Induct_on `ab` >> rpt gen_tac >> Cases_on `fs` >>
  simp [CL_Term_Term_substTele_def, CL_Semantics_SpineFit_def,
        CL_Semantics_interp_substAV, CL_Semantics_cons_substE]
QED
