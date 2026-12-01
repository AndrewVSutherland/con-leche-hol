Theory CL3_Model_BasisLfp_9
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_SetTheory_Core CLT_SetTheory_Derive_Pair CLT_SetTheory_Derive_Empty CLT_SetTheory_Derive_Omega CLT_Kernel_Name
  CL_SetTheory_Derive_Empty_1 CLT_SetTheory_Derive_Pt CL_SetTheory_Derive_Pt_1 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3
  CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7
  CL3_Model_Env_BlockLfp_8 CL3_SetTheory_Derive_Omega_1 CL3_SetTheory_Derive_Omega_2 CL3_Model_BasisLfp_1
  CL3_Model_BasisLfp_2 CL3_Model_BasisLfp_3 CL3_Model_BasisLfp_4 CL3_Model_BasisLfp_5 CL3_Model_BasisLfp_6
  CL3_Model_BasisLfp_7 CL3_Model_BasisLfp_8
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.spineFit_nil_iff  Model_BasisLfp.lean:248 *)
Theorem CL_Model_spineFit_nil_iff:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==> (!(rho:num -> 'V) (fs:'V list). CL_Semantics_SpineFit L rho [] fs <=> fs = [])
Proof
  rpt gen_tac >> strip_tac >> Cases_on `fs` >> simp [CL_Semantics_SpineFit_def]
QED

(* Lean: ConLeche.Model.natF  Model_BasisLfp.lean:253 *)
Definition CL_Model_natF_def:
  (CL_Model_natF : 'V CL_SetTheory_ops -> 'V -> 'V) (L:'V CL_SetTheory_ops) (SS:'V) =
    L.sUnion
      (L.upair (L.upair (CL_SetTheory_empty L) (CL_SetTheory_empty L)) (L.image (CL_SetTheory_vsucc L) SS))
End

(* Lean: ConLeche.Model.natFits  Model_BasisLfp.lean:259 *)
Definition CL_Model_natFits_def:
  (CL_Model_natFits : 'V CL_SetTheory_ops -> 'V -> num -> 'V list -> bool) (L:'V CL_SetTheory_ops) (SS:'V)
    (j:num)
    (fs:'V list) <=>
    j = 0 /\ fs = [] \/ j = 1 /\ (?(m:'V). fs = [m] /\ L.Mem m SS)
End

(* Lean: ConLeche.Model.natInj  Model_BasisLfp.lean:264 *)
Definition CL_Model_natInj_def:
  (CL_Model_natInj : 'V CL_SetTheory_ops -> num -> 'V list -> 'V) (L:'V CL_SetTheory_ops) (j:num)
    (fs:'V list) =
    if j = 0 then CL_SetTheory_empty L else CL_SetTheory_vsucc L (CL_List_headD fs (CL_SetTheory_empty L))
End

(* Lean: ConLeche.Model.natFlds  Model_BasisLfp.lean:268 *)
Definition CL_Model_natFlds_def:
  (CL_Model_natFlds : num -> CL_Term_Term list) (j:num) = if j = 0 then [] else [CL_Term_Term_bvar 0]
End

(* Lean: ConLeche.Model.natLfp  Model_BasisLfp.lean:271 *)
Definition CL_Model_natLfp_def:
  (CL_Model_natLfp : 'V CL_SetTheory_ops -> CL_Name -> CL_Name -> CL_Name -> 'V CL_Model_LfpDatum)
    (L:'V CL_SetTheory_ops)
    (nm:CL_Name)
    (zn:CL_Name)
    (sn:CL_Name) =
    CL_Model_lfp0 L nm (\(x:CL_Name -> num). 1) (CL_Model_natF L) (CL_Model_natInj L) 2
      (\(j:num). if j = 0 then zn else sn)
      CL_Model_natFlds
End

(* Lean: ConLeche.Model.mem_natF  Model_BasisLfp.lean:276 *)
Theorem CL_Model_mem_natF:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(SS:'V) (x:'V).
       L.Mem x (CL_Model_natF L SS) <=>
         x = CL_SetTheory_empty L \/ (?(m:'V). L.Mem m SS /\ x = CL_SetTheory_vsucc L m))
Proof
  gen_tac >> strip_tac >> fs [CL_Model_natF_def, CL_SetTheory_def] >> metis_tac []
QED

Theorem mem_vsucc_local[local]:
  CL_SetTheory L ==> !z n. L.Mem z (CL_SetTheory_vsucc L n) <=> L.Mem z n \/ z = n
Proof
  strip_tac >> fs [CL_SetTheory_def, CL_SetTheory_vsucc_def,
                   CL_SetTheory_binUnion_def, CL_SetTheory_sing_def]
  >> metis_tac []
QED

(* Lean: ConLeche.Model.vsucc_inj  Model_BasisLfp.lean:289 *)
Theorem CL_Model_vsucc_inj:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==> (!(m:'V) (m':'V). CL_SetTheory_vsucc L m = CL_SetTheory_vsucc L m' ==> m = m')
Proof
  gen_tac >> disch_tac >> rpt gen_tac >> disch_tac
  >> drule mem_vsucc_local >> strip_tac
  >> drule CL_SetTheory_no_two_cycle >> strip_tac
  >> `L.Mem m (CL_SetTheory_vsucc L m)` by simp []
  >> `L.Mem m' (CL_SetTheory_vsucc L m')` by simp []
  >> metis_tac []
QED

(* Lean: ConLeche.Model.vsucc_ne_pt  Model_BasisLfp.lean:299 *)
Theorem CL_Model_vsucc_ne_pt:
  !(L:'V CL_SetTheory_ops). CL_SetTheory L ==> (!(m:'V). CL_SetTheory_vsucc L m <> CL_SetTheory_pt L)
Proof
  gen_tac >> disch_tac >> gen_tac >> disch_tac
  >> drule mem_vsucc_local >> strip_tac
  >> `L.Mem m (CL_SetTheory_vsucc L m)` by simp []
  >> `m = CL_SetTheory_ptTag L` by metis_tac [CL_SetTheory_mem_pt]
  >> `L.Mem (CL_SetTheory_empty L) (CL_SetTheory_ptTag L)` by
    simp [CL_SetTheory_empty_mem_ptTag]
  >> `L.Mem (CL_SetTheory_empty L) (CL_SetTheory_vsucc L m)` by
    metis_tac []
  >> metis_tac [CL_SetTheory_mem_pt, CL_SetTheory_not_mem_empty]
QED
