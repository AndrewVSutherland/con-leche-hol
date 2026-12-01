Theory CL3_Model_Inductives_BlockRuleFit_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_SetTheory_Core CLT_Kernel_Name CLT_Semantics_Interp CLT_Semantics_Sat CLT_Kernel_Env
  CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3
  CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6
  CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9
  CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12
  CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14 CL3_Model_Inductives_StructRecKit_1
  CL3_Model_Inductives_StructRecKit_2 CL3_Model_Inductives_BlockRep_1 CL3_Model_Inductives_BlockRep_2
  CL3_Model_Inductives_BlockRep_3 CL3_Model_Inductives_BlockRep_4 CL3_Model_Inductives_BlockRep_5
  CL3_Kernel_Inductives_FieldTele_1 CL3_Kernel_Inductives_FieldTele_2 CL3_Kernel_Inductives_FieldTele_3
  CL3_Model_Inductives_FixKit_1 CL3_Model_Inductives_FixKit_2 CL3_Model_Inductives_FixKit_3
  CL3_Model_Inductives_FixKit_4 CL3_Model_Inductives_FixKit_5 CL3_Model_Inductives_FixKit_6
  CL3_Model_Inductives_FixKit_7 CL3_Model_Inductives_FixKit_8 CL3_Model_Inductives_FixKit_9
  CL3_Model_Inductives_FixKit_10 CL3_Model_Inductives_FixKit_11 CL3_Model_Inductives_FixKit_12
  CL3_Model_Inductives_FixKit_13 CL3_Model_Inductives_FixKit_14 CL3_Model_Inductives_FixKit_15
  CL3_Model_Inductives_FixKit_16 CL3_Model_Inductives_FixKit_17 CL3_Model_Inductives_FixKit_18
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.spineFit_split  Model_Inductives_BlockRuleFit.lean:97 *)
Theorem CL_Model_spineFit_split:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(Fs:CL_Term_Term list) (rho:num -> 'V) (ass:'V list).
       CL_Semantics_SpineFit L rho Fs ass ==>
       (!(n:num).
          n <= LENGTH Fs ==>
          CL_Semantics_SpineFit L rho (TAKE n Fs) (TAKE n ass) /\
          CL_Semantics_SpineFit L (CL_Semantics_consList (TAKE n ass) rho) (DROP n Fs) (DROP n ass)))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  qspecl_then [`TAKE n Fs`, `DROP n Fs`, `rho`, `ass`] mp_tac
    (MATCH_MP CL_Semantics_spineFit_append_inv (ASSUME ``CL_SetTheory (L:'V CL_SetTheory_ops)``)) >>
  simp [] >> strip_tac >>
  `LENGTH as1 = LENGTH (TAKE n Fs)` by metis_tac [CL_Semantics_SpineFit_length_eq] >>
  `LENGTH as1 = n` by simp [] >>
  `TAKE n ass = as1` by metis_tac [TAKE_LENGTH_APPEND] >>
  `DROP n ass = as2` by metis_tac [DROP_LENGTH_APPEND] >>
  asm_rewrite_tac []
QED

(* Lean: ConLeche.Model.blockCtorSpine_split  Model_Inductives_BlockRuleFit.lean:117 *)
Theorem CL_Model_blockCtorSpine_split:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(d:'V CL_Model_BlockData) (mm:num) (j:num) (ctor:CL_ConstantVal # num).
       oEL j (d.ctorsM mm) = SOME ctor ==>
       (!(psi:CL_Name -> num) (rho:num -> 'V) (ys:CL_Term_Term list).
          LENGTH (d.dsF mm j psi) = d.nP + SND ctor ==>
          CL_Semantics_SpineFit L rho (d.dsF mm j psi) (MAP (CL_Semantics_interp L rho) ys) ==>
          (!(sigma:num -> 'V).
             CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_params d psi)) sigma <=>
               CL_Semantics_Sat L (REVERSE (TAKE d.nP (d.dsF mm j psi))) sigma) ==>
          LENGTH (CL_Model_BlockData_params d psi) = d.nP ==>
          CL_Semantics_SpineFit L rho (CL_Model_BlockData_params d psi)
            (MAP (CL_Semantics_interp L rho) (TAKE d.nP ys)) /\
          CL_Semantics_SpineFit L
            (CL_Semantics_consList (MAP (CL_Semantics_interp L rho) (TAKE d.nP ys)) rho)
            (CL_List_getD (CL_Model_BlockData_Fss d mm psi) j [])
            (MAP (CL_Semantics_interp L rho) (DROP d.nP ys))))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  `d.nP <= LENGTH (d.dsF mm j psi)` by simp [] >>
  `CL_Semantics_SpineFit L rho (TAKE d.nP (d.dsF mm j psi))
      (MAP (CL_Semantics_interp L rho) (TAKE d.nP ys)) /\
   CL_Semantics_SpineFit L
      (CL_Semantics_consList (MAP (CL_Semantics_interp L rho) (TAKE d.nP ys)) rho)
      (DROP d.nP (d.dsF mm j psi))
      (MAP (CL_Semantics_interp L rho) (DROP d.nP ys))` by
    (qspecl_then [`d.dsF mm j psi`, `rho`, `MAP (CL_Semantics_interp L rho) ys`]
       (drule_then (qspec_then `d.nP` mp_tac))
       (MATCH_MP CL_Model_spineFit_split (ASSUME ``CL_SetTheory (L:'V CL_SetTheory_ops)``)) >>
     simp [GSYM MAP_TAKE, GSYM MAP_DROP]) >>
  conj_tac
  >- (`LENGTH (TAKE d.nP (d.dsF mm j psi)) = d.nP` by
        metis_tac [LENGTH_TAKE] >>
      `LENGTH (MAP (CL_Semantics_interp L rho) (TAKE d.nP ys)) = d.nP` by
        metis_tac [CL_Semantics_SpineFit_length_eq] >>
      metis_tac [CL_Model_spineFit_iff_of_sat_iff]) >>
  `CL_List_getD (CL_Model_BlockData_Fss d mm psi) j [] = DROP d.nP (d.dsF mm j psi)` by
    (simp [CL_Model_BlockData_Fss_def, CL_Model_BlockData_cds_def] >>
     irule CL_Model_fssOfR_fixCtorDataList_getD >> metis_tac []) >>
  asm_rewrite_tac []
QED
