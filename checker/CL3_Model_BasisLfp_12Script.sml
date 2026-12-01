Theory CL3_Model_BasisLfp_12
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_SetTheory_Derive_Pt CLT_Kernel_Name CLT_SetTheory_Core CLT_SetTheory_Derive_LfpFam
  CLT_SetModel_TupleTower CL_SetTheory_Derive_Pt_2 CLT_SetTheory_Derive_TypeU CLT_SetTheory_Derive_Graphs
  CLT_SetTheory_Derive_LfpTuple CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3
  CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7
  CL3_Model_Env_BlockLfp_8 CL3_Semantics_Tower_FixTower_1 CL3_Semantics_Tower_FixTower_2
  CL3_Semantics_Tower_FixTower_3 CL3_Semantics_Tower_FixTower_4 CL3_Semantics_Tower_FixTower_5
  CL3_Semantics_Tower_FixTower_6 CL3_Semantics_Tower_FixTower_7 CL3_Semantics_Tower_FixTower_8
  CL3_Semantics_Tower_FixTower_9 CL3_Semantics_Tower_FixTower_10 CL3_SetTheory_Derive_TypeU_1
  CL3_SetTheory_Derive_TypeU_2 CL3_SetTheory_Derive_LfpTuple_1 CL3_SetTheory_Derive_LfpTuple_2
  CL3_SetTheory_Core_1 CL3_SetTheory_Derive_LfpFam_1 CL3_SetTheory_Derive_LfpFam_2
  CL3_SetTheory_Derive_LfpFam_3 CL3_Model_BasisLfp_1 CL3_Model_BasisLfp_2 CL3_Model_BasisLfp_3
  CL3_Model_BasisLfp_4 CL3_Model_BasisLfp_5 CL3_Model_BasisLfp_6 CL3_Model_BasisLfp_7 CL3_Model_BasisLfp_8
  CL3_Model_BasisLfp_9 CL3_Model_BasisLfp_10 CL3_Model_BasisLfp_11
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.eqLfp  Model_BasisLfp.lean:436 *)
Definition CL_Model_eqLfp_def:
  (CL_Model_eqLfp : 'V CL_SetTheory_ops -> CL_Name -> CL_Name -> ((CL_Name -> num) -> num) -> 'V CL_Model_LfpDatum)
    (L:'V CL_SetTheory_ops)
    (nm:CL_Name)
    (cn:CL_Name)
    (lv:(CL_Name -> num) -> num) =
    <| names := [nm] ;
       k := 1 ;
       N := 1 ;
       w := (\(x:CL_Name -> num). 0) ;
       params := (\(psi:CL_Name -> num). [CL_Term_Term_sort (lv psi); CL_Term_Term_bvar 0]) ;
       pars := (\(x:num) (psi:CL_Name -> num). [CL_Term_Term_sort (lv psi); CL_Term_Term_bvar 0]) ;
       ids := (\(x:num) (x1:CL_Name -> num). [CL_Term_Term_bvar 1]) ;
       u := (\(x:num) (psi:CL_Name -> num). lv psi) ;
       Phi := (\(psi:CL_Name -> num) (rhop:num -> 'V) (x:num -> 'V) (x1:num).
               CL_SetTheory_famOf L (CL_Model_eqFib L rhop)
                 (CL_Semantics_idxSet L (lv psi) rhop [CL_Term_Term_bvar 1])) ;
       inj := (\(x:CL_Name -> num) (x1:num) (x2:num) (x3:'V list). CL_SetTheory_pt L) ;
       nctors := (\(x:num). 1) ;
       ctorName := (\(x:num) (x1:num). cn) ;
       fields := (\(x:CL_Name -> num) (x1:num) (x2:num). []) ;
       resIdx := (\(x:CL_Name -> num) (x1:num) (x2:num). [CL_Term_Term_bvar 1]) |>
End

Theorem app_const_lfp_tuple[local]:
  CL_SetTheory L ==>
  L.Mem kk (CL_SetTheory_famSpace L w II) ==>
  L.Mem t II ==>
  CL_SetTheory_app L (CL_SetTheory_lfpTuple L w 1 (\_. II) (\_ _. kk) 0) t =
  CL_SetTheory_app L kk t
Proof
  rpt strip_tac >>
  `CL_SetTheory_InTupleSpace L w 1 (\_. II) (\_. kk)` by
    simp [CL_SetTheory_InTupleSpace_def] >>
  `CL_SetTheory_IsClosedTuple L w 1 (\_. II) (\_ _. kk) (\_. kk)` by
    simp [CL_SetTheory_IsClosedTuple_def, CL_SetTheory_TupleLe_refl] >>
  `CL_SetTheory_TupleLe L 1 (\_. II)
     (CL_SetTheory_lfpTuple L w 1 (\_. II) (\_ _. kk)) (\_. kk)` by
    metis_tac [CL_SetTheory_lfpTuple_le] >>
  `CL_SetTheory_TupleLe L 1 (\_. II) (\_. kk)
     (CL_SetTheory_lfpTuple L w 1 (\_. II) (\_ _. kk))` by
    (drule CL_SetTheory_lfpTuple_closed >>
     disch_then (qspecl_then [`w`, `1`, `\_. II`, `\_ _. kk`] mp_tac) >>
     simp [CL_SetTheory_MonoTuple_def, CL_SetTheory_MapsTuple_def,
           CL_SetTheory_TupleLe_refl] >>
     metis_tac []) >>
  drule_then irule CL_SetTheory_Subset_antisymm >>
  fs [CL_SetTheory_TupleLe_def, CL_SetTheory_FamLe_def]
QED

(* Lean: ConLeche.Model.app_eqLfp_carrier  Model_BasisLfp.lean:459 *)
Theorem CL_Model_app_eqLfp_carrier:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(nm:CL_Name) (cn:CL_Name) (lv:(CL_Name -> num) -> num) (psi:CL_Name -> num) (rhop:num -> 'V) (t:'V).
       L.Mem t (CL_Semantics_idxSet L (lv psi) rhop [CL_Term_Term_bvar 1]) ==>
       CL_SetTheory_app L (CL_Model_LfpDatum_carrier L (CL_Model_eqLfp L nm cn lv) psi rhop 0) t =
         CL_Model_eqFib L rhop t)
Proof
  rpt strip_tac >>
  `CL_Model_LfpDatum_idx L (CL_Model_eqLfp L nm cn lv) psi rhop =
    (\_. CL_Semantics_idxSet L (lv psi) rhop [CL_Term_Term_bvar 1])` by
    simp [FUN_EQ_THM, CL_Model_LfpDatum_idx_def, CL_Model_eqLfp_def] >>
  simp [CL_Model_LfpDatum_carrier_def] >>
  simp [CL_Model_eqLfp_def] >>
  `L.Mem (CL_SetTheory_famOf L (CL_Model_eqFib L rhop)
      (CL_Semantics_idxSet L (lv psi) rhop [CL_Term_Term_bvar 1]))
    (CL_SetTheory_famSpace L 0
      (CL_Semantics_idxSet L (lv psi) rhop [CL_Term_Term_bvar 1]))` by
    (irule CL_SetTheory_famOf_mem_famSpace >>
     simp [CL_Model_eqFib_def, CL_SetTheory_strictU_zero,
           CL_SetTheory_truthVal_mem_univZero]) >>
  irule EQ_TRANS >>
  qexists_tac `CL_SetTheory_app L
    (CL_SetTheory_famOf L (CL_Model_eqFib L rhop)
      (CL_Semantics_idxSet L (lv psi) rhop [CL_Term_Term_bvar 1])) t` >>
  conj_tac >- (irule app_const_lfp_tuple >> simp []) >>
  simp [CL_SetTheory_app_famOf]
QED
