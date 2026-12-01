Theory CL3_Semantics_BasisOk_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_SetModel_TupleTower CLT_Term_Const CLT_SetModel_Value CL_SetModel_Ops_3 CLT_SetTheory_Derive_Univ
  CLT_SetTheory_Core CLT_SetModel_Ops CL_SetTheory_Derive_Univ_1 CLT_SetTheory_Derive_TypeU CLT_Term_Syntax
  CLT_Verify_Denote CLT_Semantics_Interp CL_Semantics_WellDenoted_1 CLT_Semantics_WellDenoted
  CL_Semantics_Interp_1 CL_Semantics_BasisOk_1 CL_SetModel_Ops_2 CL3_Term_Const_1 CL3_SetModel_Value_1
  CL3_SetModel_Value_2 CL3_SetModel_Value_3 CL3_SetModel_Value_4 CL3_Semantics_BasisType_1
  CL3_Semantics_BasisOk_1 CL3_Semantics_BasisOk_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem basisok3_sort_proj:
  !L k us Is m. CL_SetTheory L /\
    L.Mem Is (CL_SetModel_tupleSortsSpace L k us) /\ m < k ==>
    L.Mem (CL_SetTheory_Tower_projS L m Is) (CL_SetTheory_univ L (CL_Term_lv us m))
Proof
  rw [CL_SetModel_tupleSortsSpace_def] >>
  drule CL_SetModel_projS_mem_ndTowerSet >>
  disch_then (qspec_then `CL_Term_tupleIdxSort us` mp_tac) >>
  simp [CL_SetModel_tupleIdxSort_ne_zero] >>
  disch_then (qspecl_then [`\m. CL_SetTheory_univ L (CL_Term_lv us m)`, `k`, `0`, `Is`] mp_tac) >>
  simp []
QED

(* Lean: ConLeche.Semantics.famComp_mem_univ  Semantics_BasisOk.lean:446 *)
Theorem CL_Semantics_famComp_mem_univ:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(k:num) (us:num list) (Is:'V).
       L.Mem Is (CL_SetModel_tupleSortsSpace L k us) ==>
       (!(m:num).
          m < k ==>
          L.Mem (CL_SetModel_lfpFamSpace L (CL_Term_lv us k) (CL_SetTheory_Tower_projS L m Is))
            (CL_SetTheory_univ L (CL_Term_tupleFamSort k us))))
Proof
  rpt strip_tac >>
  drule_all basisok3_sort_proj >> strip_tac >>
  `L.Mem (CL_SetModel_lfpFamSpace L (CL_Term_lv us k) (CL_SetTheory_Tower_projS L m Is))
     (CL_SetTheory_univ L (MAX (CL_Term_lv us m) (CL_Term_lv us k + 1)))` by
    (simp [CL_SetModel_lfpFamSpace_def] >>
     drule CL_SetModel_piV_mem_univ >>
     disch_then (qspecl_then [`CL_Term_lv us m`, `CL_Term_lv us k + 1`,
        `CL_SetTheory_Tower_projS L m Is`, `\x. CL_SetTheory_univ L (CL_Term_lv us k)`] mp_tac) >>
     simp [CL_SetTheory_univ_mem_univ]) >>
  `MAX (CL_Term_lv us m) (CL_Term_lv us k + 1) <= CL_Term_tupleFamSort k us` by
    (simp [CL_Term_tupleFamSort_def, MAX_LE] >>
     simp [CL_Term_lv_le_levMax]) >>
  metis_tac [CL_SetTheory_univ_mono, CL_SetTheory_Subset_def]
QED

(* Lean: ConLeche.Semantics.IsTy_tupleSortsSpace  Semantics_BasisOk.lean:462 *)
Theorem CL_Semantics_IsTy_tupleSortsSpace:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==> (!(k:num) (us:num list). CL_SetTheory_IsTy L (CL_SetModel_tupleSortsSpace L k us))
Proof
  rpt strip_tac >>
  irule CL_SetTheory_IsTy_of_mem_univ >> simp [] >>
  qexists_tac `CL_Term_tupleIdxSort us` >>
  simp [CL_SetModel_tupleSortsSpace_def] >>
  irule CL_SetModel_ndTowerSet_mem_univ >>
  simp [CL_SetModel_univ_lv_mem_tupleIdxSort]
QED

(* Lean: ConLeche.Semantics.IsTy_tupleFamsSpace  Semantics_BasisOk.lean:466 *)
Theorem CL_Semantics_IsTy_tupleFamsSpace:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(k:num) (us:num list) (Is:'V).
       L.Mem Is (CL_SetModel_tupleSortsSpace L k us) ==>
       CL_SetTheory_IsTy L (CL_SetModel_tupleFamsSpace L k us Is))
Proof
  rpt strip_tac >>
  irule CL_SetTheory_IsTy_of_mem_univ >> simp [] >>
  qexists_tac `CL_Term_tupleFamSort k us` >>
  simp [CL_SetModel_tupleFamsSpace_def] >>
  irule CL_SetModel_ndTowerSet_mem_univ >> simp [] >>
  metis_tac [CL_Semantics_famComp_mem_univ]
QED

(* Lean: ConLeche.Semantics.tupleFamsAV_facts  Semantics_BasisOk.lean:471 *)
Theorem CL_Semantics_tupleFamsAV_facts:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(k:num) (us:num list) (j:num) (rho:num -> 'V).
       L.Mem (rho j) (CL_SetModel_tupleSortsSpace L k us) ==>
       CL_Semantics_interp L rho (CL_Semantics_tupleFamsAV k us j) =
         CL_SetModel_tupleFamsSpace L k us (rho j) /\
       CL_Semantics_WellDenoted L rho (CL_Semantics_tupleFamsAV k us j))
Proof
  gen_tac >> disch_tac >> rpt gen_tac >> disch_tac >>
  qabbrev_tac `GG = \m. CL_Term_Term_pi (CL_Verify_projNV m (CL_Term_Term_bvar j))
                                    (CL_Term_Term_sort (CL_Term_lv us k))` >>
  qabbrev_tac `FF = \m. CL_SetModel_lfpFamSpace L (CL_Term_lv us k) (CL_SetTheory_Tower_projS L m (rho j))` >>
  `!m. m < k ==> CL_Semantics_interp L rho (GG m) = FF m` by
    simp [Abbr`GG`, Abbr`FF`, CL_Semantics_interp_def, CL_Semantics_projNV_interp, CL_SetModel_lfpFamSpace_def] >>
  `!m. m < k ==> CL_Semantics_WellDenoted L rho (GG m)` by
    (simp [Abbr`GG`, CL_Semantics_WellDenoted_pi, CL_Semantics_WellDenoted_def,
           CL_Semantics_projNV_interp, CL_Semantics_interp_def, CL_SetTheory_IsTy_univ] >>
     rpt strip_tac
     >- (drule CL_Semantics_projNV_wellDenoted_ndTower >>
         disch_then (qspec_then `CL_Term_tupleIdxSort us` mp_tac) >>
         simp [CL_SetModel_tupleIdxSort_ne_zero] >>
         disch_then (qspecl_then [`\i. CL_SetTheory_univ L (CL_Term_lv us i)`, `m`, `k`, `0`, `CL_Term_Term_bvar j`, `rho`] mp_tac) >>
         simp [CL_SetModel_tupleIdxSort_ne_zero, CL_Semantics_interp_def, CL_Semantics_WellDenoted_def,
               CL_SetModel_univ_lv_mem_tupleIdxSort, GSYM CL_SetModel_tupleSortsSpace_def])
     >- metis_tac [basisok3_sort_proj, CL_SetTheory_IsTy_of_mem_univ]) >>
  `!m. m < k ==> L.Mem (FF m) (CL_SetTheory_univ L (CL_Term_tupleFamSort k us))` by
    (simp [Abbr`FF`] >> metis_tac [CL_Semantics_famComp_mem_univ]) >>
  simp [CL_Semantics_tupleFamsAV_def, CL_SetModel_tupleFamsSpace_def] >>
  qpat_x_assum `Abbrev (GG = _)` (fn th => PURE_REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  qpat_x_assum `Abbrev (FF = _)` (fn th => PURE_REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  conj_tac
  >- (drule CL_Semantics_ndTowerAV_interp >>
      disch_then (qspecl_then [`CL_Term_tupleFamSort k us`, `FF`, `GG`, `rho`, `k`, `0`, `0`, `rho`] mp_tac) >>
      simp [CL_Semantics_shiftE_zero_zero])
  >- (drule CL_Semantics_ndTowerAV_wellDenoted >>
      disch_then (qspecl_then [`CL_Term_tupleFamSort k us`, `FF`, `GG`, `rho`, `k`, `0`, `0`, `rho`] mp_tac) >>
      simp [CL_Semantics_shiftE_zero_zero])
QED

(* Lean: ConLeche.Semantics.bval_mem_lfpTuple  Semantics_BasisOk.lean:501 *)
Theorem CL_Semantics_bval_mem_lfpTuple:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(k:num) (us:num list) (rho:num -> 'V).
       L.Mem (CL_SetModel_bval L (CL_Term_BConst_lfpTuple k) us)
         (CL_Semantics_interp L rho (CL_Semantics_BConst_typeAV (CL_Term_BConst_lfpTuple k) us)))
Proof
  rpt strip_tac >>
  simp [CL_SetModel_bval_def, CL_Semantics_BConst_typeAV_def, CL_Semantics_interp_def,
        CL_Semantics_tupleSortsAV_facts] >>
  `!Is. L.Mem Is (CL_SetModel_tupleSortsSpace L k us) ==>
         CL_Semantics_interp L (CL_Semantics_cons Is rho) (CL_Semantics_tupleFamsAV k us 0) =
         CL_SetModel_tupleFamsSpace L k us Is` by
    (rw [] >> drule CL_Semantics_tupleFamsAV_facts >>
     disch_then (qspecl_then [`k`, `us`, `0`, `CL_Semantics_cons Is rho`] mp_tac) >>
     simp [CL_Semantics_cons_def]) >>
  `!Is x. L.Mem Is (CL_SetModel_tupleSortsSpace L k us) ==>
         CL_Semantics_interp L (CL_Semantics_cons x (CL_Semantics_cons Is rho)) (CL_Semantics_tupleFamsAV k us 1) =
         CL_SetModel_tupleFamsSpace L k us Is` by
    (rw [] >>
     `CL_Semantics_cons x (CL_Semantics_cons Is rho) 1 = Is` by
       (PURE_REWRITE_TAC [ONE, CL_Semantics_cons_def] >> simp []) >>
     drule CL_Semantics_tupleFamsAV_facts >>
     disch_then (qspecl_then [`k`, `us`, `1`, `CL_Semantics_cons x (CL_Semantics_cons Is rho)`] mp_tac) >>
     simp []) >>
  `CL_SetModel_piV L (CL_SetModel_tupleSortsSpace L k us)
    (\Is. CL_SetModel_piV L
      (CL_SetModel_piV L
        (CL_Semantics_interp L (CL_Semantics_cons Is rho) (CL_Semantics_tupleFamsAV k us 0))
        (\x. CL_Semantics_interp L (CL_Semantics_cons x (CL_Semantics_cons Is rho)) (CL_Semantics_tupleFamsAV k us 1)))
      (\x. CL_Semantics_interp L (CL_Semantics_cons x (CL_Semantics_cons Is rho)) (CL_Semantics_tupleFamsAV k us 1))) =
   CL_SetModel_piV L (CL_SetModel_tupleSortsSpace L k us)
    (\Is. CL_SetModel_piV L
      (CL_SetModel_piV L (CL_SetModel_tupleFamsSpace L k us Is) (\x. CL_SetModel_tupleFamsSpace L k us Is))
      (\x. CL_SetModel_tupleFamsSpace L k us Is))` by
    (irule CL_SetModel_piV_congr >> simp []) >>
  simp [CL_SetModel_lfpTupleV_mem]
QED

(* Lean: ConLeche.Semantics.bval_mem_type  Semantics_BasisOk.lean:527 *)
Theorem CL_Semantics_bval_mem_type:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(c:CL_Term_BConst) (us:num list) (rho:num -> 'V).
       L.Mem (CL_SetModel_bval L c us) (CL_Semantics_interp L rho (CL_Semantics_BConst_typeAV c us)))
Proof
  rpt gen_tac >> disch_tac >> Cases >>
  simp [
    CL_Semantics_bval_mem_nat, 
    CL_Semantics_bval_mem_natZero, 
    CL_Semantics_bval_mem_natSucc, 
    CL_Semantics_bval_mem_natRec, 
    CL_Semantics_bval_mem_punit, 
    CL_Semantics_bval_mem_punitUnit, 
    CL_Semantics_bval_mem_empty, 
    CL_Semantics_bval_mem_emptyRec, 
    CL_Semantics_bval_mem_psigma, 
    CL_Semantics_bval_mem_psigmaMk, 
    CL_Semantics_bval_mem_quot, 
    CL_Semantics_bval_mem_quotMk, 
    CL_Semantics_bval_mem_quotLift, 
    CL_Semantics_bval_mem_quotInd, 
    CL_Semantics_bval_mem_quotSound, 
    CL_Semantics_bval_mem_propext, 
    CL_Semantics_bval_mem_choice, 
    CL_Semantics_bval_mem_lfpFam, 
    CL_Semantics_bval_mem_lfpTuple]
QED
