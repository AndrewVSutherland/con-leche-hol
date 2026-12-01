Theory CL3_Model_Env_BlockLfpMono_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Kernel_Name CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_LfpTuple CLT_Semantics_Sat
  CLT_SetTheory_Core CLT_SetTheory_Derive_LfpFam CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2
  CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6
  CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_SetTheory_Derive_LfpTuple_1
  CL3_SetTheory_Derive_LfpTuple_2 CL3_SetModel_HoleClose_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.LfpClause.carrier_le_on_group'  Model_Env_BlockLfpMono.lean:46 *)
Theorem CL_Model_LfpClause_carrier_le_on_group':
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (D:'V CL_Model_LfpDatum).
       CL_Model_LfpClause L acval D ==>
       (!(psi:CL_Name -> num) (rhop:num -> 'V) (rhop':num -> 'V).
          CL_Semantics_Sat L (REVERSE (D.params psi)) rhop ==>
          CL_Semantics_Sat L (REVERSE (D.params psi)) rhop' ==>
          (!(G:num -> bool).
             (!(g:num).
                g < D.N ==>
                G g ==>
                CL_Model_LfpDatum_idx L D psi rhop g = CL_Model_LfpDatum_idx L D psi rhop' g) ==>
             (!(g:num).
                g < D.N ==>
                G g ==>
                (!(t:'V).
                   L.Mem t (CL_Model_LfpDatum_idx L D psi rhop g) ==>
                   (!(j:num) (fs:'V list).
                      CL_Model_LfpDatum_HFits L D psi rhop
                        (\(x:num).
                           if G x then
                             CL_Model_LfpDatum_carrier L D psi rhop' x
                           else
                             CL_Model_LfpDatum_carrier L D psi rhop x)
                        t
                        g
                        j
                        fs ==>
                      CL_Model_LfpDatum_HFits L D psi rhop' (CL_Model_LfpDatum_carrier L D psi rhop') t g j
                        fs))) ==>
             (!(g:num).
                g < D.N ==>
                G g ==>
                CL_SetTheory_FamLe L (CL_Model_LfpDatum_idx L D psi rhop g)
                  (CL_Model_LfpDatum_carrier L D psi rhop g)
                  (CL_Model_LfpDatum_carrier L D psi rhop' g)))))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  rpt gen_tac >> strip_tac >> strip_tac >> gen_tac >>
  strip_tac >> strip_tac >>
  qabbrev_tac `bb = \x. if G x then CL_Model_LfpDatum_carrier L D psi rhop' x
                             else CL_Model_LfpDatum_carrier L D psi rhop x` >>
  `!r. CL_SetTheory_InTupleSpace L (D.w psi) D.N (CL_Model_LfpDatum_idx L D psi r)
               (CL_Model_LfpDatum_carrier L D psi r)` by
    simp [CL_Model_LfpDatum_carrier_def, CL_SetTheory_lfpTuple_mem] >>
  `CL_SetTheory_InTupleSpace L (D.w psi) D.N (CL_Model_LfpDatum_idx L D psi rhop) bb` by
    (qpat_x_assum `!r. CL_SetTheory_InTupleSpace L _ _ _ _` mp_tac >>
     simp [CL_SetTheory_InTupleSpace_def] >> strip_tac >> rpt strip_tac >>
     Cases_on `G m` >> simp [Abbr`bb`]) >>
  `CL_SetTheory_MapsTuple L (D.w psi) D.N (CL_Model_LfpDatum_idx L D psi rhop) (D.Phi psi rhop)` by
    (qpat_x_assum `CL_Model_LfpClause L acval D` mp_tac >>
     simp [CL_Model_LfpClause_def] >> metis_tac []) >>
  qspecl_then [`L`] mp_tac CL_SetTheory_lfpTuple_le_on >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`D.w psi`, `D.N`, `CL_Model_LfpDatum_idx L D psi rhop`, `D.Phi psi rhop`] mp_tac) >>
  impl_tac >- metis_tac [CL_Model_LfpClause_closed] >>
  impl_tac >- metis_tac [CL_Model_LfpClause_mono] >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`G`, `bb`] mp_tac) >> simp [GSYM CL_Model_LfpDatum_carrier_def] >>
  impl_tac >-
   (`(\x. if G x then bb x else CL_Model_LfpDatum_carrier L D psi rhop x) = bb` by
      (rw [FUN_EQ_THM, Abbr`bb`] >> simp []) >>
    asm_rewrite_tac [] >>
    rw [CL_SetTheory_FamLe_def, CL_SetTheory_Subset_def] >>
    `CL_Model_LfpDatum_idx L D psi rhop g = CL_Model_LfpDatum_idx L D psi rhop' g` by metis_tac [] >>
    `L.Mem i (CL_Model_LfpDatum_idx L D psi rhop' g)` by metis_tac [] >>
    `?j fs. CL_Model_LfpDatum_HFits L D psi rhop bb i g j fs /\ z = D.inj psi g j fs` by
      metis_tac [CL_Model_LfpClause_fibre_holes] >>
    `CL_Model_LfpDatum_HFits L D psi rhop' (CL_Model_LfpDatum_carrier L D psi rhop') i g j fs` by
      (qunabbrev_tac `bb` >> metis_tac []) >>
    `D.Phi psi rhop' (CL_Model_LfpDatum_carrier L D psi rhop') g =
       CL_Model_LfpDatum_carrier L D psi rhop' g` by metis_tac [CL_Model_LfpClause_carrier_eq] >>
    simp [Abbr`bb`] >>
    metis_tac [CL_Model_LfpClause_fibre_holes]) >>
  simp [Abbr`bb`]
QED
