Theory CL3_Model_Inductives_GenClsData_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CL_Model_Rules_RedSoundKit_3 CLT_Model_Env_Laws CLT_Semantics_Interp CLT_Term_Subst CLT_SetTheory_Core
  CLT_Verify_Denote_VClosed CL_Semantics_Kit_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.teleFit_peel'  Model_Inductives_GenClsData.lean:95 *)
Theorem CL_Model_teleFit_peel':
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(ws:CL_Term_Term list) (TT:CL_Term_Term) (CC:CL_Term_Term) (sigma:num -> 'V) (fs:'V list) (X:'V).
       CL_Term_Term_peelPis TT ws = SOME CC ==>
       CL_Model_Rules_PiChain (LENGTH ws + LENGTH fs) TT ==>
       CL_Model_TeleFit L sigma TT (MAP (CL_Semantics_interp L sigma) ws ++ fs) X ==>
       CL_Model_TeleFit L sigma CC fs X)
Proof
  rpt gen_tac >> strip_tac >> Induct_on `ws`
  >- simp [CL_Term_Term_peelPis_def] >>
  simp [ADD_CLAUSES] >> rpt gen_tac >> rpt disch_tac >>
  `?A B. TT = CL_Term_Term_pi A B /\
         CL_Model_Rules_PiChain (LENGTH ws + LENGTH fs) B` by
    (irule CL_Model_Rules_piChain_succ_inv >> simp [GSYM ADD1]) >>
  gvs [CL_Term_Term_peelPis_def] >>
  qpat_x_assum `CL_Model_TeleFit _ _ _ (_ :: _) _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [Once CL_Model_TeleFit_cases]) >>
  first_x_assum irule >>
  qexists_tac `CL_Term_Term_inst B h 0` >>
  simp [CL_Model_Rules_PiChain_inst] >>
  irule CL_Model_Rules_teleFit_inst0_of >> simp []
QED

(* Lean: ConLeche.Model.teleFit_congr_frame'  Model_Inductives_GenClsData.lean:116 *)
Theorem CL_Model_teleFit_congr_frame':
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(vals:'V list) (TT:CL_Term_Term) (n:num) (rho:num -> 'V) (rho':num -> 'V) (X:'V).
       CL_Term_Term_bvarsBelow n TT ==>
       (!(k:num). k < n ==> rho k = rho' k) ==>
       CL_Model_TeleFit L rho TT vals X ==>
       (?(X':'V). CL_Model_TeleFit L rho' TT vals X'))
Proof
  rpt gen_tac >> strip_tac >> Induct_on `vals`
  >- metis_tac [CL_Model_TeleFit_nil] >>
  rpt gen_tac >> rpt disch_tac >>
  qpat_x_assum `CL_Model_TeleFit _ _ _ (_ :: _) _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [Once CL_Model_TeleFit_cases]) >>
  gvs [CL_Term_Term_bvarsBelow_def] >>
  `!k. k < n + 1 ==> CL_Semantics_cons h rho k = CL_Semantics_cons h rho' k` by
    (Cases >> simp [CL_Semantics_cons_def, GSYM ADD1]) >>
  `?Y. CL_Model_TeleFit L (CL_Semantics_cons h rho') B vals Y` by
    (first_x_assum irule >> metis_tac []) >>
  `CL_Semantics_interp L rho A = CL_Semantics_interp L rho' A` by
    (irule CL_Semantics_interp_congr_below >> metis_tac []) >>
  qexists_tac `Y` >> irule CL_Model_TeleFit_cons >> fs []
QED
