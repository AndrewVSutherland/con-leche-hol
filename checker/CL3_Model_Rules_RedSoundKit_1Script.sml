Theory CL3_Model_Rules_RedSoundKit_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CL_Semantics_Kit_1 CLT_Semantics_Interp CL_Semantics_WellDenoted_1 CLT_Semantics_WellDenoted
  CLT_Model_Env_Laws CLT_Term_Subst CL_Model_Rules_RedSoundKit_2 CLT_SetTheory_Core CLT_Model_Currency
  CLT_SetTheory_Derive_TypeU
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.Rules.teleFitPA_rest_isTy  Model_Rules_RedSoundKit.lean:846 *)
Theorem CL_Model_Rules_teleFitPA_rest_isTy:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(rho:num -> 'V) (TT:CL_Term_Term) (vs:CL_Term_Term list) (rest:CL_Term_Term).
       CL_Model_TeleFitPA L rho TT vs rest ==>
       CL_Model_WellDenotedTy L rho TT ==>
       (!(x:CL_Term_Term). MEM x vs ==> CL_Semantics_WellDenoted L rho x) ==>
       CL_SetTheory_IsTy L (CL_Semantics_interp L rho rest))
Proof
  rpt gen_tac >> strip_tac >> gen_tac >>
  ho_match_mp_tac CL_Model_TeleFitPA_ind >>
  conj_tac
  >- simp [CL_Model_WellDenotedTy_def] >>
  rw [] >>
  first_x_assum irule >>
  fs [CL_Model_WellDenotedTy_def] >>
  `CL_Semantics_WellDenoted L rho a` by metis_tac [] >>
  simp [CL_Semantics_WellDenoted_inst0, CL_Semantics_interp_inst0] >>
  metis_tac [CL_Semantics_WellDenoted_pi_body, CL_Semantics_WellDenoted_pi_fib]
QED
