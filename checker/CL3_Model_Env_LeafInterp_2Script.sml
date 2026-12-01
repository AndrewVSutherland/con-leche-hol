Theory CL3_Model_Env_LeafInterp_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Kernel_Basis_Names CLT_Term_Syntax CLT_Verify_Denote CLT_Kernel_Expr CLT_Kernel_Name CLT_Semantics_Interp
  CLT_Kernel_ExprOps CLT_SetTheory_Derive_Graphs CL_Verify_Denote_1 CLT_Kernel_CoreDefs CLT_Kernel_Level
  CLT_SetModel_Ops CLT_SetTheory_Core CLT_Verify_Level CL3_Model_Env_LeafInterp_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.denote_leavesAlike  Model_Env_LeafInterp.lean:62 *)
Theorem CL_Model_denote_leavesAlike:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(a:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (a':CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_LeavesAlike L a a' ==>
       (!(env:CL_Env) (phi:CL_Name -> num) (d:num) (e:CL_Expr) (t:CL_Term_Term).
          CL_Verify_denote a env phi d e = SOME t ==>
          (?(t':CL_Term_Term).
             CL_Verify_denote a' env phi d e = SOME t' /\
             (!(rho:num -> 'V). CL_Semantics_interp L rho t = CL_Semantics_interp L rho t'))))
Proof
  gen_tac >> disch_tac >> rpt gen_tac >> disch_tac >> ntac 4 gen_tac >>
  pop_assum mp_tac >>
  map_every qid_spec_tac [`e`, `d`, `phi`, `env`, `a`] >>
  recInduct CL_Verify_denote_ind >> rpt conj_tac >> rpt strip_tac >>
  qpat_x_assum `CL_Verify_denote _ _ _ _ _ = SOME t` mp_tac >>
  simp [Once CL_Verify_denote_def, AllCaseEqs()] >> strip_tac >> gvs [] >>
  simp [Once CL_Verify_denote_def] >>
  fs [CL_Model_LeavesAlike_def, CL_Semantics_interp_def] >> rpt gen_tac >>
  FIRST [irule CL_Model_projNV_alike >> simp [],
         irule CL_Model_natLitT_alike >> simp [],
         AP_TERM_TAC >> irule CL_Model_charListT_alike >>
         simp [CL_Semantics_interp_def]]
QED
