Theory CL3_Model_Env_LeafInterp_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Kernel_Name CLT_Semantics_Interp CLT_SetTheory_Core CLT_SetTheory_Derive_Graphs CLT_Verify_Denote
  CLT_SetTheory_Derive_Sigma
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.LeavesAlike  Model_Env_LeafInterp.lean:34 *)
Definition CL_Model_LeavesAlike_def:
  (CL_Model_LeavesAlike : 'V CL_SetTheory_ops -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> bool)
    (L:'V CL_SetTheory_ops)
    (a:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (a':CL_Name -> (CL_Name -> num) -> CL_Term_Term) <=>
    !(n:CL_Name) (psi:CL_Name -> num) (rho:num -> 'V).
      CL_Semantics_interp L rho (a n psi) = CL_Semantics_interp L rho (a' n psi)
End

(* Lean: ConLeche.Model.natLitT_alike  Model_Env_LeafInterp.lean:38 *)
Theorem CL_Model_natLitT_alike:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(z:CL_Term_Term) (z':CL_Term_Term) (s:CL_Term_Term) (s':CL_Term_Term).
       (!(rho:num -> 'V). CL_Semantics_interp L rho z = CL_Semantics_interp L rho z') ==>
       (!(rho:num -> 'V). CL_Semantics_interp L rho s = CL_Semantics_interp L rho s') ==>
       (!(k:num) (rho:num -> 'V).
          CL_Semantics_interp L rho (CL_Verify_natLitT z s k) =
            CL_Semantics_interp L rho (CL_Verify_natLitT z' s' k)))
Proof
  gen_tac >> disch_tac >> rpt gen_tac >> ntac 2 disch_tac >> Induct_on `k` >>
  simp [CL_Verify_natLitT_def, CL_Semantics_interp_def]
QED

(* Lean: ConLeche.Model.charListT_alike  Model_Env_LeafInterp.lean:44 *)
Theorem CL_Model_charListT_alike:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(nl:CL_Term_Term) (nl':CL_Term_Term) (cs:CL_Term_Term) (cs':CL_Term_Term) (on:CL_Term_Term) (on':CL_Term_Term) (z:CL_Term_Term) (z':CL_Term_Term) (s:CL_Term_Term) (s':CL_Term_Term).
       (!(rho:num -> 'V). CL_Semantics_interp L rho nl = CL_Semantics_interp L rho nl') ==>
       (!(rho:num -> 'V). CL_Semantics_interp L rho cs = CL_Semantics_interp L rho cs') ==>
       (!(rho:num -> 'V). CL_Semantics_interp L rho on = CL_Semantics_interp L rho on') ==>
       (!(rho:num -> 'V). CL_Semantics_interp L rho z = CL_Semantics_interp L rho z') ==>
       (!(rho:num -> 'V). CL_Semantics_interp L rho s = CL_Semantics_interp L rho s') ==>
       (!(l:CL_Char list) (rho:num -> 'V).
          CL_Semantics_interp L rho (CL_Verify_charListT nl cs on z s l) =
            CL_Semantics_interp L rho (CL_Verify_charListT nl' cs' on' z' s' l)))
Proof
  gen_tac >> disch_tac >> rpt gen_tac >> ntac 5 disch_tac >> Induct_on `l` >>
  simp [CL_Verify_charListT_def, CL_Semantics_interp_def] >>
  mp_tac (Q.SPECL [`z`, `z'`, `s`, `s'`]
    (UNDISCH (Q.SPEC `L` CL_Model_natLitT_alike))) >>
  simp [] >> disch_tac >> simp []
QED

(* Lean: ConLeche.Model.projNV_alike  Model_Env_LeafInterp.lean:57 *)
Theorem CL_Model_projNV_alike:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(i:num) (e:CL_Term_Term) (e':CL_Term_Term).
       (!(rho:num -> 'V). CL_Semantics_interp L rho e = CL_Semantics_interp L rho e') ==>
       (!(rho:num -> 'V).
          CL_Semantics_interp L rho (CL_Verify_projNV i e) =
            CL_Semantics_interp L rho (CL_Verify_projNV i e')))
Proof
  gen_tac >> disch_tac >> Induct_on `i`
  >- (rpt gen_tac >> disch_tac >> simp [CL_Verify_projNV_def, CL_Semantics_interp_def]) >>
  rpt gen_tac >> disch_tac >> gen_tac >>
  simp [CL_Verify_projNV_def] >>
  first_x_assum match_mp_tac >> simp [CL_Semantics_interp_def]
QED
