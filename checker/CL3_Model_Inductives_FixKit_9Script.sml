Theory CL3_Model_Inductives_FixKit_9
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL_SetTheory_Derive_Pt_1 CLT_Term_Syntax CLT_SetTheory_Derive_Pt CL_Semantics_WellDenoted_1
  CLT_Semantics_Interp CLT_SetTheory_Derive_Univ CLT_Semantics_WellDenoted CLT_SetTheory_Derive_Sigma
  CLT_SetTheory_Core CL3_SetTheory_Derive_Univ_1 CL3_Model_Inductives_StructEntryKit_1
  CL3_Model_Inductives_StructEntryKit_2 CL3_Model_Inductives_StructEntryKit_3
  CL3_Model_Inductives_StructEntryKit_4 CL3_Model_Inductives_StructEntryKit_5
  CL3_Model_Inductives_StructEntryKit_6 CL3_Model_Inductives_StructEntryKit_7
  CL3_Model_Inductives_StructEntryKit_8 CL3_Model_Inductives_StructEntryKit_9 CL3_SetTheory_Derive_Sigma_1
  CL3_SetTheory_Derive_Sigma_2 CL3_Model_Inductives_FixKit_1 CL3_Model_Inductives_FixKit_2
  CL3_Model_Inductives_FixKit_3 CL3_Model_Inductives_FixKit_5 CL3_Model_Inductives_FixKit_6
  CL3_Model_Inductives_FixKit_7 CL3_Model_Inductives_FixKit_8
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.wellDenoted_proj1_pt  Model_Inductives_FixKit.lean:770 *)
Theorem CL_Model_wellDenoted_proj1_pt:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(rho:num -> 'V) (e:CL_Term_Term).
       CL_Semantics_WellDenoted L rho e ==>
       CL_Semantics_interp L rho e = CL_SetTheory_pt L ==>
       CL_Semantics_WellDenoted L rho (CL_Term_Term_snd e))
Proof
  rpt strip_tac >>
  asm_simp_tac std_ss [CL_Semantics_WellDenoted_snd] >>
  qexistsl_tac [`0`, `0`, `CL_SetTheory_unitSet L`, `\x. CL_SetTheory_unitSet L`] >>
  simp [CL_SetTheory_unitSet_mem_univ] >>
  qpat_x_assum `CL_SetTheory L` (fn h =>
    irule (MATCH_MP CL_SetTheory_pt_mem_sigma h) >>
    qexistsl_tac [`CL_SetTheory_pt L`, `CL_SetTheory_pt L`] >>
    simp [MATCH_MP CL_SetTheory_pt_mem_unitSet h])
QED
