Theory CL3_Model_Rules_DefEqSoundKit_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_SetTheory_Derive_Pt CLT_Semantics_Interp CLT_SetTheory_Derive_Graphs CL_SetTheory_Derive_Graphs_1
  CLT_SetTheory_Core CL_Semantics_Kit_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.Rules.foldl_app_pt'  Model_Rules_DefEqSoundKit.lean:159 *)
Theorem CL_Model_Rules_foldl_app_pt':
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(rho:num -> 'V) (ass:CL_Term_Term list).
       FOLDL (\(r:'V) (a:CL_Term_Term). CL_SetTheory_app L r (CL_Semantics_interp L rho a))
         (CL_SetTheory_pt L)
         ass =
         CL_SetTheory_pt L)
Proof
  rpt strip_tac >> Induct_on `ass` >>
  simp [CL_SetTheory_app_pt]
QED

(* Lean: ConLeche.Model.Rules.interp_mkAppN_pt  Model_Rules_DefEqSoundKit.lean:165 *)
Theorem CL_Model_Rules_interp_mkAppN_pt:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(rho:num -> 'V) (f:CL_Term_Term).
       CL_Semantics_interp L rho f = CL_SetTheory_pt L ==>
       (!(ass:CL_Term_Term list). CL_Semantics_interp L rho (CL_Term_Term_mkAppN f ass) = CL_SetTheory_pt L))
Proof
  rpt strip_tac >>
  simp [CL_Semantics_interp_mkAppN, CL_Model_Rules_foldl_app_pt']
QED
