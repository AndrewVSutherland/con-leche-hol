Theory CL3_Model_BasisQuot_15
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_SetModel_Ops
  CL_Semantics_Interp_1 CLT_Term_Syntax CLT_Semantics_Interp CLT_SetTheory_Derive_Graphs
  CLT_Semantics_WellDenoted CL_SetModel_Ops_3 CLT_SetTheory_Core CL_Semantics_WellDenoted_1
  CLT_SetTheory_Derive_TypeU CL3_Model_BasisQuot_1 CL3_Model_BasisQuot_2 CL3_Model_BasisQuot_3
  CL3_Model_BasisQuot_4 CL3_Model_BasisQuot_5 CL3_Model_BasisQuot_6 CL3_Model_BasisQuot_7 CL3_Model_BasisQuot_8
  CL3_Model_BasisQuot_9 CL3_Model_BasisQuot_10 CL3_Model_BasisQuot_11 CL3_Model_BasisQuot_12
  CL3_Model_BasisQuot_13 CL3_Model_BasisQuot_14
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.WellDenoted_app_fibre  Model_BasisQuot.lean:1684 *)
Theorem CL_Model_WellDenoted_app_fibre:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(rho:num -> 'V) (f:CL_Term_Term) (a:CL_Term_Term) (SS:'V) (FF:'V -> 'V).
       CL_Semantics_WellDenoted L rho f ==>
       CL_Semantics_WellDenoted L rho a ==>
       L.Mem (CL_Semantics_interp L rho f) (CL_SetModel_piV L SS FF) ==>
       L.Mem (CL_Semantics_interp L rho a) SS ==>
       CL_SetTheory_IsTy L SS ==>
       CL_Semantics_WellDenoted L rho (CL_Term_Term_app f a) /\
       L.Mem (CL_Semantics_interp L rho (CL_Term_Term_app f a)) (FF (CL_Semantics_interp L rho a)))
Proof
  rpt strip_tac >>
  gs [CL_Semantics_WellDenoted_app, CL_Semantics_interp_app] >>
  metis_tac [CL_SetModel_appliesTo_of_mem_piV, CL_SetModel_app_mem_piV]
QED

(* Lean: ConLeche.Model.WellDenoted_pi_of  Model_BasisQuot.lean:1694 *)
Theorem CL_Model_WellDenoted_pi_of:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(rho:num -> 'V) (Aa:CL_Term_Term) (B:CL_Term_Term).
       CL_Semantics_WellDenoted L rho Aa ==>
       CL_SetTheory_IsTy L (CL_Semantics_interp L rho Aa) ==>
       (!(x:'V).
          L.Mem x (CL_Semantics_interp L rho Aa) ==> CL_Semantics_WellDenoted L (CL_Semantics_cons x rho) B) ==>
       (!(x:'V).
          L.Mem x (CL_Semantics_interp L rho Aa) ==>
          CL_SetTheory_IsTy L (CL_Semantics_interp L (CL_Semantics_cons x rho) B)) ==>
       CL_Semantics_WellDenoted L rho (CL_Term_Term_pi Aa B))
Proof
  rpt strip_tac >> gs [CL_Semantics_WellDenoted_pi]
QED

(* Lean: ConLeche.Model.IsTy_interp_pi  Model_BasisQuot.lean:1702 *)
Theorem CL_Model_IsTy_interp_pi:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(rho:num -> 'V) (Aa:CL_Term_Term) (B:CL_Term_Term).
       CL_SetTheory_IsTy L (CL_Semantics_interp L rho (CL_Term_Term_pi Aa B)))
Proof
  rpt strip_tac >> simp [CL_Semantics_interp_pi, CL_SetModel_IsTy_piV]
QED

(* Lean: ConLeche.Model.WellDenoted_lam_piV  Model_BasisQuot.lean:1707 *)
Theorem CL_Model_WellDenoted_lam_piV:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(rho:num -> 'V) (Aa:CL_Term_Term) (bd:CL_Term_Term) (FF:'V -> 'V).
       CL_Semantics_WellDenoted L rho Aa ==>
       CL_SetTheory_IsTy L (CL_Semantics_interp L rho Aa) ==>
       (!(x:'V).
          L.Mem x (CL_Semantics_interp L rho Aa) ==>
          CL_Semantics_WellDenoted L (CL_Semantics_cons x rho) bd /\
          L.Mem (CL_Semantics_interp L (CL_Semantics_cons x rho) bd) (FF x)) ==>
       (!(x:'V). L.Mem x (CL_Semantics_interp L rho Aa) ==> CL_SetTheory_IsTy L (FF x)) ==>
       CL_Semantics_WellDenoted L rho (CL_Term_Term_lam Aa bd) /\
       L.Mem (CL_Semantics_interp L rho (CL_Term_Term_lam Aa bd))
         (CL_SetModel_piV L (CL_Semantics_interp L rho Aa) FF))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> rpt disch_tac >> conj_tac
  >- (simp [CL_Semantics_WellDenoted_lam] >> metis_tac []) >>
  simp [CL_Semantics_interp_lam] >>
  irule CL_SetModel_lamV_mem >> simp [] >> metis_tac []
QED
