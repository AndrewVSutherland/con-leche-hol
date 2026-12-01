Theory CL3_Model_Inductives_TargetNodeDyn_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Kernel_Expr CLT_Kernel_Name CLT_SetTheory_Derive_LfpTuple CLT_Semantics_Sat CLT_SetTheory_Core
  CLT_SetTheory_Derive_LfpFam CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3
  CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7
  CL3_Model_Env_BlockLfp_8 CL3_Model_Inductives_TargetNodeList_1 CL3_Model_Inductives_TargetNodeList_2
  CL3_Model_Inductives_TargetNodeList_3 CL3_Model_Inductives_TargetNodeList_4
  CL3_Model_Inductives_TargetNodeList_5 CL3_Model_Inductives_TargetNodeList_6
  CL3_Model_Inductives_TargetNodeList_8 CL3_Model_Inductives_TargetNodeList_9 CL3_Model_Inductives_ContWalk_1
  CL3_Model_Inductives_ContWalk_2 CL3_Model_Inductives_ContWalk_3 CL3_Model_Inductives_ContWalk_4
  CL3_Model_Inductives_ContWalk_5 CL3_Model_Inductives_ContWalk_6 CL3_Model_Inductives_ContWalk_7
  CL3_Model_Inductives_ContWalk_8 CL3_Model_Inductives_ContWalk_9 CL3_Model_Inductives_ContWalk_10
  CL3_Model_Inductives_ContWalk_11 CL3_Model_Inductives_ContWalk_12 CL3_Model_Inductives_ContWalk_13
  CL3_Model_Inductives_ContWalk_14 CL3_SetTheory_Derive_LfpTuple_1 CL3_SetTheory_Derive_LfpTuple_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.trans_of_frameConcl  Model_Inductives_TargetNodeDyn.lean:48 *)
Theorem CL_Model_trans_of_frameConcl:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (D:'V CL_Model_LfpDatum) (psi:CL_Name -> num).
       CL_Model_LfpClause L acval D ==>
       D.N = D.k ==>
       (!(grp:(CL_Name # CL_Expr) list).
          (!(c:num). c < D.k ==> CL_Model_InGrp D grp c) ==>
          (!(rhos:num -> 'V) (rhot:num -> 'V).
             (!(g:num).
                CL_Model_InGrp D grp g ==>
                (!(t:'V) (j:num) (fs:'V list).
                   CL_Model_LfpDatum_HFits L D psi rhos (CL_Model_grpTuple L D psi grp rhos rhot) t g j fs ==>
                   CL_Model_LfpDatum_HFits L D psi rhot (CL_Model_LfpDatum_carrier L D psi rhot) t g j fs)) ==>
             CL_Semantics_Sat L (REVERSE (D.params psi)) rhos ==>
             (!(c:num).
                c < D.N ==> CL_Model_LfpDatum_idx L D psi rhos c = CL_Model_LfpDatum_idx L D psi rhot c) ==>
             (!(Y:num -> 'V).
                CL_SetTheory_InTupleSpace L (D.w psi) D.N (CL_Model_LfpDatum_idx L D psi rhot) Y ==>
                CL_SetTheory_TupleLe L D.N (CL_Model_LfpDatum_idx L D psi rhot) Y
                  (CL_Model_LfpDatum_carrier L D psi rhot) ==>
                (!(t:'V) (c:num) (j:num) (fs:'V list).
                   c < D.N ==>
                   CL_Model_LfpDatum_HFits L D psi rhos Y t c j fs ==>
                   CL_Model_LfpDatum_HFits L D psi rhot (CL_Model_LfpDatum_carrier L D psi rhot) t c j fs)))))
Proof
  rpt strip_tac >>
  ‘CL_SetTheory_InTupleSpace L (D.w psi) D.N (CL_Model_LfpDatum_idx L D psi rhos)
     (CL_Model_LfpDatum_carrier L D psi rhot)’ by (
    drule CL_SetTheory_lfpTuple_mem >>
    simp [CL_SetTheory_InTupleSpace_def, CL_Model_LfpDatum_carrier_def]) >>
  ‘CL_SetTheory_InTupleSpace L (D.w psi) D.N (CL_Model_LfpDatum_idx L D psi rhos) Y’ by
    gvs [CL_SetTheory_InTupleSpace_def] >>
  ‘CL_SetTheory_TupleLe L D.N (CL_Model_LfpDatum_idx L D psi rhos) Y
     (CL_Model_LfpDatum_carrier L D psi rhot)’ by gvs [CL_SetTheory_TupleLe_def] >>
  ‘CL_Model_LfpDatum_HFits L D psi rhos (CL_Model_LfpDatum_carrier L D psi rhot) t c j fs’ by
    metis_tac [CL_Model_LfpClause_fitsMono] >>
  first_x_assum irule >> gvs [] >>
  qspecl_then [‘L’] mp_tac CL_Model_LfpDatum_hfits_congr_members >> simp [] >>
  disch_then (fn th => irule (iffLR th)) >>
  first_assum (irule_at Any) >> simp [CL_Model_grpTuple_def]
QED
