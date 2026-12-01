Theory CL3_Verify_Inductives_PosAnn_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL3_Verify_Inductives_PosNodes_1 CL3_Verify_Inductives_PosDeriv_1 CL3_Verify_Inductives_PosDeriv_2
  CL3_Verify_Inductives_PosDeriv_3 CL3_Verify_Inductives_PosAnn_1 CL3_Verify_Inductives_PosAnn_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.PosTree.annF_spec  Verify_Inductives_PosAnn.lean:184 *)
Theorem CL_PosTree_annF_spec:
  !(ts:CL_PosTree list).
    MAP (\(x:CL_PosTree # num). FST x) (CL_PosTree_annF 0 0 ts) = CL_PosTree_forest ts /\
    CL_AnnParOk 0 0 ts (CL_PosTree_annF 0 0 ts) /\
    CL_AnnKidsOk 0 (CL_PosTree_annF 0 0 ts)
Proof
  gen_tac >> simp [CL_PosTree_annF_fst] >>
  qspec_then `CL_PosTree_forestHeight ts` (mp_tac o CONJUNCT2)
    CL_PosTree_ann_spec >>
  disch_then (qspec_then `ts` mp_tac) >>
  simp [] >> disch_then (qspecl_then [`0`, `0`] ACCEPT_TAC)
QED
