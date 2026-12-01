Theory CL3_Model_Inductives_TargetNodeList_5
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Name
  CLT_Kernel_Env CLT_SetTheory_Core CLT_Term_Syntax CLT_Kernel_Expr CLT3_Kernel_Inductives_Positivity
  CLT_Model_Env_EnvModel CLT_Verify_Shift CLT_Verify_Denote_Lemmas CL3_Model_Env_BlockLfp_1
  CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5
  CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Model_Inductives_TargetClass_1 CL3_Model_Inductives_TargetClass_2 CL3_Model_Inductives_TargetNodeTie_1
  CL3_Model_Inductives_TargetNodeTie_2 CL3_Verify_Inductives_PosNodes_1 CL3_Verify_Inductives_PosDeriv_1
  CL3_Verify_Inductives_PosDeriv_2 CL3_Verify_Inductives_PosDeriv_3 CL3_Model_Inductives_TargetNodeList_1
  CL3_Model_Inductives_TargetNodeList_2 CL3_Model_Inductives_TargetNodeList_3
  CL3_Model_Inductives_TargetNodeList_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.lfpSel_mem_blocks  Model_Inductives_TargetNodeList.lean:146 *)
Theorem CL_Model_lfpSel_mem_blocks:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(D0:'V CL_Model_LfpDatum).
          MEM D0 (SND mp) ==> (!(n:CL_Name). MEM (CL_Model_lfpSel L env mp D0 n) (SND mp))))
Proof
  rpt strip_tac >> simp [CL_Model_lfpSel_def] >>
  IF_CASES_TAC >> simp [] >>
  qpat_x_assum `?D. _` (strip_assume_tac o SELECT_RULE) >> simp []
QED

(* Lean: ConLeche.Model.NodeListFacts  Model_Inductives_TargetNodeList.lean:155 *)
Definition CL_Model_NodeListFacts_def:
  CL_Model_NodeListFacts (L:'V CL_SetTheory_ops) (envC:CL_Env)
    (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)
    (ctx:CL_NestCtx)
    (ns:CL_PosTree list) <=>
    (!(t:CL_PosTree).
       MEM t ns ==>
       (!(n:CL_Name).
          MEM n (MAP (\(x:CL_Name # CL_Expr). FST x) (CL_PosTree_grp t)) ==>
          (?(D:'V CL_Model_LfpDatum).
             MEM D (SND mpC) /\ MEM (CL_PosTree_key t).cname D.names /\ MEM n D.names))) /\
    (!(t:CL_PosTree).
       MEM t ns ==>
       (!(n:CL_Name).
          MEM n (MAP (\(x:CL_Name # CL_Expr). FST x) (CL_PosTree_grp t)) ==>
          CL_Model_lpsOf envC (CL_PosTree_key t).cname = CL_Model_lpsOf envC n)) /\
    (!(t:CL_PosTree). MEM t ns ==> CL_Model_NodeHolesRead (FST mpC) envC ctx (CL_PosTree_occ t)) /\
    (!(t:CL_PosTree).
       MEM t ns ==>
       (!(x:CL_Expr).
          MEM x (CL_PosTree_key t).ds ==>
          CL_Expr_WScoped (CL_NestCtx_hiAt ctx (LENGTH (CL_PosTree_occ t))) x)) /\
    (!(t:CL_PosTree).
       MEM t ns ==>
       (!(psi:CL_Name -> num).
          ?(dsa:CL_Term_Term list).
            CL_Verify_DenoteSpine (FST mpC) envC psi (CL_NestCtx_hiAt ctx (LENGTH (CL_PosTree_occ t)))
              (CL_PosTree_key t).ds
              dsa))
End
