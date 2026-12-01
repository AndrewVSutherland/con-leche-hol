Theory CL3_Model_Inductives_ContWalk_7
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Kernel_Name CL_Kernel_Name_1 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3
  CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7
  CL3_Model_Env_BlockLfp_8 CL3_Verify_Inductives_PosDeriv_1 CL3_Verify_Inductives_PosDeriv_2
  CL3_Verify_Inductives_PosDeriv_3 CL3_Model_Inductives_ContWalk_1 CL3_Model_Inductives_ContWalk_2
  CL3_Model_Inductives_ContWalk_3 CL3_Model_Inductives_ContWalk_4 CL3_Model_Inductives_ContWalk_5
  CL3_Model_Inductives_ContWalk_6 indexedLists CLT_Prelude
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem grpHoles_idxOf_mem[local]:
  !xs x. MEM x xs ==>
    CL_List_idxOf x xs < LENGTH xs /\ EL (CL_List_idxOf x xs) xs = x
Proof
  Induct >> simp [CL_List_idxOf_def] >> rpt gen_tac >>
  Cases_on `h = x` >> fs [CL_List_idxOf_def, GSYM ADD1]
QED

(* Lean: ConLeche.Model.grpHoles_member  Model_Inductives_ContWalk.lean:220 *)
Theorem CL_Model_grpHoles_member:
  !(D:'V CL_Model_LfpDatum) (grp:(CL_Name # CL_Expr) list) (hi:num).
    (!(c:CL_Name). MEM c (MAP (\(x:CL_Name # CL_Expr). FST x) grp) <=> MEM c D.names) ==>
    LENGTH D.names = D.k ==>
    (!(mm:num).
       mm < D.k ==>
       (?(i:num) hi'.
          FST (EL i grp) = CL_Model_LfpDatum_member D mm /\
          CL_List_idxOf (CL_Model_LfpDatum_member D mm) (MAP (\(x:CL_Name # CL_Expr). FST x) grp) = i /\
          CL_List_getD (CL_grpHoles hi grp) i CL_instInhabitedExpr = CL_Expr_fvar (hi + i) (SND (EL i grp))))
Proof
  rpt strip_tac >>
  `mm < LENGTH D.names` by fs [] >>
  `MEM (CL_Model_LfpDatum_member D mm) D.names` by
    (simp [CL_Model_LfpDatum_member_def, CL_List_getD_def,
           oEL_THM, CL_Option_getD_def] >> metis_tac [MEM_EL]) >>
  `MEM (CL_Model_LfpDatum_member D mm) (MAP (\x. FST x) grp)` by
    (qpat_x_assum `!c. _ <=> _`
       (qspec_then `CL_Model_LfpDatum_member D mm` mp_tac) >> simp []) >>
  pop_assum (fn mem =>
    let
      val (bound, atIndex) = CONJ_PAIR (MATCH_MP grpHoles_idxOf_mem mem)
      val bound = REWRITE_RULE [LENGTH_MAP] bound
      val mapAt = ISPEC ``\(x:CL_Name # CL_Expr). FST x`` (MATCH_MP EL_MAP bound)
    in
      ASSUME_TAC bound >> ASSUME_TAC (BETA_RULE (REWRITE_RULE [mapAt] atIndex))
    end) >>
  simp [CL_grpHoles_def, CL_List_getD_def, oEL_THM, CL_Option_getD_def,
        pairTheory.UNCURRY]
QED
