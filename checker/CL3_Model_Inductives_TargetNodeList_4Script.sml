Theory CL3_Model_Inductives_TargetNodeList_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Prelude CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Inductives_RecCheck
  CLT_Kernel_Env CLT_SetTheory_Core CLT3_Kernel_Inductives_BlockShape CLT_Semantics_Interp CLT_Verify_Denote
  CL3_Verify_Inductives_PosDeriv_1 CL3_Verify_Inductives_PosDeriv_2 CL3_Verify_Inductives_PosDeriv_3
  CL3_Verify_Inductives_PosNodes_1 CL3_Model_Inductives_BlockRep_1 CL3_Model_Inductives_BlockRep_2
  CL3_Model_Inductives_BlockRep_3 CL3_Model_Inductives_BlockRep_4 CL3_Model_Inductives_BlockRep_5
  CL3_Model_Inductives_TargetRuleData_1 CL3_Model_Inductives_TargetNodeRb_1
  CL3_Model_Inductives_TargetClasses_1 CL3_Model_Inductives_TargetClasses_2
  CL3_Model_Inductives_TargetClasses_3 CL3_Model_Inductives_TargetClasses_4
  CL3_Model_Inductives_TargetClasses_5 CL3_Model_Inductives_TargetClasses_6
  CL3_Model_Inductives_TargetClasses_7 CL3_Model_Inductives_TargetClasses_8 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_Model_Inductives_BlockRecData_1 CL3_Model_Inductives_BlockRecData_2
  CL3_Model_Inductives_BlockRecData_3 CL3_Model_Inductives_BlockRecData_4 CL3_Model_Inductives_BlockRecData_5
  CL3_Model_Inductives_BlockRecData_7 CL3_Model_Inductives_BlockRecData_8 CL3_Model_Inductives_BlockRecData_9
  CL3_Model_Inductives_BlockRecData_10 CL3_Model_Inductives_BlockRecData_11
  CL3_Model_Inductives_BlockRecData_12 CL3_Model_Inductives_BlockRecData_13
  CL3_Model_Inductives_BlockRecData_14 CL3_Model_Inductives_BlockRecData_15
  CL3_Model_Inductives_BlockRecData_16 CL3_Model_Inductives_BlockRecData_17 CL3_Kernel_Inductives_RecCheck_1
  CL3_Verify_Inductives_PosAnn_1 CL3_Verify_Inductives_PosAnn_2 CL3_Verify_Inductives_PosAnn_3
  CL3_Model_Inductives_TargetNodeList_1 CL3_Model_Inductives_TargetNodeList_2
  CL3_Model_Inductives_TargetNodeList_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.nlDd  Model_Inductives_TargetNodeList.lean:79 *)
Definition CL_Model_nlDd_def:
  (CL_Model_nlDd : CL_PosTree list -> num) (ns:CL_PosTree list) =
    FOLDR (\x x1. MAX x x1) 0 (MAP (\(x:CL_PosTree). CL_PosTree_height x) ns) + 2
End

(* Lean: ConLeche.Model.nlDp  Model_Inductives_TargetNodeList.lean:82 *)
Definition CL_Model_nlDp_def:
  (CL_Model_nlDp : CL_PosTree list -> num -> num) (ns:CL_PosTree list) (b:num) =
    if b = 0 then
      0
    else
      CL_Model_nlDd ns - CL_PosTree_height (CL_List_getD ns (b - 1) CL_instInhabitedPosTree)
End

(* Lean: ConLeche.Model.nlRel  Model_Inductives_TargetNodeList.lean:97 *)
Definition CL_Model_nlRel_def:
  (CL_Model_nlRel : 'V CL_SetTheory_ops -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> CL_NestCtx -> 'V CL_Model_BlockData -> CL_BlockShape -> (CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list -> CL_PosTree list -> (CL_Name -> num) -> (num -> 'V) -> 'V list -> CL_Env -> num -> CL_Expr list -> num -> num -> bool)
    (L:'V CL_SetTheory_ops)
    (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (ctx:CL_NestCtx)
    (d:'V CL_Model_BlockData)
    (p:CL_BlockShape)
    (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list)
    (ns:CL_PosTree list)
    (psi:CL_Name -> num)
    (rho:num -> 'V)
    (xs:'V list)
    (envC:CL_Env)
    (FF:num)
    (formerTys:CL_Expr list)
    (c:num)
    (b:num) <=>
    CL_Model_tgtClsG L d acval envC p out psi rho xs c /\
    (IS_SOME (CL_Model_tgtMajor out c).member /\ b = 0 \/
     0 < b /\
     b <= LENGTH ns /\
     CL_Model_NodeMajor FF envC p formerTys ctx (CL_Model_tgtMajor out c)
       (CL_List_getD ns (b - 1) CL_instInhabitedPosTree))
End

(* Lean: ConLeche.Model.NodeFrameTie  Model_Inductives_TargetNodeList.lean:106 *)
Definition CL_Model_NodeFrameTie_def:
  (CL_Model_NodeFrameTie : 'V CL_SetTheory_ops -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> CL_NestCtx -> CL_BlockShape -> (CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list -> CL_PosTree list -> (CL_Name -> num) -> (num -> 'V) -> 'V list -> CL_Env -> num -> CL_Expr list -> bool)
    (L:'V CL_SetTheory_ops)
    (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (ctx:CL_NestCtx)
    (p:CL_BlockShape)
    (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list)
    (ns:CL_PosTree list)
    (psi:CL_Name -> num)
    (rho:num -> 'V)
    (xs:'V list)
    (envC:CL_Env)
    (FF:num)
    (formerTys:CL_Expr list) <=>
    !(c:num).
      c < LENGTH (CL_tgtRs out) ==>
      (!(t:CL_PosTree).
         MEM t ns ==>
         CL_Model_NodeMajor FF envC p formerTys ctx (CL_Model_tgtMajor out c) t ==>
         CL_Semantics_SpineFit L rho (CL_Model_blockRulePdomsAV acval envC p (CL_tgtRs out) psi c) xs ==>
         MAP
           (\(x:CL_Expr).
              CL_Semantics_interp L (CL_Semantics_consList xs rho)
                (CL_Option_getD (CL_Verify_denote acval envC psi (CL_Model_tgtRP p c) x)
                   CL_Term_instInhabitedTerm))
           (CL_Model_tgtMajor out c).ds =
           MAP
             (\(x:CL_Expr).
                CL_Semantics_interp L (CL_Semantics_consList xs rho)
                  (CL_Option_getD (CL_Verify_denote acval envC psi (CL_Model_tgtRP p c) x)
                     CL_Term_instInhabitedTerm))
             (MAP (CL_Model_nodeRb ctx (CL_PosTree_occ t)) (CL_PosTree_key t).ds))
End

(* Lean: ConLeche.Model.le_foldr_max  Model_Inductives_TargetNodeList.lean:123 *)
Theorem CL_Model_le_foldr_max:
  !(l:num list) (x:num). MEM x l ==> x <= FOLDR (\x1 x2. MAX x1 x2) 0 l
Proof
  Induct >> simp [] >> rpt strip_tac >> fs [MAX_DEF] >>
  first_x_assum (qspec_then `x` mp_tac) >> simp [] >> intLib.ARITH_TAC
QED

(* Lean: ConLeche.Model.height_le_nlDd  Model_Inductives_TargetNodeList.lean:131 *)
Theorem CL_Model_height_le_nlDd:
  !(ns:CL_PosTree list) (t:CL_PosTree). MEM t ns ==> CL_PosTree_height t + 2 <= CL_Model_nlDd ns
Proof
  rw [CL_Model_nlDd_def, LE_ADD_RCANCEL] >>
  irule CL_Model_le_foldr_max >> simp [MEM_MAP] >> metis_tac []
QED

(* Lean: ConLeche.Model.nlDp_lt  Model_Inductives_TargetNodeList.lean:135 *)
Theorem CL_Model_nlDp_lt:
  !(ns:CL_PosTree list) (b:num). b < LENGTH ns + 1 ==> CL_Model_nlDp ns b < CL_Model_nlDd ns
Proof
  rw [CL_Model_nlDp_def] >- simp [CL_Model_nlDd_def] >>
  `b - 1 < LENGTH ns` by intLib.ARITH_TAC >>
  `MEM (CL_List_getD ns (b - 1) CL_instInhabitedPosTree) ns` by
    (fs [CL_List_getD_def, oEL_THM, CL_Option_getD_def, MEM_EL] >>
     qexists_tac `b - 1` >> simp []) >>
  drule CL_Model_height_le_nlDd >>
  qspec_then `CL_List_getD ns (b - 1) CL_instInhabitedPosTree`
    assume_tac CL_PosTree_height_pos >>
  intLib.ARITH_TAC
QED
