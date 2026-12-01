Theory CL3_Model_Inductives_TargetRuleData_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Prelude CLT_Kernel_Expr
  CLT3_Kernel_Inductives_RecCheck CLT_Kernel_Env CLT3_Kernel_Env CLT3_Kernel_Inductives_BlockShape
  CLT_Kernel_CoreDefs CL3_Kernel_Inductives_Positivity_1 CL3_Kernel_Inductives_RecCheck_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.tgtMajor  Model_Inductives_TargetRuleData.lean:36 *)
Definition CL_Model_tgtMajor_def:
  (CL_Model_tgtMajor : (CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list -> num -> CL_TargetMajor)
    (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list)
    (j:num) =
    FST (SND (CL_List_getD out j (CL_instInhabitedConstantVal, (CL_instInhabitedTargetMajor, []))))
End

(* Lean: ConLeche.Model.tgtRP  Model_Inductives_TargetRuleData.lean:39 *)
Definition CL_Model_tgtRP_def:
  (CL_Model_tgtRP : CL_BlockShape -> num -> num) (p:CL_BlockShape) (j:num) =
    (CL_List_getD p.recs j CL_instInhabitedRecShape).rP
End

(* Lean: ConLeche.Model.tgtCtorOf  Model_Inductives_TargetRuleData.lean:41 *)
Definition CL_Model_tgtCtorOf_def:
  (CL_Model_tgtCtorOf : (CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list -> num -> num -> CL_ConstantVal # num)
    (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list)
    (j:num)
    (i:num) =
    CL_List_getD (CL_Model_tgtMajor out j).ctors i (CL_instInhabitedConstantVal, 0)
End

(* Lean: ConLeche.Model.tgtRhsOf  Model_Inductives_TargetRuleData.lean:43 *)
Definition CL_Model_tgtRhsOf_def:
  (CL_Model_tgtRhsOf : (CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list -> num -> num -> CL_Expr)
    (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list)
    (j:num)
    (i:num) =
    CL_List_getD
      (SND (SND (CL_List_getD out j (CL_instInhabitedConstantVal, (CL_instInhabitedTargetMajor, [])))))
      i
      CL_instInhabitedExpr
End

(* Lean: ConLeche.Model.tgtB  Model_Inductives_TargetRuleData.lean:45 *)
Definition CL_Model_tgtB_def:
  (CL_Model_tgtB : CL_BlockShape -> (CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list -> num -> num -> num)
    (p:CL_BlockShape)
    (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list)
    (j:num)
    (i:num) =
    CL_Model_tgtRP p j + SND (CL_Model_tgtCtorOf out j i)
End

(* Lean: ConLeche.Model.tgtCrest  Model_Inductives_TargetRuleData.lean:48 *)
Definition CL_Model_tgtCrest_def:
  (CL_Model_tgtCrest : (CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list -> num -> num -> CL_Expr)
    (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list)
    (j:num)
    (i:num) =
    CL_Option_getD
      (CL_instPisWith (CL_Model_tgtMajor out j).ds
         (CL_targetCtorAt (CL_Model_tgtMajor out j) (FST (CL_Model_tgtCtorOf out j i))))
      CL_instInhabitedExpr
End

(* Lean: ConLeche.Model.tgtFieldFvs  Model_Inductives_TargetRuleData.lean:55 *)
Definition CL_Model_tgtFieldFvs_def:
  (CL_Model_tgtFieldFvs : CL_BlockShape -> (CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list -> num -> num -> CL_Expr list)
    (p:CL_BlockShape)
    (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list)
    (j:num)
    (i:num) =
    CL_Option_getD
      (OPTION_MAP (\(x:CL_Expr list # CL_Expr). FST x)
         (CL_openPisAtFvars (SND (CL_Model_tgtCtorOf out j i)) (CL_Model_tgtCrest out j i)
            (CL_Model_tgtRP p j)))
      []
End

(* Lean: ConLeche.Model.tgtCbody  Model_Inductives_TargetRuleData.lean:58 *)
Definition CL_Model_tgtCbody_def:
  (CL_Model_tgtCbody : CL_BlockShape -> (CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list -> num -> num -> CL_Expr)
    (p:CL_BlockShape)
    (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list)
    (j:num)
    (i:num) =
    CL_Option_getD
      (OPTION_MAP (\(x:CL_Expr list # CL_Expr). SND x)
         (CL_openPisAtFvars (SND (CL_Model_tgtCtorOf out j i)) (CL_Model_tgtCrest out j i)
            (CL_Model_tgtRP p j)))
      CL_instInhabitedExpr
End

Theorem tgtCtorOf_oEL_MAP[local]:
  !j f xs. oEL j (MAP f xs) = OPTION_MAP f (oEL j xs)
Proof
  rw [oEL_THM, EL_MAP]
QED

(* Lean: ConLeche.Model.tgtCtorOf_at  Model_Inductives_TargetRuleData.lean:82 *)
Theorem CL_Model_tgtCtorOf_at:
  !(out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (j:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
    oEL j (CL_tgtRs out) = SOME r ==>
    (!(i:num) (ctor:CL_ConstantVal # num).
       oEL i (SND (SND (SND r))) = SOME ctor ==> CL_Model_tgtCtorOf out j i = ctor)
Proof
  rpt gen_tac >>
  simp [CL_tgtRs_def, tgtCtorOf_oEL_MAP] >>
  Cases_on `oEL j out` >> simp [] >> rpt strip_tac >>
  gvs [CL_Model_tgtCtorOf_def, CL_Model_tgtMajor_def,
       CL_List_getD_def, CL_Option_getD_def]
QED
