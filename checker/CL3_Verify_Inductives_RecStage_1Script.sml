Theory CL3_Verify_Inductives_RecStage_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT3_Kernel_Inductives_BlockShape CLT3_Kernel_FEnv CLT3_Kernel_Error CLT_Kernel_Expr CLT3_Kernel_Env
  CLT_Kernel_ExprOps CLT_Kernel_CoreDefs CLT_Kernel_Level CLT_Kernel_Name CL_Kernel_ExprOps_1
  CLT3_Kernel_Inductives_StructParts CLT3_Kernel_Inductives_BlockRec CL3_Verify_CheckerF_1
  CL3_Verify_CheckerF_2 CL3_Verify_CheckerF_3 CL3_Kernel_Inductives_RecCheck_1
  CL3_Kernel_Inductives_BlockInstall_1 CL3_Kernel_TypeChecker_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.consBlockRecsBareF_mkFEnv  Verify_Inductives_RecStage.lean:37 *)
Theorem CL_consBlockRecsBareF_mkFEnv:
  !(p:CL_BlockShape) (m:num) (cvRas:(CL_ConstantVal # num) list) (env:CL_Env).
    CL_consBlockRecsBareF p m cvRas (CL_mkFEnv env) = CL_mkFEnv (CL_consBlockRecsBare p m cvRas env)
Proof
  gen_tac >> Induct_on `cvRas` >-
    simp [CL_consBlockRecsBareF_def, CL_consBlockRecsBare_def] >>
  Cases_on `h` >>
  simp [CL_consBlockRecsBareF_def, CL_consBlockRecsBare_def, CL_push_mkFEnv]
QED

(* Lean: ConLeche.RuleOutOk  Verify_Inductives_RecStage.lean:48 *)
Definition CL_RuleOutOk_def:
  CL_RuleOutOk (mode:CL_CheckMode) (FF:num) (envR:CL_Env) (cvR:CL_ConstantVal) (out:CL_Expr) <=>
    CL_Expr_looseBVarsBounded 0 out /\
    ~CL_Expr_hasFvar out /\
    CL_Expr_allLevelParamsDefined cvR.levelParams out /\
    CL_Expr_constsResolve envR out /\
    (?(tyR:CL_Expr). CL_inferTypeCore mode F envR FF 0 out = CL_Except_ok tyR)
End

(* Lean: ConLeche.recAuxGot  Verify_Inductives_RecStage.lean:66 *)
Definition CL_recAuxGot_def:
  (CL_recAuxGot : CL_BlockShape -> CL_Name list) (p:CL_BlockShape) =
    MAP (\(x:CL_RecShape). x.cvR.name) (FILTER (\(rc:CL_RecShape). ~(rc.tgt < CL_BlockShape_k p)) p.recs)
End

(* Lean: ConLeche.recAuxWant  Verify_Inductives_RecStage.lean:70 *)
Definition CL_recAuxWant_def:
  (CL_recAuxWant : CL_BlockShape -> CL_Name list) (p:CL_BlockShape) =
    MAP
      (\(i:num).
         CL_Name_str (CL_Option_getD (CL_List_headQ (CL_BlockShape_memberNames p)) CL_Name_anonymous)
           (I (CL_Str "rec_") ++ CL_Nat_repr (i + 1)))
      (COUNT_LIST (LENGTH (FILTER (\(rc:CL_RecShape). ~(rc.tgt < CL_BlockShape_k p)) p.recs)))
End

(* Lean: ConLeche.RecPinsF  Verify_Inductives_RecStage.lean:76 *)
Definition CL_RecPinsF_def:
  CL_RecPinsF (p:CL_BlockShape) <=>
    CL_blockRecLpsOk p /\
    CL_blockRecNamesUnreserved p /\
    CL_blockRecNameSetOk
      (<| members := p.members ; recs := FILTER (\(rc:CL_RecShape). rc.tgt < CL_BlockShape_k p) p.recs ; nP := p.nP ; elim := p.elim ; resSort := p.resSort ; large := p.large ; isProp := p.isProp |> : CL_BlockShape) /\
    (LENGTH (CL_recAuxGot p) = LENGTH (CL_recAuxWant p) /\
     EVERY (\(x:CL_Name). MEM x (CL_recAuxGot p)) (CL_recAuxWant p)) /\
    EVERY (\(x:CL_Name). MEM x (CL_recAuxWant p)) (CL_recAuxGot p)
End

(* Lean: ConLeche.RecPrefixSame  Verify_Inductives_RecStage.lean:89 *)
Definition CL_RecPrefixSame_def:
  (CL_RecPrefixSame : CL_BlockShape -> CL_ConstantVal list -> bool) (p:CL_BlockShape)
    (cvRs:CL_ConstantVal list) <=>
    !(cv0:CL_ConstantVal).
      oEL 0 cvRs = SOME cv0 ==>
      (?(fvs0:CL_Expr list) (o0:CL_Expr).
         CL_openPisAtFvars (CL_BlockShape_rulePrefixAt p 0) cv0.type 0 = SOME (fvs0, o0) /\
         (!(i:num) (cv:CL_ConstantVal).
            oEL i cvRs = SOME cv ==>
            CL_BlockShape_rulePrefixAt p i = CL_BlockShape_rulePrefixAt p 0 /\
            (?(fvs:CL_Expr list) (oo:CL_Expr).
               CL_openPisAtFvars (CL_BlockShape_rulePrefixAt p 0) cv.type 0 = SOME (fvs, oo) /\
               MAP CL_Expr_fvarTypeD fvs = MAP CL_Expr_fvarTypeD fvs0)))
End

(* Lean: ConLeche.RecFamFacts  Verify_Inductives_RecStage.lean:102 *)
Definition CL_RecFamFacts_def:
  CL_RecFamFacts (mode:CL_CheckMode) (FF:num) (env:CL_Env) (p:CL_BlockShape)
    (cvRus:(CL_ConstantVal # (num # CL_Level)) list) <=>
    0 < CL_BlockShape_k p /\
    (CL_blockLargeElimAllowed p F \/
     (!(u:CL_Level).
        MEM u (MAP (\(x:CL_ConstantVal # (num # CL_Level)). SND (SND x)) cvRus) ==>
        CL_Level_isEquiv u CL_Level_zero = SOME T)) /\
    (!(u:CL_Level).
       MEM u (MAP (\(x:CL_ConstantVal # (num # CL_Level)). SND (SND x)) cvRus) ==>
       CL_Level_isEquiv u (CL_structElimLevel p.elim p.large) = SOME T) /\
    CL_RecPrefixSame p (MAP (\(x:CL_ConstantVal # (num # CL_Level)). FST x) cvRus)
End
