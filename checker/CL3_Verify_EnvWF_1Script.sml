Theory CL3_Verify_EnvWF_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_CoreDefs CLT3_Kernel_Level
  CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Name
  CLT_Verify_EnvWF CL_T3TeleS CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3Triple CL_Kernel_Name_1
  CLT_Kernel_PropWhen CLT_Kernel_Basis_Names
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Env.findTable?_of_isSome  Verify_EnvWF.lean:53 *)
Theorem CL_Env_findTableQ_of_isSome:
  !(env:CL_Env) (TT:CL_Name).
    IS_SOME (CL_Env_findQ env TT) ==>
    CL_Env_findTableQ env TT = FIND (\(x:CL_ProjTable). x.structName = TT) env.tables
Proof
  simp [CL_Env_findTableQ_def]
QED
(* Lean: ConLeche.Env.find?_pushTable  Verify_EnvWF.lean:59 *)
Theorem CL_Env_findQ_pushTable:
  !(env:CL_Env) (t:CL_ProjTable).
    CL_Env_findQ <| consts := env.consts ; tables := (t :: env.tables) |> = CL_Env_findQ env
Proof
  simp [CL_Env_findQ_def, FUN_EQ_THM]
QED
(* Lean: ConLeche.Env.findTable?_pushTable  Verify_EnvWF.lean:63 *)
Theorem CL_Env_findTableQ_pushTable:
  !(env:CL_Env) (t:CL_ProjTable) (TT:CL_Name).
    CL_Env_findTableQ <| consts := env.consts ; tables := (t :: env.tables) |> TT =
      (if t.structName = TT /\ IS_SOME (CL_Env_findQ env TT) then SOME t else CL_Env_findTableQ env TT)
Proof
  rpt gen_tac >>
  Cases_on `IS_SOME (CL_Env_findQ env TT)` >>
  Cases_on `t.structName = TT` >>
  simp [CL_Env_findTableQ_def, CL_Env_findQ_pushTable, FIND_thm]
QED
(* Lean: ConLeche.stripPis_isSome_of_le  Verify_EnvWF.lean:85 *)
Theorem CL_stripPis_isSome_of_le:
  !(k:num) (n:num) (e:CL_Expr). k <= n ==> IS_SOME (CL_Expr_stripPis n e) ==> IS_SOME (CL_Expr_stripPis k e)
Proof
    Induct_on `k` >- simp [CL_Expr_stripPis_def] >>
  Cases_on `n` >- simp [] >>
  Cases_on `e` >>
  simp [CL_Expr_stripPis_def, IS_SOME_MAP, LESS_EQ_MONO] >> metis_tac []
QED
(* Lean: ConLeche.IndWF.of_not_ind  Verify_EnvWF.lean:152 *)
Theorem CL_IndWF_of_not_ind:
  !(c:CL_ConstantInfo).
    (!(cv:CL_ConstantVal) (caps:CL_IndCaps). c <> CL_ConstantInfo_indInfo cv caps) ==> CL_IndWF c
Proof
  simp [CL_IndWF_def] >> metis_tac []
QED
(* Lean: ConLeche.CtorWF.of_not_ctor  Verify_EnvWF.lean:162 *)
Theorem CL_CtorWF_of_not_ctor:
  !(c:CL_ConstantInfo).
    (!(cv:CL_ConstantVal) (nP:num) (nF:num) (TT:CL_Name). c <> CL_ConstantInfo_ctorInfo cv nP nF TT) ==>
    CL_CtorWF c
Proof
    simp [CL_CtorWF_def] >> metis_tac []
QED
(* Lean: ConLeche.CtorWF.of_head  Verify_EnvWF.lean:167 *)
Theorem CL_CtorWF_of_head:
  !(cv:CL_ConstantVal) (nP:num) (nF:num) (TT:CL_Name) (us:CL_Level list).
    CL_Expr_getAppFn (CL_Expr_piResult cv.type) = CL_Expr_const TT us ==>
    CL_CtorWF (CL_ConstantInfo_ctorInfo cv nP nF TT)
Proof
  simp [CL_CtorWF_def] >> metis_tac []
QED
(* Lean: ConLeche.RuleWF.of_not_rec  Verify_EnvWF.lean:186 *)
Theorem CL_RuleWF_of_not_rec:
  !(c:CL_ConstantInfo).
    (!(cv:CL_ConstantVal) (mI:num) (rP:num) (isK:bool) (rules:CL_RecRule list).
       c <> CL_ConstantInfo_recInfo cv mI rP isK rules) ==>
    CL_RuleWF c
Proof
    simp [CL_RuleWF_def] >> metis_tac []
QED
(* Lean: ConLeche.recRulesBindB  Verify_EnvWF.lean:191 *)
Definition CL_recRulesBindB_def:
  ((CL_recRulesBindB : CL_ConstantInfo -> bool) (CL_ConstantInfo_recInfo _ mI rP _ rules) <=>
     EVERY (\(r:CL_RecRule). rP <= mI /\ IS_SOME (CL_Expr_stripLams (rP + r.nfields) r.rhs)) rules) /\
  ((CL_recRulesBindB : CL_ConstantInfo -> bool) _ <=> T)
End
(* Lean: ConLeche.ruleWF_of_recRulesBindB  Verify_EnvWF.lean:198 *)
Theorem CL_ruleWF_of_recRulesBindB:
  !(c:CL_ConstantInfo). CL_recRulesBindB c ==> CL_RuleWF c
Proof
  rw [CL_RuleWF_def] >> fs [CL_recRulesBindB_def, EVERY_MEM] >> metis_tac []
QED
(* Lean: ConLeche.LitShapeAt  Verify_EnvWF.lean:236 *)
Definition CL_LitShapeAt_def:
  (CL_LitShapeAt : CL_ConstantVal -> bool) (cv:CL_ConstantVal) <=>
    !(c:CL_ConstantInfo). CL_ConstantInfo_toConstantVal c = cv ==> CL_litShapeOk c
End
(* Lean: ConLeche.litShapeAt_of_check  Verify_EnvWF.lean:240 *)
Theorem CL_litShapeAt_of_check:
  !(cv:CL_ConstantVal). CL_litShapeOk (CL_ConstantInfo_axiomInfo cv) ==> CL_LitShapeAt cv
Proof
    simp [CL_LitShapeAt_def] >> rpt gen_tac >> disch_tac >>
  gen_tac >> disch_then (SUBST_ALL_TAC o SYM) >>
  Cases_on `c` >>
  gvs [CL_litShapeOk_def, CL_ConstantInfo_name_def,
       CL_ConstantInfo_toConstantVal_def, CL_stringTyOk_def,
       CL_stringOfListTyOk_def, CL_listTyOk_def, CL_listNilTyOk_def,
       CL_listConsTyOk_def, CL_charTyOk_def, CL_charOfNatTyOk_def]
QED
(* Lean: ConLeche.litShapeOk_of_not_lit  Verify_EnvWF.lean:250 *)
Theorem CL_litShapeOk_of_not_lit:
  !(c:CL_ConstantInfo). ~MEM (CL_ConstantInfo_name c) CL_litGuardNames ==> CL_litShapeOk c
Proof
  rw [CL_litGuardNames_def] >> simp [CL_litShapeOk_def]
QED
(* Lean: ConLeche.litShapeAt_of_reservedRec  Verify_EnvWF.lean:259 *)
Theorem CL_litShapeAt_of_reservedRec:
  !(cv:CL_ConstantVal). ~CL_reservedRecName cv.name ==> CL_LitShapeAt cv
Proof
    rw [CL_LitShapeAt_def] >> irule CL_litShapeOk_of_not_lit >>
  fs [CL_reservedRecName_def, CL_ConstantInfo_name_def]
QED
(* Lean: ConLeche.Env.find?_cons  Verify_EnvWF.lean:268 *)
Theorem CL_Env_findQ_cons:
  !(c:CL_ConstantInfo) (cs:CL_ConstantInfo list) (ts:CL_ProjTable list) (n:CL_Name).
    CL_Env_findQ <| consts := (c :: cs) ; tables := ts |> n =
      (if CL_ConstantInfo_name c = n then SOME c else CL_Env_findQ <| consts := cs ; tables := ts |> n)
Proof
  simp [CL_Env_findQ_def, FIND_thm]
QED
(* Lean: ConLeche.Env.find?_cons_self  Verify_EnvWF.lean:277 *)
Theorem CL_Env_findQ_cons_self:
  !(c:CL_ConstantInfo) (env:CL_Env).
    CL_Env_findQ <| consts := (c :: env.consts) ; tables := env.tables |> (CL_ConstantInfo_name c) = SOME c
Proof
    simp [CL_Env_findQ_cons]
QED
