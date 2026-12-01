Theory CL3_Verify_Inductives_IotaRead_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Error CLT3_Kernel_ExprOps CLT3_Kernel_FEnv
  CLT3_Kernel_Inductives_BlockShape CLT3_Kernel_Inductives_IotaEq CLT3_Kernel_Inductives_IotaRead
  CLT_Kernel_Basis CLT_Kernel_Basis_Names CLT_Kernel_Basis_Quot CLT_Kernel_Env CLT_Kernel_Expr
  CLT_Kernel_ExprOps CLT_Kernel_Inductives_IotaEq CLT_Kernel_Level CLT_Kernel_Name CL_T3FEnvOk
  CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CL_Kernel_Expr_2 CL_Kernel_Name_1 CLT3_Kernel_Env
  CL_Kernel_Expr_1 CL3_Kernel_Inductives_IotaRead_1 CL3_Kernel_Install_1 CL3_Verify_Cached_PushChain_1
  CL3_Verify_Cached_PushChain_2 CL3_Verify_Cached_PushChain_3 CL3_Verify_Cached_PushChain_4
  CL3_Verify_Cached_PushChain_5 CL3_Verify_Cached_PushChain_6 CL3_Verify_Inductives_IotaRead_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.annIdentVal_two_inv  Verify_Inductives_IotaRead.lean:217 *)
Theorem CL_annIdentVal_two_inv:
  !(f:CL_Name -> CL_ConstantInfo option) (ps:CL_Name list) (v:CL_Expr).
    CL_annIdentVal f ps 2 v ==>
    (?(p:CL_Name) (D:CL_Expr).
       ps = [p] /\
       v = CL_Expr_lam (CL_Expr_sort (CL_Level_param p)) (CL_Expr_lam D (CL_Expr_bvar 1)) /\
       (D = CL_Expr_bvar 0 \/ CL_annWitness f D))
Proof
  `!f ps n v. CL_annIdentVal f ps n v ==> n = 2 ==>
        ?p D. ps = [p] /\
          v = CL_Expr_lam (CL_Expr_sort (CL_Level_param p)) (CL_Expr_lam D (CL_Expr_bvar 1)) /\
          (D = CL_Expr_bvar 0 \/ CL_annWitness f D)` by
    (ho_match_mp_tac CL_annIdentVal_ind >>
     PURE_REWRITE_TAC [CL_annIdentVal_def] >>
     simp [DECIDE ``SUC (SUC 0) = 2``, GSYM arithmeticTheory.ONE] >> metis_tac []) >>
  metis_tac []
QED

(* Lean: ConLeche.annIdent_inv  Verify_Inductives_IotaRead.lean:224 *)
Theorem CL_annIdent_inv:
  !(f:CL_Name -> CL_ConstantInfo option) (n:CL_Name) (a:num).
    CL_annIdent f n a ==>
    (?(cv:CL_ConstantVal) (v:CL_Expr) (hint:CL_ReducibilityHint).
       f n = SOME (CL_ConstantInfo_defnInfo cv v hint) /\ CL_annIdentVal f cv.levelParams a v)
Proof
  rpt gen_tac >> Cases_on `f n` >> simp [CL_annIdent_def] >>
  rename1 `f n = SOME c` >> Cases_on `c` >> simp [CL_annIdent_def]
QED

(* Lean: ConLeche.annWitness_inv  Verify_Inductives_IotaRead.lean:236 *)
Theorem CL_annWitness_inv:
  !(f:CL_Name -> CL_ConstantInfo option) (D:CL_Expr).
    CL_annWitness f D ==>
    (?(n:CL_Name) (c:CL_ConstantInfo).
       D = CL_Expr_const n [] /\
       f (CL_Name_str n (CL_Str "missing")) = SOME c /\
       (CL_ConstantInfo_toConstantVal c).type = D /\
       (CL_ConstantInfo_toConstantVal c).levelParams = [])
Proof
  rpt gen_tac >> Cases_on `D` >> simp [CL_annWitness_def] >>
  rename1 `CL_annWitness f (CL_Expr_const n ls)` >> Cases_on `ls` >>
  simp [CL_annWitness_def, NULL_EQ] >>
  Cases_on `f (CL_Name_str n (CL_Str "missing"))` >> simp []
QED

(* Lean: ConLeche.iotaEqOf_inv  Verify_Inductives_IotaRead.lean:254 *)
Theorem CL_iotaEqOf_inv:
  !(cv:CL_ConstantVal) (mI:num) (rP:num) (i:num) (rl:CL_RecRule) (e:CL_Expr).
    CL_iotaEqOf cv mI rP i rl = SOME e ==>
    (?(pre:CL_Expr list) (doms:CL_Expr list) (body:CL_Expr) (u:CL_Level) (p':CL_IotaParts).
       CL_iotaFrame cv mI rP = SOME (pre, (doms, (body, u))) /\
       CL_iotaPartsOf cv mI rP i rl = SOME p' /\
       e = CL_iotaEqMk cv rP (mI - rP) pre body u rl p')
Proof
  simp [CL_iotaEqOf_def, AllCaseEqs(), pairTheory.EXISTS_PROD] >> metis_tac []
QED

(* Lean: ConLeche.iotaEqAt_of  Verify_Inductives_IotaRead.lean:264 *)
Theorem CL_iotaEqAt_of:
  !(cvj:CL_ConstantVal) (cnP:num) (cv:CL_ConstantVal) (mI:num) (rP:num) (rl:CL_RecRule) (pre:CL_Expr list) (doms:CL_Expr list) (body:CL_Expr) (u:CL_Level) (p:CL_IotaParts).
    CL_iotaFrame cv mI rP = SOME (pre, (doms, (body, u))) ==>
    CL_iotaPartsAt cvj cnP mI rP rl = SOME p ==>
    CL_iotaEqAt cvj cnP cv mI rP rl = SOME (CL_iotaEqMk cv rP (mI - rP) pre body u rl p)
Proof
  rw [CL_iotaEqAt_def]
QED

(* Lean: ConLeche.iotaEqOf_unfired  Verify_Inductives_IotaRead.lean:286 *)
Theorem CL_iotaEqOf_unfired:
  !(cv:CL_ConstantVal) (mI:num) (rP:num) (i:num) (rl:CL_RecRule).
    CL_iotaEqOf cv mI rP i
      (<| ctor := rl.ctor ; nfields := rl.nfields ; fire := CL_RecRuleFire_plain ; rhs := rl.rhs |> : CL_RecRule) =
      CL_iotaEqOf cv mI rP i rl
Proof
  simp [CL_iotaEqOf_def, CL_iotaPartsOf_def, CL_iotaEqMk_def, pairTheory.FORALL_PROD]
QED

(* Lean: ConLeche.ruleReadsB_inv  Verify_Inductives_IotaRead.lean:290 *)
Theorem CL_ruleReadsB_inv:
  !(f:CL_Name -> CL_ConstantInfo option) (cv:CL_ConstantVal) (mI:num) (rP:num) (i:num) (rl:CL_RecRule).
    CL_ruleReadsB f cv mI rP i rl ==>
    (?(p':CL_IotaParts) (cvj:CL_ConstantVal) (cnP:num) (nF:num) (TT:CL_Name) (p:CL_IotaParts).
       CL_iotaPartsOf cv mI rP i rl = SOME p' /\
       f rl.ctor = SOME (CL_ConstantInfo_ctorInfo cvj cnP nF TT) /\
       CL_iotaPartsAt cvj cnP mI rP rl = SOME p /\
       p'.idx = p.idx /\
       p'.us = p.us /\
       p'.params = p.params /\
       (CL_listRel CL_Expr_lvlEq p'.fieldDoms p.fieldDoms \/
        rl.fire = CL_RecRuleFire_plain /\
        CL_paramsAnnEq f cvj cnP cv rl /\
        CL_listRel (CL_annEq f) p'.fieldDoms p.fieldDoms))
Proof
  rpt gen_tac >> Cases_on `CL_iotaPartsOf cv mI rP i rl` >>
  Cases_on `f rl.ctor` >> simp [CL_ruleReadsB_def] >>
  rename1 `f rl.ctor = SOME c` >> Cases_on `c` >> simp [CL_ruleReadsB_def] >>
  rename1 `f rl.ctor = SOME (CL_ConstantInfo_ctorInfo cvj cnP nF nm)` >>
  Cases_on `CL_iotaPartsAt cvj cnP mI rP rl` >> simp [CL_iotaPartsRel_def] >>
  metis_tac []
QED

(* Lean: ConLeche.paramsAnnEq_inv  Verify_Inductives_IotaRead.lean:311 *)
Theorem CL_paramsAnnEq_inv:
  !(f:CL_Name -> CL_ConstantInfo option) (cvj:CL_ConstantVal) (cnP:num) (cv:CL_ConstantVal) (rl:CL_RecRule).
    CL_paramsAnnEq f cvj cnP cv rl ==>
    (?(rd:CL_Expr list) (r:CL_Expr) (pd:CL_Expr list) (c:CL_Expr).
       CL_Expr_stripPis cnP cv.type = SOME (rd, r) /\
       CL_Expr_stripPis cnP
         (CL_Expr_instantiateLevelParams cvj.levelParams (CL_RecRule_ctorLevels rl cvj.levelParams) cvj.type) =
         SOME (pd, c) /\
       CL_listRel (CL_annEq f) rd pd)
Proof
  rpt gen_tac >>
  Cases_on `CL_Expr_stripPis cnP cv.type` >>
  Cases_on `CL_Expr_stripPis cnP
    (CL_Expr_instantiateLevelParams cvj.levelParams
      (CL_RecRule_ctorLevels rl cvj.levelParams) cvj.type)` >>
  simp [CL_paramsAnnEq_def] >>
  rename1 `CL_Expr_stripPis cnP (cv:CL_ConstantVal).type = SOME rd` >>
  rename1 `CL_Expr_stripPis cnP (CL_Expr_instantiateLevelParams _ _ _) = SOME pd` >>
  PairCases_on `rd` >> PairCases_on `pd` >> simp []
QED

(* Lean: ConLeche.listRel_length  Verify_Inductives_IotaRead.lean:322 *)
Theorem CL_listRel_length:
  !(r:'alpha -> 'beta -> bool) (ass:'alpha list) (bs:'beta list).
    CL_listRel r ass bs ==> LENGTH ass = LENGTH bs
Proof
  gen_tac >> Induct >> Cases_on `bs` >> simp [CL_listRel_def]
QED

(* Lean: ConLeche.isEquivList_length  Verify_Inductives_IotaRead.lean:330 *)
Theorem CL_isEquivList_length:
  !(us:CL_Level list) (vs:CL_Level list). CL_Level_isEquivList us vs = SOME T ==> LENGTH us = LENGTH vs
Proof
  Induct >> Cases_on `vs` >> simp [CL_Level_isEquivList_def, AllCaseEqs()]
QED

(* Lean: ConLeche.iotaPartsAt_inv  Verify_Inductives_IotaRead.lean:345 *)
Theorem CL_iotaPartsAt_inv:
  !(cvj:CL_ConstantVal) (cnP:num) (mI:num) (rP:num) (rl:CL_RecRule) (p:CL_IotaParts).
    CL_iotaPartsAt cvj cnP mI rP rl = SOME p ==>
    (?(pd:CL_Expr list) (ctorBody:CL_Expr) (concl:CL_Expr).
       CL_Expr_stripPis cnP
         (CL_Expr_instantiateLevelParams cvj.levelParams (CL_RecRule_ctorLevels rl cvj.levelParams) cvj.type) =
         SOME (pd, ctorBody) /\
       CL_Expr_stripPis rl.nfields
         (CL_Expr_instantiateLift ctorBody (REVERSE (CL_RecRule_iotaParams rl rP cnP)) 0) =
         SOME (p.fieldDoms, concl) /\
       LENGTH (CL_RecRule_iotaParams rl rP cnP) = cnP /\
       rP <= mI /\
       p.params = CL_RecRule_iotaParams rl rP cnP)
Proof
  rpt gen_tac >>
  Cases_on `CL_Expr_stripPis cnP
    (CL_Expr_instantiateLevelParams cvj.levelParams
      (CL_RecRule_ctorLevels rl cvj.levelParams) cvj.type)` >>
  simp [CL_iotaPartsAt_def] >>
  rename1 `CL_Expr_stripPis cnP _ = SOME cb` >> PairCases_on `cb` >>
  Cases_on `CL_Expr_stripPis rl.nfields
    (CL_Expr_instantiateLift cb1 (REVERSE (CL_RecRule_iotaParams rl rP cnP)) 0)` >>
  simp [] >>
  rename1 `CL_Expr_stripPis rl.nfields _ = SOME fc` >> PairCases_on `fc` >>
  simp [] >> IF_CASES_TAC >> fs [] >> rw [] >>
  simp [CL_IotaParts_accfupds]
QED

(* Lean: ConLeche.iotaEqMk_sides  Verify_Inductives_IotaRead.lean:362 *)
Theorem CL_iotaEqMk_sides:
  !(cv:CL_ConstantVal) (rP:num) (nIdx:num) (pre:CL_Expr list) (body:CL_Expr) (u:CL_Level) (rl:CL_RecRule) (p':CL_IotaParts) (p:CL_IotaParts).
    p'.idx = p.idx ==>
    p'.us = p.us ==>
    p'.params = p.params ==>
    (?(ty:CL_Expr) (lhs:CL_Expr) (rhs:CL_Expr).
       CL_iotaEqMk cv rP nIdx pre body u rl p' =
         FOLDR CL_Expr_forallE
           (CL_Expr_app (CL_Expr_app (CL_Expr_app (CL_Expr_const CL_eqName [u]) ty) lhs) rhs)
           (pre ++ p'.fieldDoms) /\
       CL_iotaEqMk cv rP nIdx pre body u rl p =
         FOLDR CL_Expr_forallE
           (CL_Expr_app (CL_Expr_app (CL_Expr_app (CL_Expr_const CL_eqName [u]) ty) lhs) rhs)
           (pre ++ p.fieldDoms))
Proof
  rw [CL_iotaEqMk_def] >> metis_tac []
QED

(* Lean: ConLeche.listRel_forall  Verify_Inductives_IotaRead.lean:378 *)
Theorem CL_listRel_forall:
  !(r:'alpha -> 'beta -> bool) (P:'alpha -> bool) (Q:'beta -> bool).
    (!(a:'alpha) (b:'beta). r a b ==> Q b ==> P a) ==>
    (!(ass:'alpha list) (bs:'beta list).
       CL_listRel r ass bs ==> (!(b:'beta). MEM b bs ==> Q b) ==> (!(a:'alpha). MEM a ass ==> P a))
Proof
  rpt gen_tac >> strip_tac >> Induct >> Cases_on `bs` >>
  simp [CL_listRel_def] >> metis_tac []
QED

(* Lean: ConLeche.quotLift_reads  Verify_Inductives_IotaRead.lean:396 *)
Theorem CL_quotLift_reads:
  !(a:CL_Name) (b:CL_Name) (c:CL_Name) (f:CL_Name -> CL_ConstantInfo option).
    f CL_quotMkName = SOME (CL_ConstantInfo_atLps CL_quotMkA [c]) ==>
    (case CL_ConstantInfo_atLps CL_quotLiftA [a; b] of
       CL_ConstantInfo_recInfo cv mI rP _ [rl] => CL_ruleReadsB f cv mI rP 0 rl
     | _ => F)
Proof
  rpt strip_tac >>
  CONV_TAC (ONCE_DEPTH_CONV (REWR_CONV CL_ruleReadsB_def)) >>
  EVAL_TAC >> RULE_ASSUM_TAC (CONV_RULE EVAL) >>
  asm_rewrite_tac [] >> EVAL_TAC
QED
