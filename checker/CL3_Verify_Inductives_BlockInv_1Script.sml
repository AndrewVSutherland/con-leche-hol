Theory CL3_Verify_Inductives_BlockInv_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT3_Kernel_Inductives_SumInstall CLT_Kernel_Expr CLT_Kernel_Name
  CLT3_Kernel_Inductives_BlockShape CLT3_Kernel_Env CLT_Kernel_ExprOps CLT_Kernel_Env CLT3_Kernel_CheckerBase
  CL_Kernel_Expr_2 CL_Kernel_ExprOps_1 CLT_Kernel_Level CLT_Kernel_CoreDefs CLT3_Kernel_Core
  CLT3_Kernel_CoreDefs CLT3_Kernel_Inductives_BlockTail CLT3_Kernel_Name CL_Kernel_Name_1
  CL3_Verify_Inductives_DirectInv_1 CL3_Verify_Inductives_DirectInv_2 CL3_Verify_Inductives_DirectInv_3
  CL3_Verify_ExceptBind_1 CL3_Kernel_CheckerBase_1 CL3_Kernel_Inductives_BlockInstall_1
  CL3_Kernel_TypeChecker_1 CL3_Kernel_Inductives_Positivity_1 CL3_Verify_Inductives_NestContInv_1
  CL3_Verify_Inductives_NestContInv_2 CL3_Kernel_Inductives_BlockTail_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Triviality block_sum_tele_ok:
  CL_checkSumTele_CheckM n cv = CL_Except_ok (cv', s) ==>
  cv' = cv /\ ?bs. CL_Expr_stripPis n cv.type = SOME (bs, CL_Expr_sort s)
Proof
  simp [CL_checkSumTele_CheckM_def] >>
  Cases_on `CL_Expr_stripPis n cv.type` >> simp [] >>
  PairCases_on `x` >> Cases_on `x1` >> simp []
QED

(* Lean: ConLeche.checkBlockTele_shape  Verify_Inductives_BlockInv.lean:54 *)
Theorem CL_checkBlockTele_shape:
  !(mode:CL_CheckMode) (env:CL_Env) (nP:num) (ms:CL_MemberShape) (cvTa:CL_ConstantVal) (s:CL_Level) (FF:num).
    CL_checkBlockTele_CheckM (CL_fueledOps mode FF) env nP ms = CL_Except_ok (cvTa, s) ==>
    (?(cvT:CL_ConstantVal).
       cvT.name = ms.cvT.name /\
       cvT.levelParams = ms.cvT.levelParams /\
       cvTa = cvT /\
       CL_checkConstantVal_CheckM (CL_fueledOps mode FF) env cvT F F F = CL_Except_ok () /\
       (?(bs:CL_Expr list). CL_Expr_stripPis (nP + ms.nIdx) cvTa.type = SOME (bs, CL_Expr_sort s)))
Proof
  rpt gen_tac >>
  simp [CL_checkBlockTele_CheckM_def, CL_Except_bind_ok, EXISTS_PROD, LET_THM] >>
  rpt strip_tac >>
  drule block_sum_tele_ok >> strip_tac >>
  gvs [CL_unwrapOr_CheckM_def]
QED

(* Lean: ConLeche.checkBlockTeles_inv  Verify_Inductives_BlockInv.lean:86 *)
Theorem CL_checkBlockTeles_inv:
  !(mode:CL_CheckMode) (env:CL_Env) (nP:num) (FF:num) (mss:CL_MemberShape list) (cvs:(CL_ConstantVal # CL_Level) list).
    CL_checkBlockTeles_CheckM (CL_fueledOps mode FF) env nP mss = CL_Except_ok cvs ==>
    LENGTH cvs = LENGTH mss /\
    (!(i:num) (ms:CL_MemberShape).
       oEL i mss = SOME ms ==>
       (?(q:CL_ConstantVal # CL_Level).
          oEL i cvs = SOME q /\ CL_checkBlockTele_CheckM (CL_fueledOps mode FF) env nP ms = CL_Except_ok q))
Proof
  rpt gen_tac >> qid_spec_tac `cvs` >> Induct_on `mss` >-
    simp [CL_checkBlockTeles_CheckM_def,oEL_THM] >>
  simp [CL_checkBlockTeles_CheckM_def, CL_Except_bind_ok] >>
  rpt strip_tac >> gvs [] >>
  TRY (Cases_on `i` >> gvs [oEL_THM])
QED

Triviality block_unwrap_ok:
  CL_unwrapOr_CheckM x e = CL_Except_ok a <=> x = SOME a
Proof
  Cases_on `x` >> simp [CL_unwrapOr_CheckM_def]
QED

Triviality block_lift_ok:
  CL_liftFueled_CheckM w x = CL_Except_ok a <=> x = SOME a
Proof
  Cases_on `x` >> simp [CL_liftFueled_CheckM_def]
QED

Triviality block_fueled_defeq:
  (CL_fueledOps mode FF).isDefEq env d a b = CL_isDefEqCore mode F env FF d a b
Proof
  simp [CL_fueledOps_def]
QED

(* Lean: ConLeche.checkBlockDomsAt_inv  Verify_Inductives_BlockInv.lean:116 *)
Theorem CL_checkBlockDomsAt_inv:
  !(mode:CL_CheckMode) (env:CL_Env) (off:num) (fvs:CL_Expr list) (doms:CL_Expr list) (FF:num) (j:num).
    CL_checkBlockDomsAt_CheckM (CL_fueledOps mode FF) env off fvs doms j = CL_Except_ok () ==>
    (!(i:num).
       i < j ==>
       (?(a:CL_Expr) (b:CL_Expr).
          oEL i fvs = SOME a /\
          oEL i doms = SOME b /\
          CL_isDefEqCore mode F env FF (off + i) (CL_Expr_fvarTypeD a) b = CL_Except_ok T))
Proof
  rpt gen_tac >> Induct_on `j` >- simp [] >>
  simp [CL_checkBlockDomsAt_CheckM_def, CL_Except_bind_ok, block_unwrap_ok,
        LET_THM, CL_Except_bind_simps, block_fueled_defeq] >>
  rpt strip_tac >>
  gvs [AllCaseEqs(), CL_Except_bind_simps, (DECIDE ``i < SUC j <=> i = j \/ i < j``)] >>
  metis_tac []
QED

(* Lean: ConLeche.checkBlockAgree_inv  Verify_Inductives_BlockInv.lean:145 *)
Theorem CL_checkBlockAgree_inv:
  !(mode:CL_CheckMode) (env:CL_Env) (nP:num) (cvTa0:CL_ConstantVal) (s0:CL_Level) (FF:num) (cvs:(CL_ConstantVal # CL_Level) list).
    CL_checkBlockAgree_CheckM (CL_fueledOps mode FF) env nP cvTa0 s0 cvs = CL_Except_ok () ==>
    (!(q:CL_ConstantVal # CL_Level).
       MEM q cvs ==>
       CL_Level_isEquiv (SND q) s0 = SOME T /\
       (?(tfvs0:CL_Expr list) (trest0:CL_Expr) (tfvs:CL_Expr list) (trest:CL_Expr).
          CL_openPisAtFvars nP cvTa0.type 0 = SOME (tfvs0, trest0) /\
          CL_openPisAtFvars nP (FST q).type 0 = SOME (tfvs, trest) /\
          LENGTH tfvs = LENGTH tfvs0 /\
          CL_checkBlockDomsAt_CheckM (CL_fueledOps mode FF) env 0 tfvs (MAP CL_Expr_fvarTypeD tfvs0) nP =
            CL_Except_ok ()))
Proof
  rpt gen_tac >> Induct_on `cvs` >- simp [] >>
  gen_tac >> PairCases_on `h` >>
  simp [CL_checkBlockAgree_CheckM_def, CL_Except_bind_ok, block_unwrap_ok,
        block_lift_ok, CL_Except_bind_simps, EXISTS_PROD, LET_THM] >>
  rpt strip_tac >>
  gvs [AllCaseEqs(), CL_Except_bind_simps, CL_Except_bind_ok, block_lift_ok]
QED

(* Lean: ConLeche.checkBlockInds_shape  Verify_Inductives_BlockInv.lean:195 *)
Theorem CL_checkBlockInds_shape:
  !(mode:CL_CheckMode) (env:CL_Env) (envI:CL_Env) (p:CL_BlockShape) (isRec:bool) (p1:CL_BlockShape) (FF:num).
    CL_checkBlockInds_CheckM (CL_fueledOps mode FF) env p isRec = CL_Except_ok (envI, p1) ==>
    (?(ms0:CL_MemberShape) (rest:CL_MemberShape list) (cvTa0:CL_ConstantVal) (s0:CL_Level) (cvs:(CL_ConstantVal # CL_Level) list).
       p.members = ms0 :: rest /\
       p1 = CL_BlockShape_withSort p s0 /\
       envI = CL_consBlockInds p1 isRec (MAP (\(x:CL_MemberShape). x.declared) p.members) 0 env /\
       CL_checkBlockTele_CheckM (CL_fueledOps mode FF) env p.nP ms0 = CL_Except_ok (cvTa0, s0) /\
       CL_checkBlockTeles_CheckM (CL_fueledOps mode FF) env p.nP rest = CL_Except_ok cvs /\
       CL_checkBlockAgree_CheckM (CL_fueledOps mode FF) env p.nP cvTa0 s0 cvs = CL_Except_ok ())
Proof
  rpt gen_tac >> Cases_on `p.members` >>
  simp [CL_checkBlockInds_CheckM_def, CL_Except_bind_ok, EXISTS_PROD, LET_THM,
        oneTheory.one] >> metis_tac []
QED

(* Lean: ConLeche.MemberAt  Verify_Inductives_BlockInv.lean:226 *)
Definition CL_MemberAt_def:
  CL_MemberAt (FF:num) (env:CL_Env) (nP:num) (m:CL_MemberShape) <=>
    m.cvT.name = m.declared.name /\
    m.cvT.levelParams = m.declared.levelParams /\
    (~CL_formerDefHeaded m.declared /\ m.cvT = m.declared \/
     CL_formerDefHeaded m.declared /\
     ~MEM m.declared.name CL_declinedAtDefinition /\
     CL_checkConstantVal_CheckM (CL_fueledOps CL_CheckMode_verified FF) env m.declared F F F =
       CL_Except_ok () /\
     (CL_fueledOps CL_CheckMode_verified FF).isDefEq env 0 m.declared.type m.cvT.type = CL_Except_ok T /\
     CL_reducedFormer_CheckM (CL_fueledOps CL_CheckMode_verified FF) env m.declared (nP + m.nIdx) =
       CL_Except_ok m.cvT)
End

Triviality block_reduced_metadata:
  CL_reducedFormer_CheckM ops env cv n = CL_Except_ok cvR ==>
  cvR.name = cv.name /\ cvR.levelParams = cv.levelParams
Proof
  simp [CL_reducedFormer_CheckM_def, CL_Except_bind_ok, EXISTS_PROD, LET_THM] >>
  rpt strip_tac >> gvs []
QED

(* Lean: ConLeche.reduceMember_inv  Verify_Inductives_BlockInv.lean:238 *)
Theorem CL_reduceMember_inv:
  !(FF:num) (env:CL_Env) (nP:num) (m0:CL_MemberShape) (m:CL_MemberShape).
    m0.declared = m0.cvT ==>
    CL_reduceMember_CheckM (CL_fueledOps CL_CheckMode_verified FF) env m0 nP = CL_Except_ok m ==>
    CL_MemberAt FF env nP m /\ m.declared = m0.declared /\ m.nIdx = m0.nIdx /\ m.ctors = m0.ctors
Proof
  rpt gen_tac >> disch_tac >>
  Cases_on `CL_formerDefHeaded m0.cvT` >>
  simp [CL_reduceMember_CheckM_def] >> rpt strip_tac >>
  gvs [AllCaseEqs(), CL_Except_bind_simps, CL_Except_bind_ok, LET_THM,
       CL_MemberAt_def, oneTheory.one] >>
  irule block_reduced_metadata >> metis_tac []
QED
