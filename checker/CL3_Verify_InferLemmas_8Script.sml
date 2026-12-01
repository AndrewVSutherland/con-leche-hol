Theory CL3_Verify_InferLemmas_8
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Kernel_Basis_Names CLT3_Kernel_Error CLT_Kernel_Env CLT3_Kernel_Env CLT_Kernel_CoreDefs CLT3_Kernel_Core
  CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_ExprOps CL3_Kernel_TypeChecker_1 CL3_Kernel_Core_1
  CL3_Kernel_Core_2 CL3_Verify_Knot_1 CL3_Verify_Knot_2 CL3_Verify_InferLemmas_1 CL3_Verify_InferLemmas_2
  CL3_Verify_InferLemmas_3 CL3_Verify_InferLemmas_4 CL3_Verify_InferLemmas_5 CL3_Verify_InferLemmas_6
  CL3_Verify_InferLemmas_7
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem major_certificate_guard:
  (if b then m else CL_Except_ok T) = CL_Except_ok T ==>
  b ==> m = CL_Except_ok T
Proof
  Cases_on ‘b’ >> simp []
QED

local
  fun on_premise test tac (g as (_, w)) =
    if test (boolSyntax.lhs (boolSyntax.lhand w)) then tac g
    else NO_TAC g
  fun is_bind tm =
    fst (dest_const (fst (strip_comb tm))) = "CL_Except_bind"
  val peel_major = FIRST [
    (simp [] >> NO_TAC),
    on_premise is_bind
      (CONV_TAC (LAND_CONV (REWR_CONV CL_Except_bind_ok)) >>
       disch_then (CHOOSE_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) >>
       CONV_TAC (LAND_CONV (DEPTH_CONV BETA_CONV))),
    on_premise boolSyntax.is_cond (IF_CASES_TAC >> simp []),
    BasicProvers.TOP_CASE_TAC >> simp []
  ]
in
  val major_inv_peel = rpt peel_major
end;

(* Lean: ConLeche.majorToCtor_inv  Verify_InferLemmas.lean:891 *)
Theorem CL_majorToCtor_inv:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num) (d:num) (recName:CL_Name) (isK:bool) (rules:CL_RecRule list) (major:CL_Expr) (major':CL_Expr).
    CL_majorToCtorFueled mode eager env fuel d recName isK rules major = CL_Except_ok major' ==>
    major' = major \/
    CL_Expr_wscopedB d major' /\
    CL_Expr_looseBVarsBounded 0 major' /\
    EVERY (\(l:num # CL_Expr). MEM l (CL_Expr_fvarLeaves major)) (CL_Expr_fvarLeaves major') /\
    (?(rl:CL_RecRule) (cvj:CL_ConstantVal) (cnP:num) (cnF:num) (tmaj0:CL_Expr) (tmaj:CL_Expr) (TT:CL_Name) (ust:CL_Level list) (cvT:CL_ConstantVal) (caps:CL_IndCaps).
       rules = [rl] /\
       CL_Env_findQ env rl.ctor = SOME (CL_ConstantInfo_ctorInfo cvj cnP cnF TT) /\
       CL_Env_findQ env TT = SOME (CL_ConstantInfo_indInfo cvT caps) /\
       CL_inferTypeIO mode eager env fuel d major = CL_Except_ok tmaj0 /\
       CL_whnf mode eager env fuel d tmaj0 = CL_Except_ok tmaj /\
       CL_Expr_getAppFn tmaj = CL_Expr_const TT ust /\
       (isK /\
        LENGTH cvj.levelParams = LENGTH ust /\
        cnP <= LENGTH (CL_Expr_getAppArgs tmaj) /\
        major' = CL_Expr_mkAppN (CL_Expr_const rl.ctor ust) (TAKE cnP (CL_Expr_getAppArgs tmaj)) /\
        (?(tfab:CL_Expr).
           CL_inferTypeIO mode eager env fuel d major' = CL_Except_ok tfab /\
           CL_isDefEqCore mode eager env fuel d tmaj tfab = CL_Except_ok T) /\
        (CL_CheckMode_verifiedChecks mode ==>
         CL_proofIrrelFueled mode eager env fuel d major' major = CL_Except_ok T) \/
        (?(tbl:CL_ProjTable).
           CL_etaRescueTableQ (CL_Env_findTableQ env TT) rl.ctor cvj cvT caps = SOME tbl /\
           LENGTH (CL_Expr_getAppArgs tmaj) = tbl.numParams /\
           LENGTH ust = LENGTH cvT.levelParams /\
           major' =
             CL_Expr_mkAppN (CL_Expr_const tbl.ctor ust)
               (CL_etaFabArgsE TT (CL_Expr_getAppArgs tmaj) major tbl.numFields)) \/
        TT = CL_andName /\
        LENGTH (CL_Expr_getAppArgs tmaj) = cnP /\
        LENGTH cvj.levelParams = LENGTH ust /\
        CL_andRescueSlots env rl.ctor cnP /\
        major' =
          CL_Expr_mkAppN (CL_Expr_const rl.ctor ust)
            (CL_Expr_getAppArgs tmaj ++ [CL_Expr_proj TT 0 major; CL_Expr_proj TT 1 major]) /\
        (?(tfab:CL_Expr).
           CL_inferTypeIO mode eager env fuel d major' = CL_Except_ok tfab /\
           CL_isDefEqCore mode eager env fuel d tmaj tfab = CL_Except_ok T) /\
        (CL_CheckMode_verifiedChecks mode ==>
         CL_proofIrrelFueled mode eager env fuel d major' major = CL_Except_ok T)))
Proof
  simp [CL_majorToCtorFueled_def, CL_majorToCtor_CheckM_def,
        CL3_Kernel_TypeChecker_1Theory.CL_inferTypeIO_def,
        CL3_Kernel_TypeChecker_1Theory.CL_whnf_def,
        CL3_Kernel_TypeChecker_1Theory.CL_isDefEqCore_def,
        CL_proofIrrelFueled_def] >>
  rpt gen_tac >> major_inv_peel >> rpt strip_tac >>
  fs [] >> metis_tac [major_certificate_guard]
QED
