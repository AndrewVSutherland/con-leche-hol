Theory CL3_Verify_InferLemmas_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_CoreDefs CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_Env CLT_Kernel_Env
  CLT3_Kernel_Core CL3_Kernel_TypeChecker_1 CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Verify_Knot_1
  CL3_Verify_Knot_2 CL3_Verify_InferLemmas_1 CL3_Verify_InferLemmas_2 CL3_Verify_InferLemmas_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.prepareMajorFueled_ind  Verify_InferLemmas.lean:584 *)
Theorem CL_prepareMajorFueled_ind:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num) (d:num) (recName:CL_Name) (isK:bool) (rules:CL_RecRule list) (a:CL_Expr) (m:CL_Expr).
    CL_prepareMajorFueled mode eager env fuel d recName isK rules a = CL_Except_ok m ==>
    (!(P:CL_Expr -> bool).
       (!(e:CL_Expr) (e':CL_Expr). CL_whnf mode eager env fuel d e = CL_Except_ok e' ==> P e ==> P e') ==>
       (!(e:CL_Expr) (e':CL_Expr).
          CL_litMajorToCtorFueled mode eager env fuel d e = CL_Except_ok e' ==> P e ==> P e') ==>
       (!(e:CL_Expr) (e':CL_Expr).
          CL_majorToCtorFueled mode eager env fuel d recName isK rules e = CL_Except_ok e' ==> P e ==> P e') ==>
       P a ==>
       P m)
Proof
  simp [CL_prepareMajorFueled_def, CL_prepareMajor_CheckM_def,
        CL_majorToCtorFueled_def, CL_litMajorToCtorFueled_def,
        CL3_Kernel_TypeChecker_1Theory.CL_whnf_def, CL_Except_bind_simps] >>
  rpt strip_tac >>
  rpt (qpat_x_assum ‘(if _ then _ else _) = CL_Except_ok _’ mp_tac >>
       IF_CASES_TAC >> simp [CL_Except_bind_ok] >> rpt strip_tac >> gvs []) >>
  rpt (FIRST [first_assum ACCEPT_TAC,
    first_assum (fn preserves =>
      if is_forall (concl preserves) then
        first_assum (fn step =>
          match_mp_tac (MATCH_MP (SPEC_ALL preserves) step))
      else NO_TAC)])
QED
