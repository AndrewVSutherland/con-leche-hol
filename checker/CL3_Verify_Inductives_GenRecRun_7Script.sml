Theory CL3_Verify_Inductives_GenRecRun_7
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Level CLT3_Kernel_Error CLT_Kernel_Env CLT_Kernel_Expr CLT3_Kernel_Inductives_GenRec
  CLT3_Kernel_Inductives_RecCheck CLT3_Kernel_FEnv CLT3_Kernel_Env CLT3_Kernel_Inductives_ClassRead
  CLT3_Kernel_Inductives_Positivity CLT_Kernel_ExprOps CLT_Kernel_CoreDefs CLT3_Kernel_Inductives_BlockShape
  CLT_Kernel_Level CL3_Kernel_Inductives_RecCheck_1 CL3_Kernel_Inductives_GenRec_1 CL3_Kernel_TypeChecker_1
  CL3_Kernel_CheckerBase_1 CL3_Verify_Inductives_GenRecRun_1 CL3_Verify_Inductives_GenRecRun_2
  CL3_Verify_Inductives_GenRecRun_3 CL3_Verify_Inductives_GenRecRun_4 CL3_Verify_Inductives_GenRecRun_5
  CL3_Verify_Inductives_GenRecRun_6
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Triviality genRec_bare_env_ok:
  !xs m fe. CL_FEnv_ok fe ==> CL_FEnv_ok (CL_consBlockRecsBareF p m xs fe)
Proof
  Induct >> simp [FORALL_PROD, CL_consBlockRecsBareF_def, CL_FEnv_ok_push]
QED

(* Lean: ConLeche.genRecCheck_out_fresh  Verify_Inductives_GenRecRun.lean:888 *)
Theorem CL_genRecCheck_out_fresh:
  !(mode:CL_CheckMode) (env:CL_Env) (p:CL_BlockShape) (nestedBit:bool) (params:CL_Expr list) (tbl:CL_NestCtorNf list) (rd:CL_ClassRead) (Ms0:CL_TargetMajor list) (block:CL_ConstantInfo list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (FF:num).
    CL_genRecCheck_CheckM (CL_fueledOps mode FF) (CL_mkFEnv env) p nestedBit params tbl rd Ms0 block =
      CL_Except_ok out ==>
    (!(oo:CL_ConstantVal # (CL_TargetMajor # CL_Expr list)).
       MEM oo out ==> CL_Env_findQ env (FST oo).name = NONE)
Proof
  let
    fun atEnv th = MP (Q.SPECL [`mode`, `CL_mkFEnv env`] th) CL_FEnv_ok_mkFEnv
  in
    rpt gen_tac >> disch_tac >>
    drule (atEnv CL_genRecCheck_run) >> simp [CL_GenStageRun_def] >> strip_tac >>
    drule_then strip_assume_tac (atEnv CL_classRecTysOk_run) >>
    qpat_x_assum `CL_classRecsRulesOk_CheckM _ _ _ _ _ _ _ = _`
      (fn h =>
        let
          val feR = List.nth (snd (strip_comb (lhs (concl h))), 2)
          val run = SPEC feR (atEnv CL_classRecsRulesOk_run)
        in
          mp_tac (DISCH (lhand (concl run)) (MATCH_MP (UNDISCH run) h))
        end)
  end >>
  (impl_tac >- simp [CL_classFeR_def, genRec_bare_env_ok, CL_FEnv_ok_mkFEnv]) >>
  strip_tac >> rpt gen_tac >> disch_tac >>
  `?i. i < LENGTH out /\ oEL i out = SOME oo` by metis_tac [MEM_EL, oEL_EQ_EL] >>
  `i < LENGTH p.recs` by metis_tac [MIN_LT] >>
  `oEL i p.recs = SOME (EL i p.recs)` by simp [oEL_EQ_EL] >>
  qpat_x_assum `!i rc. oEL i p.recs = SOME rc ==> _`
    (qspecl_then [`i`, `EL i p.recs`] mp_tac) >>
  simp [] >> strip_tac >>
  qpat_x_assum `!i cvG c. _` (qspecl_then [`i`, `cvG`, `c`] mp_tac) >>
  simp [] >> strip_tac >>
  gvs [CL_ClassRecTyRun_def] >>
  drule CL_classConstOk_inv >> simp []
QED
