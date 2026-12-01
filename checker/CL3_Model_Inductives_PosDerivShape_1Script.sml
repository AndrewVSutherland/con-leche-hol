Theory CL3_Model_Inductives_PosDerivShape_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Level CLT3_Kernel_Error CLT3_Kernel_Name CLT_Kernel_Expr CL_Verify_Abstract_1
  CLT3_Kernel_Inductives_Positivity CLT_Kernel_Name CLT_Kernel_ExprOps CLT3_Kernel_Env CLT_Kernel_Basis_Names
  CLT_Kernel_Level CLT_Kernel_Env CLT3_Kernel_ExprOps CLT3_Kernel_CheckerBase CLT_Verify_EnvWF CLT_Verify_Shift
  CLT_Kernel_CoreDefs CL_Verify_Denote_IndFrame_1 CL_Kernel_ExprOps_1 CL_Verify_Subst_1
  CL3_Kernel_Inductives_Positivity_1 CL3_Verify_Inductives_PosDeriv_1 CL3_Verify_Inductives_PosDeriv_2
  CL3_Verify_Inductives_PosDeriv_3 CL3_Kernel_TypeChecker_1 CL3_Kernel_CheckerBase_1 CL3_Verify_InferLeaves_1
  CL3_Verify_InferLeaves_2 CL3_Verify_InferLeaves_3 CL3_Verify_InferLeaves_4 CL3_Verify_InferLeaves_5
  CL3_Verify_InferLeaves_6 CL3_Verify_InferLeaves_7 CL3_Model_Inductives_NestPosOut_1
  CL3_Verify_Inductives_PosNodes_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Triviality field_whnf_closed:
  !env fuel dep e w.
    CL_EnvWF env /\
    (CL_fueledOps CL_CheckMode_verified fuel).whnf env dep e = CL_Except_ok w /\
    CL_Expr_looseBVarsBounded 0 e ==> CL_Expr_looseBVarsBounded 0 w
Proof
  simp [CL_fueledOps_def] >> metis_tac [CL_whnf_looseBVars]
QED

(* Lean: ConLeche.Model.posD_field_out  Model_Inductives_PosDerivShape.lean:30 *)
Theorem CL_Model_posD_field_out:
  !(env:CL_Env).
    CL_EnvWF env ==>
    (!(FF:num) (ctx:CL_NestCtx) (J:CL_PosJ) (ts:CL_PosTree list).
       CL_PosD (CL_fueledOps CL_CheckMode_verified FF) env ctx J ts ==>
       (case J of
          CL_PosJ_field prog dep _ e k nff =>
              CL_Expr_looseBVarsBounded 0 e ==>
              CL_NestCtx_hiAt ctx (LENGTH prog) <= dep ==>
              CL_Expr_looseBVarsBounded 0 nff /\
              (k = CL_NestFieldKind_ordinary ==>
               ~CL_Expr_nestOcc ctx.names ctx.nP (CL_NestCtx_hiAt ctx (LENGTH prog)) nff) /\
              (prog = [] ==> k <> CL_NestFieldKind_inProgress)
        | _ => T))
Proof
  rpt gen_tac >> strip_tac >> gen_tac >> gen_tac >>
  ho_match_mp_tac CL_PosD_ind >> simp [] >> rpt conj_tac >>
  rpt gen_tac >> strip_tac >> rpt disch_tac
  >- (IF_CASES_TAC >> simp [] >> metis_tac [field_whnf_closed])
  >- (‘CL_Expr_looseBVarsBounded 0 (CL_Expr_forallE a b)’ by metis_tac [field_whnf_closed] >>
      fs [CL_Expr_looseBVarsBounded_def] >>
      ‘CL_Expr_looseBVarsBounded 0 (CL_Expr_instantiate1 b (CL_Expr_fvar dep a) 0)’ by
        (irule (SIMP_RULE (srw_ss()) [] (Q.SPECL [‘d’, ‘ty’, ‘e’, ‘0’] CL_looseBVarsBounded_instantiate1)) >> simp []) >>
      ‘CL_NestCtx_hiAt ctx (LENGTH prog) <= dep + 1’ by decide_tac >>
      ‘~(ctx.nP <= dep /\ dep < CL_NestCtx_hiAt ctx (LENGTH prog))’ by decide_tac >>
      gvs [CL_Expr_looseBVarsBounded_def, CL_Expr_nestOcc_def, CL_Model_nestOcc_abstract1] >>
      metis_tac [SIMP_RULE (srw_ss()) [] (Q.SPECL [‘d’, ‘e’, ‘0’] CL_looseBVarsBounded_abstract1)])
  >- (IF_CASES_TAC >> simp [] >> metis_tac [field_whnf_closed])
  >- (conj_tac >- metis_tac [field_whnf_closed] >> CCONTR_TAC >> fs [oEL_def])
  >> metis_tac [field_whnf_closed]
QED

(* Lean: ConLeche.Model.fields_open  Model_Inductives_PosDerivShape.lean:81 *)
Theorem CL_Model_fields_open:
  !(base:num) (nF:num) (res:CL_Expr) (nds:CL_Expr list).
    CL_Expr_looseBVarsBounded 0 res ==>
    LENGTH nds = nF ==>
    (!(p:CL_Expr). MEM p nds ==> CL_Expr_looseBVarsBounded 0 p) ==>
    (?(xs:CL_Expr list) (rest:CL_Expr).
       CL_openPisAtFvars nF (CL_closeTelescope nds base res) base = SOME (xs, rest) /\
       (!(i:num) (x:CL_Expr).
          oEL i xs = SOME x ==>
          (?(nd:CL_Expr). oEL i nds = SOME nd /\ CL_Expr_ErasedEq (CL_Expr_fvarTypeD x) nd)))
Proof
  rpt strip_tac >>
  qspecl_then [‘nds’, ‘base’, ‘res’, ‘CL_closeTelescope nds base res’] mp_tac
    CL_Model_open_of_erasedEq_closeTelescope >>
  simp [CL_Expr_ErasedEq_rfl] >> strip_tac >>
  qexistsl_tac [‘xs’, ‘rest’] >> simp [] >>
  ‘LENGTH xs = LENGTH nds’ by metis_tac [CL_Verify_openPisAtFvars_length] >>
  rpt strip_tac >>
  ‘i < LENGTH nds’ by fs [oEL_EQ_EL] >>
  ‘oEL i nds = SOME (EL i nds)’ by simp [oEL_EQ_EL] >>
  qexists_tac ‘EL i nds’ >> metis_tac []
QED

(* Lean: ConLeche.Model.memberCtorD_open  Model_Inductives_PosDerivShape.lean:100 *)
Theorem CL_Model_memberCtorD_open:
  !(env:CL_Env).
    CL_EnvWF env ==>
    (!(ctx:CL_NestCtx) (FF:num) (nF:num) (crest:CL_Expr) (tyN:CL_Expr) (cur:CL_Expr) (ks:CL_NestFieldKind list) (nds:CL_Expr list) (ts:CL_PosTree list).
       CL_Expr_looseBVarsBounded 0 crest ==>
       CL_PosD (CL_fueledOps CL_CheckMode_verified FF) env ctx
         (CL_PosJ_tele [] (CL_NestCtx_hiAt ctx 0) nF 0 crest ks nds cur)
         ts ==>
       tyN = CL_closeTelescope nds (CL_NestCtx_hiAt ctx 0) cur ==>
       (?(xs:CL_Expr list) (rest:CL_Expr).
          CL_openPisAtFvars nF tyN (CL_NestCtx_hiAt ctx 0) = SOME (xs, rest) /\
          LENGTH ks = nF /\
          LENGTH nds = nF /\
          (!(i:num) (x:CL_Expr).
             oEL i xs = SOME x ==>
             (?(k:CL_NestFieldKind) (nd:CL_Expr).
                oEL i ks = SOME k /\
                oEL i nds = SOME nd /\
                CL_Expr_ErasedEq (CL_Expr_fvarTypeD x) nd /\
                (k = CL_NestFieldKind_ordinary ==>
                 ~CL_Expr_nestOcc ctx.names ctx.nP (CL_NestCtx_hiAt ctx 0) nd) /\
                k <> CL_NestFieldKind_inProgress))))
Proof
  rpt strip_tac >>
  drule CL_posD_tele_open >> simp [] >>
  strip_tac >>
  rename1 ‘CL_openPisAtFvars nF crest (CL_NestCtx_hiAt ctx 0) = SOME (xs0, cur)’ >>
  drule_all CL_Verify_openPisAtFvars_bounded >> strip_tac >>
  ‘LENGTH xs0 = nF’ by metis_tac [CL_Verify_openPisAtFvars_length] >>
  ‘!i. i < nF ==> ?k nd.
      oEL i ks = SOME k /\ oEL i nds = SOME nd /\
      CL_Expr_looseBVarsBounded 0 nd /\
      (k = CL_NestFieldKind_ordinary ==>
       ~CL_Expr_nestOcc ctx.names ctx.nP (CL_NestCtx_hiAt ctx 0) nd) /\
      k <> CL_NestFieldKind_inProgress’ by
    (rpt strip_tac >>
     ‘oEL i xs0 = SOME (EL i xs0)’ by simp [oEL_EQ_EL] >>
     first_x_assum (drule_then strip_assume_tac) >>
     ‘MEM (EL i xs0) xs0’ by (simp [MEM_EL] >> qexists_tac ‘i’ >> simp []) >>
     ‘CL_Expr_looseBVarsBounded 0 (CL_Expr_fvarTypeD (EL i xs0))’ by metis_tac [] >>
     qspecl_then [‘env’] mp_tac CL_Model_posD_field_out >> simp [] >>
     disch_then (fn th => qpat_x_assum ‘CL_PosD _ _ _ (CL_PosJ_field _ _ _ _ _ _) _’
       (mp_tac o MATCH_MP th)) >> simp [] >> metis_tac []) >>
  ‘!p. MEM p nds ==> CL_Expr_looseBVarsBounded 0 p’ by
    (rw [MEM_EL] >>
     qpat_x_assum ‘!i. i < nF ==> _’ (qspec_then ‘n’ mp_tac) >>
     simp [oEL_EQ_EL] >> strip_tac >> gvs []) >>
  qspecl_then [‘CL_NestCtx_hiAt ctx 0’, ‘nF’, ‘cur’, ‘nds’] mp_tac CL_Model_fields_open >>
  simp [] >> strip_tac >>
  qexistsl_tac [‘xs’, ‘rest’] >> simp [] >>
  ‘LENGTH xs = nF’ by metis_tac [CL_Verify_openPisAtFvars_length] >>
  rpt strip_tac >>
  ‘i < nF’ by fs [oEL_EQ_EL] >>
  qpat_x_assum ‘!j. j < nF ==> _’ (drule_then strip_assume_tac) >>
  qpat_x_assum ‘!j y. oEL j xs = SOME y ==> ?nd.
    oEL j nds = SOME nd /\ CL_Expr_ErasedEq (CL_Expr_fvarTypeD y) nd’
    (drule_then strip_assume_tac) >>
  metis_tac [optionTheory.SOME_11]
QED
