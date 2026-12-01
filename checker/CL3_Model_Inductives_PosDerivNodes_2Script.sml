Theory CL3_Model_Inductives_PosDerivNodes_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Term_Syntax CLT3_Kernel_Name CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_Inductives_Positivity
  CLT_Kernel_ExprOps CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_Verify_Level CLT_Verify_Shift
  CLT_Verify_Denote_Lemmas CLT_Verify_InferLeaves CLT3_Kernel_Error CLT3_Kernel_Env CLT_Kernel_Level
  CLT_Model_Rules_Motive CLT_Verify_Denote CLT_Model_Rules_Inputs CLT_Semantics_Interp CL_Model_Rules_Sound_2
  CLT_Semantics_Sat CLT3_Kernel_CheckerBase CL3_Model_CtxOkP_1 CL3_Model_Env_BlockLfp_1
  CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5
  CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Verify_Inductives_PosDeriv_1
  CL3_Verify_Inductives_PosDeriv_2 CL3_Verify_Inductives_PosDeriv_3 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Kernel_Inductives_Positivity_1 CL3_Kernel_TypeChecker_1 CL3_Kernel_CheckerBase_1
  CL3_Verify_Rules_Bridge_1 CL3_Model_Inductives_PosDerivNodes_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.FrameNodes  Model_Inductives_PosDerivNodes.lean:169 *)
Definition CL_Model_FrameNodes_def:
  (CL_Model_FrameNodes : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list -> (CL_Name -> num) -> CL_NestCtx -> CL_Term_Term list -> CL_NestHole list -> CL_Level list -> CL_Expr list -> (CL_Name # CL_Expr) list -> CL_PosTree list -> bool)
    (L:'V CL_SetTheory_ops)
    (env:CL_Env)
    (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)
    (phi:CL_Name -> num)
    (ctx:CL_NestCtx)
    (Delta0:CL_Term_Term list)
    (prog:CL_NestHole list)
    (us:CL_Level list)
    (ds:CL_Expr list)
    (grp:(CL_Name # CL_Expr) list)
    (ts:CL_PosTree list) <=>
    !(D:'V CL_Model_LfpDatum).
      MEM D (SND mp) ==>
      (!(mm:num).
         mm < D.k ==>
         CL_Model_LfpDatum_member D mm =
           FST (CL_List_headD grp (CL_instInhabitedName, CL_instInhabitedExpr)) ==>
         (!(lps:CL_Name list).
            (!(mm':num).
               mm' < D.k ==>
               (?(cv:CL_ConstantVal) (caps:CL_IndCaps).
                  CL_Env_findQ env (CL_Model_LfpDatum_member D mm') = SOME (CL_ConstantInfo_indInfo cv caps) /\
                  cv.levelParams = lps)) ==>
            LENGTH us = LENGTH lps ==>
            (!(x:CL_Expr).
               MEM x ds ==>
               CL_Expr_WScoped (CL_NestCtx_hiAt ctx (LENGTH prog)) x /\ CL_Expr_looseBVarsBounded 0 x) ==>
            (!(dsa:CL_Term_Term list).
               CL_Verify_DenoteSpine (FST mp) env phi (CL_NestCtx_hiAt ctx (LENGTH prog)) ds dsa ==>
               LENGTH (D.params (CL_Level_substFn phi lps us)) = LENGTH ds ==>
               (?(nP':num) (L1:(CL_ConstantVal # num) list).
                  CL_nestContainer ctx (CL_Model_LfpDatum_member D mm) = SOME (nP', L1) /\ L1 <> []) \/
               ALL_DISTINCT lps ==>
               (!(x:CL_Expr).
                  MEM x ds ==>
                  CL_Model_CtxOkP L env (FST mp) phi (CL_NestCtx_hiAt ctx (LENGTH prog))
                    (CL_Model_stackCtx L env (FST mp) phi ctx prog Delta0)
                    x) ==>
               (!(x:CL_Expr). MEM x ds ==> CL_Expr_LeavesBounded x) ==>
               CL_Model_NodesSem L env (FST mp) phi ctx Delta0 ts)))
End

(* Lean: ConLeche.Model.NodeJ  Model_Inductives_PosDerivNodes.lean:187 *)
Definition CL_Model_NodeJ_def:
  ((CL_Model_NodeJ : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list -> (CL_Name -> num) -> CL_NestCtx -> num -> CL_Term_Term list -> CL_PosJ -> CL_PosTree list -> bool)
     (L:'V CL_SetTheory_ops)
     (env:CL_Env)
     (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)
     (phi:CL_Name -> num)
     (ctx:CL_NestCtx)
     (FF:num)
     (Delta0:CL_Term_Term list)
     (CL_PosJ_field prog dep _ e _ _)
     (ts:CL_PosTree list) <=>
     CL_NestCtx_hiAt ctx (LENGTH prog) <= dep ==>
     CL_Model_Rules_Frame dep e ==>
     (!(Deltaa:CL_Term_Term list) (ea:CL_Term_Term).
        CL_Model_CtxOkP L env (FST mp) phi dep Deltaa e ==>
        CL_Verify_denote (FST mp) env phi dep e = SOME ea ==>
        CL_Model_Rules_GradedTy L Deltaa ea ==>
        DROP (dep - CL_NestCtx_hiAt ctx (LENGTH prog)) Deltaa =
          CL_Model_stackCtx L env (FST mp) phi ctx prog Delta0 ==>
        CL_Model_NodesSem L env (FST mp) phi ctx Delta0 ts)) /\
  ((CL_Model_NodeJ : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list -> (CL_Name -> num) -> CL_NestCtx -> num -> CL_Term_Term list -> CL_PosJ -> CL_PosTree list -> bool)
     (L:'V CL_SetTheory_ops)
     (env:CL_Env)
     (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)
     (phi:CL_Name -> num)
     (ctx:CL_NestCtx)
     (FF:num)
     (Delta0:CL_Term_Term list)
     (CL_PosJ_tele prog base _ j cur _ _ _)
     (ts:CL_PosTree list) <=>
     CL_NestCtx_hiAt ctx (LENGTH prog) <= base + j ==>
     CL_Model_Rules_Frame (base + j) cur ==>
     (!(Deltaa:CL_Term_Term list) (ca:CL_Term_Term).
        CL_Model_CtxOkP L env (FST mp) phi (base + j) Deltaa cur ==>
        CL_Verify_denote (FST mp) env phi (base + j) cur = SOME ca ==>
        CL_Model_Rules_GradedTy L Deltaa ca ==>
        DROP (base + j - CL_NestCtx_hiAt ctx (LENGTH prog)) Deltaa =
          CL_Model_stackCtx L env (FST mp) phi ctx prog Delta0 ==>
        CL_Model_NodesSem L env (FST mp) phi ctx Delta0 ts)) /\
  ((CL_Model_NodeJ : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list -> (CL_Name -> num) -> CL_NestCtx -> num -> CL_Term_Term list -> CL_PosJ -> CL_PosTree list -> bool)
     (L:'V CL_SetTheory_ops)
     (env:CL_Env)
     (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)
     (phi:CL_Name -> num)
     (ctx:CL_NestCtx)
     (FF:num)
     (Delta0:CL_Term_Term list)
     (CL_PosJ_ctors prog hi us ds names holes cs)
     (ts:CL_PosTree list) <=>
     CL_NestCtx_hiAt ctx (LENGTH prog) = hi ==>
     (!(Q:CL_ConstantVal # num -> bool).
        (!(x:CL_ConstantVal # num) (crest:CL_Expr).
           Q x ==>
           CL_nestCrest names us ds holes
             (CL_Expr_instantiateLevelParams (FST x).levelParams us (FST x).type) =
             SOME crest ==>
           (?(ty:CL_Expr) (u:CL_Level).
              CL_inferTypeCore CL_CheckMode_verified F env FF hi crest = CL_Except_ok ty /\
              CL_ensureSortCore CL_CheckMode_verified F env FF hi ty = CL_Except_ok u) ==>
           (?(ca:CL_Term_Term).
              CL_Model_Rules_Frame hi crest /\
              CL_Model_CtxOkP L env (FST mp) phi hi (CL_Model_stackCtx L env (FST mp) phi ctx prog Delta0)
                crest /\
              CL_Verify_denote (FST mp) env phi hi crest = SOME ca /\
              CL_Model_Rules_GradedTy L (CL_Model_stackCtx L env (FST mp) phi ctx prog Delta0) ca)) ==>
        (!(x:CL_ConstantVal # num). MEM x cs ==> Q x) ==>
        CL_Model_NodesSem L env (FST mp) phi ctx Delta0 ts)) /\
  ((CL_Model_NodeJ : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list -> (CL_Name -> num) -> CL_NestCtx -> num -> CL_Term_Term list -> CL_PosJ -> CL_PosTree list -> bool)
     (L:'V CL_SetTheory_ops)
     (env:CL_Env)
     (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)
     (phi:CL_Name -> num)
     (ctx:CL_NestCtx)
     (FF:num)
     (Delta0:CL_Term_Term list)
     (CL_PosJ_frame prog us ds grp)
     (ts:CL_PosTree list) <=>
     CL_Model_FrameNodes L env mp phi ctx Delta0 prog us ds grp ts) /\
  ((CL_Model_NodeJ : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list -> (CL_Name -> num) -> CL_NestCtx -> num -> CL_Term_Term list -> CL_PosJ -> CL_PosTree list -> bool)
     (L:'V CL_SetTheory_ops)
     (env:CL_Env)
     (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)
     (phi:CL_Name -> num)
     (ctx:CL_NestCtx)
     (FF:num)
     (Delta0:CL_Term_Term list)
     (CL_PosJ_seed key)
     (ts:CL_PosTree list) <=>
     (!(x:CL_Expr).
        MEM x key.ds ==>
        CL_Model_CtxOkP L env (FST mp) phi (CL_NestCtx_hiAt ctx 0) Delta0 x /\ CL_Expr_LeavesBounded x) ==>
     CL_Model_NodesSem L env (FST mp) phi ctx Delta0 ts)
End

(* Lean: ConLeche.Model.whnf_facts  Model_Inductives_PosDerivNodes.lean:227 *)
Theorem CL_Model_whnf_facts:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       CL_Model_Rules_RulesInputs L env (FST mp) phi ==>
       (!(FF:num) (dep:num) (e:CL_Expr) (w:CL_Expr).
          (CL_fueledOps CL_CheckMode_verified FF).whnf env dep e = CL_Except_ok w ==>
          CL_Model_Rules_Frame dep e ==>
          (!(Deltaa:CL_Term_Term list) (ea:CL_Term_Term).
             CL_Model_CtxOkP L env (FST mp) phi dep Deltaa e ==>
             CL_Verify_denote (FST mp) env phi dep e = SOME ea ==>
             CL_Model_Rules_GradedTy L Deltaa ea ==>
             CL_Model_Rules_Frame dep w /\
             CL_Model_CtxOkP L env (FST mp) phi dep Deltaa w /\
             (?(wa:CL_Term_Term).
                CL_Verify_denote (FST mp) env phi dep w = SOME wa /\ CL_Model_Rules_GradedTy L Deltaa wa))))
Proof
  rpt (gen_tac ORELSE (DISCH_THEN strip_assume_tac)) >>
  fs [CL_fueledOps_def] >>
  drule_then assume_tac CL_Rules_whnf_bridge >>
  `CL_Model_CtxOk L env (FST mp) phi dep Deltaa e` by
    metis_tac [CL_Model_CtxOkP_toCtxOk] >>
  drule_all (CL_Model_Rules_red_sound_ty |> Q.SPEC `L` |> UNDISCH |>
    Q.SPECL [`env`, `m`] |> UNDISCH |> Q.SPEC `phi` |> UNDISCH |>
    Q.SPECL [`d`,`e`,`e'`] |> UNDISCH |> UNDISCH |>
    Q.SPECL [`Deltaa`,`ea`] |> DISCH_ALL |> GEN_ALL) >>
  strip_tac >>
  fs [CL_Model_Rules_LeavesSub_def] >>
  metis_tac [CL_Model_CtxOkP_of_subset]
QED
