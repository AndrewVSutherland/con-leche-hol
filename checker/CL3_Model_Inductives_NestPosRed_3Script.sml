Theory CL3_Model_Inductives_NestPosRed_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Model_Rules_Inputs CLT_Term_Syntax CLT3_Kernel_Inductives_Positivity CLT_Kernel_Expr CLT_Kernel_Name
  CLT3_Kernel_Env CLT_Model_Rules_Motive CLT_Semantics_Tower_TowerKit CLT_Kernel_ExprOps CLT_Kernel_Env
  CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_Kernel_CoreDefs CLT_Verify_Denote
  CL3_Kernel_Inductives_Positivity_1 CL3_Model_CtxOkP_1 CL3_Verify_Inductives_PosDeriv_1
  CL3_Verify_Inductives_PosDeriv_2 CL3_Verify_Inductives_PosDeriv_3 CL3_Semantics_Inductives_FieldsEqOn_1
  CL3_Kernel_CheckerBase_1 CL3_Model_Inductives_NestPosRed_1 CL3_Model_Inductives_NestPosRed_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.memberCtorD_red  Model_Inductives_NestPosRed.lean:337 *)
Theorem CL_Model_memberCtorD_red:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(phi:CL_Name -> num).
          CL_Model_Rules_RulesInputs L env m phi ==>
          (!(ctx:CL_NestCtx) (FF:num) (nF:num) (crest:CL_Expr) (ks:CL_NestFieldKind list) (tyN:CL_Expr) (ts:CL_PosTree list).
             CL_MemberCtorD (CL_fueledOps CL_CheckMode_verified FF) env ctx nF crest ks tyN ts ==>
             CL_Model_Rules_Frame (CL_NestCtx_hiAt ctx 0) crest ==>
             (!(Deltaa:CL_Term_Term list) (ca:CL_Term_Term).
                CL_Model_CtxOkP L env m phi (CL_NestCtx_hiAt ctx 0) Deltaa crest ==>
                CL_Verify_denote m env phi (CL_NestCtx_hiAt ctx 0) crest = SOME ca ==>
                CL_Model_Rules_GradedTy L Deltaa ca ==>
                (?(abD:CL_Term_Term list) (abN:CL_Term_Term list) (B:CL_Term_Term).
                   ca = CL_Semantics_mkPisAV abD B /\
                   CL_Verify_denote m env phi (CL_NestCtx_hiAt ctx 0) tyN =
                     SOME (CL_Semantics_mkPisAV abN B) /\
                   LENGTH abD = nF /\
                   LENGTH abN = nF /\
                   CL_Semantics_FieldsEqOn L Deltaa abD abN /\
                   CL_Model_Rules_GradedTy L Deltaa (CL_Semantics_mkPisAV abN B) /\
                   CL_Model_Rules_Frame (CL_NestCtx_hiAt ctx 0) tyN /\
                   CL_Model_Rules_LeavesSub tyN crest)))))
Proof
  rpt strip_tac >>
  gvs [CL_MemberCtorD_def] >>
  (Q.SPEC `L` CL_Model_posD_red |> UNDISCH |> Q.SPECL [`env`, `m`] |>
   UNDISCH |> Q.SPEC `phi` |> UNDISCH |>
   Q.SPECL [`ctx`, `FF`,
            `CL_PosJ_tele [] (CL_NestCtx_hiAt ctx 0) nF 0 crest ks nds cur`,
            `ts`] |> DISCH_ALL |> mp_tac) >>
  simp [CL_Model_RedJ_def] >>
  disch_then (qspecl_then [`Deltaa`, `ca`] mp_tac) >> simp []
QED
