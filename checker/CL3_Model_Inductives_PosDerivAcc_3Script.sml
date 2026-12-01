Theory CL3_Model_Inductives_PosDerivAcc_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_CheckerBase CLT3_Kernel_Env
  CLT3_Kernel_Inductives_Positivity CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Level
  CLT_Kernel_Name CLT_Model_Env_EnvModel CLT_Model_Rules_Inputs CLT_Model_Rules_Motive CLT_Semantics_Interp
  CLT_Semantics_Sat CLT_SetTheory_Core CLT_Term_Syntax CLT_Verify_Denote CL3_Kernel_CheckerBase_1
  CL3_Kernel_Inductives_Positivity_1 CL3_Model_CtxOkP_1 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2
  CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6
  CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_Inductives_ContSem_1
  CL3_Model_Inductives_ContSem_2 CL3_Model_Inductives_ContSem_3 CL3_Model_Inductives_ContSem_4
  CL3_Model_Inductives_ContSem_5 CL3_Model_Inductives_NestPosAcc_1 CL3_Model_Inductives_NestPosAcc_2
  CL3_Model_Inductives_NestPosMono_1 CL3_Model_Inductives_NestPosMono_2 CL3_Model_Inductives_NestPosMono_3
  CL3_Semantics_Inductives_HoleMono_1 CL3_Semantics_Inductives_HoleMono_2 CL3_Verify_Inductives_PosDeriv_1
  CL3_Verify_Inductives_PosDeriv_2 CL3_Verify_Inductives_PosDeriv_3
  CL3_Model_Inductives_PosDerivAcc_1 CL3_Model_Inductives_PosDerivAcc_2 CL3_Model_Inductives_PosDerivMono_11
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.memberCtorD_acc  Model_Inductives_PosDerivAcc.lean:590 *)
Theorem CL_Model_memberCtorD_acc:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       CL_Model_Rules_RulesInputs L env (FST mp) phi ==>
       (!(w:num) (ctx:CL_NestCtx) (FF:num) (nF:num) (crest:CL_Expr) (cur:CL_Expr) (ks:CL_NestFieldKind list) (nds:CL_Expr list) (ts:CL_PosTree list).
          CL_PosD (CL_fueledOps CL_CheckMode_verified FF) env ctx
            (CL_PosJ_tele [] (CL_NestCtx_hiAt ctx 0) nF 0 crest ks nds cur)
            ts ==>
          CL_nestResHead cur ==>
          EVERY (\(a:CL_Expr). ~CL_Expr_nestOcc ctx.names ctx.nP (CL_NestCtx_hiAt ctx 0) a)
            (CL_Expr_getAppArgs cur) ==>
          ((?(k:CL_NestFieldKind). MEM k ks /\ ~CL_NestFieldKind_flat k) ==>
           CL_Model_ContOk L env mp phi w ctx) ==>
          CL_Model_Rules_Frame (CL_NestCtx_hiAt ctx 0) crest ==>
          (!(Deltaa:CL_Term_Term list) (ca:CL_Term_Term) (R:(num -> 'V) -> (num -> 'V) -> bool).
             CL_Model_CtxOkP L env (FST mp) phi (CL_NestCtx_hiAt ctx 0) Deltaa crest ==>
             CL_Verify_denote (FST mp) env phi (CL_NestCtx_hiAt ctx 0) crest = SOME ca ==>
             CL_Model_Rules_GradedTy L Deltaa ca ==>
             CL_Model_HoleRelA L env (FST mp) phi w ctx [] (CL_NestCtx_hiAt ctx 0) Deltaa R ==>
             CL_Model_PiAccThen L w ctx [] (CL_Model_ResultIdxConst L) nF (CL_NestCtx_hiAt ctx 0) nds R ca)))
Proof
  rpt strip_tac >>
  ‘CL_Model_AccJ L env mp phi w ctx FF
     (CL_PosJ_tele [] (CL_NestCtx_hiAt ctx 0) nF 0 crest ks nds cur)’
    by metis_tac [CL_Model_posD_acc] >>
  fs [CL_Model_AccJ_def] >>
  ‘CL_Model_PiAccThen L w ctx []
     (CL_Model_ResultAt L env (FST mp) phi ctx.nP
        (CL_NestCtx_hiAt ctx 0) (nF + CL_NestCtx_hiAt ctx 0) cur)
     nF (CL_NestCtx_hiAt ctx 0) nds R ca’ by metis_tac [] >>
  irule CL_Model_PiAccThen_mono >> asm_simp_tac (srw_ss()) [] >>
  qexists_tac ‘CL_Model_ResultAt L env (FST mp) phi ctx.nP
                 (CL_NestCtx_hiAt ctx 0) (nF + CL_NestCtx_hiAt ctx 0) cur’ >>
  asm_simp_tac (srw_ss()) [] >> rpt strip_tac >>
  ‘CL_NestCtx_hiAt ctx 0 <= nF + CL_NestCtx_hiAt ctx 0’ by simp [] >>
  metis_tac [CL_Model_resultIdxConst_of_resultAt]
QED
