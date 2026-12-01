Theory CL3_Model_Inductives_PosDerivMono_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_CheckerBase CLT3_Kernel_Inductives_Positivity
  CLT3_Kernel_Level CLT3_Kernel_Name CLT_Kernel_Basis_Names CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps
  CLT_Kernel_Name CLT_Model_Env_EnvModel CLT_SetTheory_Core CLT_Term_Syntax CLT3_Kernel_Env CLT3_Kernel_ExprOps
  CLT_Kernel_Level CLT_Model_Rules_Inputs CLT_Model_Rules_Motive CLT_Semantics_Sat CLT_SetTheory_Derive_LfpFam
  CLT_Verify_Denote CLT_Verify_Denote_Lemmas CLT_Verify_InferLeaves CLT_Verify_Level CLT_Verify_Shift
  CL3_Kernel_Inductives_Positivity_1 CL3_Model_Inductives_NestPosMono_1 CL3_Model_Inductives_NestPosMono_2
  CL3_Model_Inductives_NestPosMono_3 CL3_Semantics_Inductives_HoleMono_1 CL3_Semantics_Inductives_HoleMono_2
  CL3_Verify_Inductives_PosDeriv_1 CL3_Verify_Inductives_PosDeriv_3 CL3_Kernel_CheckerBase_1
  CL3_Kernel_TypeChecker_1 CL3_Model_CtxOkP_1 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2
  CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6
  CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_Inductives_ContLeaf_1
  CL3_Model_Inductives_ContLeaf_2 CL3_Model_Inductives_ContLeaf_3 CL3_Model_Inductives_ContLeaf_5
  CL3_Model_Inductives_ContLeaf_6 CL3_Model_Inductives_ContN2_1 CL3_Model_Inductives_ContN2_2
  CL3_Model_Inductives_ContN2_3 CL3_Model_Inductives_ContN2_4 CL3_Model_Inductives_ContN2_5
  CL3_Model_Inductives_ContN2_6 CL3_Model_Inductives_ContN2_7 CL3_Model_Inductives_ContN2_8
  CL3_Model_Inductives_ContN2_9 CL3_Model_Inductives_ContN2_10 CL3_Model_Inductives_ContSem_1
  CL3_Model_Inductives_ContSem_2 CL3_Model_Inductives_ContSem_3 CL3_Model_Inductives_ContSem_4
  CL3_Model_Inductives_ContSem_5 CL3_Model_Inductives_ContWalk_1 CL3_Model_Inductives_ContWalk_2
  CL3_Model_Inductives_ContWalk_3 CL3_Model_Inductives_ContWalk_4 CL3_Model_Inductives_ContWalk_5
  CL3_Model_Inductives_ContWalk_6 CL3_Model_Inductives_ContWalk_7 CL3_Model_Inductives_ContWalk_8
  CL3_Model_Inductives_ContWalk_9 CL3_Model_Inductives_ContWalk_10 CL3_Model_Inductives_ContWalk_11
  CL3_Model_Inductives_ContWalk_12 CL3_Model_Inductives_ContWalk_13 CL3_Model_Inductives_ContWalk_14
  CL3_Model_Inductives_PosDerivMono_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.FrameMono  Model_Inductives_PosDerivMono.lean:84 *)
Definition CL_Model_FrameMono_def:
  (CL_Model_FrameMono : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list -> (CL_Name -> num) -> CL_NestCtx -> CL_NestHole list -> CL_Level list -> CL_Expr list -> (CL_Name # CL_Expr) list -> bool)
    (L:'V CL_SetTheory_ops)
    (env:CL_Env)
    (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)
    (phi:CL_Name -> num)
    (ctx:CL_NestCtx)
    (prog:CL_NestHole list)
    (us:CL_Level list)
    (ds:CL_Expr list)
    (grp:(CL_Name # CL_Expr) list) <=>
    CL_Model_ContCover L env (SND mp) ctx ==>
    (!(D:'V CL_Model_LfpDatum).
       MEM D (SND mp) ==>
       (!(mm:num).
          mm < D.k ==>
          CL_Model_LfpDatum_member D mm =
            FST (CL_List_headD grp (CL_instInhabitedName, CL_instInhabitedExpr)) ==>
          (!(lps:CL_Name list).
             (!(mm':num).
                mm' < D.k ==>
                (?(cv:CL_ConstantVal) (caps:CL_IndCaps).
                   CL_Env_findQ env (CL_Model_LfpDatum_member D mm') =
                     SOME (CL_ConstantInfo_indInfo cv caps) /\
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
                (!(Deltah:CL_Term_Term list) (R0:(num -> 'V) -> (num -> 'V) -> bool).
                   CL_Model_HoleRel L env (FST mp) phi ctx prog (CL_NestCtx_hiAt ctx (LENGTH prog)) Deltah
                     R0 ==>
                   LENGTH Deltah = CL_NestCtx_hiAt ctx (LENGTH prog) ==>
                   (!(x:CL_Expr).
                      MEM x ds ==>
                      CL_Model_CtxOkP L env (FST mp) phi (CL_NestCtx_hiAt ctx (LENGTH prog)) Deltah x) ==>
                   (!(x:CL_Expr). MEM x ds ==> CL_Expr_LeavesBounded x) ==>
                   ALL_DISTINCT lps /\
                   CL_Model_GrpOk env ctx D (CL_NestCtx_hiAt ctx (LENGTH prog)) us ds grp /\
                   (!(rho:num -> 'V) (rho':num -> 'V).
                      R0 rho rho' ==>
                      CL_Model_KeyFit L D (CL_Level_substFn phi lps us) dsa
                        (CL_NestCtx_hiAt ctx (LENGTH prog))
                        rho ==>
                      CL_Model_KeyFit L D (CL_Level_substFn phi lps us) dsa
                        (CL_NestCtx_hiAt ctx (LENGTH prog))
                        rho' ==>
                      (!(c:num).
                         CL_Model_InGrp D grp c ==>
                         CL_SetTheory_FamLe L
                           (CL_Model_LfpDatum_idx L D (CL_Level_substFn phi lps us)
                              (CL_Model_keyFrame L dsa (CL_NestCtx_hiAt ctx (LENGTH prog)) rho)
                              c)
                           (CL_Model_LfpDatum_carrier L D (CL_Level_substFn phi lps us)
                              (CL_Model_keyFrame L dsa (CL_NestCtx_hiAt ctx (LENGTH prog)) rho)
                              c)
                           (CL_Model_LfpDatum_carrier L D (CL_Level_substFn phi lps us)
                              (CL_Model_keyFrame L dsa (CL_NestCtx_hiAt ctx (LENGTH prog)) rho')
                              c))) /\
                   (!(rho:num -> 'V) (rho':num -> 'V).
                      R0 rho rho' ==>
                      CL_Model_KeyFit L D (CL_Level_substFn phi lps us) dsa
                        (CL_NestCtx_hiAt ctx (LENGTH prog))
                        rho ==>
                      CL_Model_KeyFit L D (CL_Level_substFn phi lps us) dsa
                        (CL_NestCtx_hiAt ctx (LENGTH prog))
                        rho' ==>
                      (!(g:num).
                         CL_Model_InGrp D grp g ==>
                         (!(t:'V) (j:num) (fs:'V list).
                            CL_Model_LfpDatum_HFits L D (CL_Level_substFn phi lps us)
                              (CL_Model_keyFrame L dsa (CL_NestCtx_hiAt ctx (LENGTH prog)) rho)
                              (CL_Model_grpTuple L D (CL_Level_substFn phi lps us) grp
                                 (CL_Model_keyFrame L dsa (CL_NestCtx_hiAt ctx (LENGTH prog)) rho)
                                 (CL_Model_keyFrame L dsa (CL_NestCtx_hiAt ctx (LENGTH prog)) rho'))
                              t
                              g
                              j
                              fs ==>
                            CL_Model_LfpDatum_HFits L D (CL_Level_substFn phi lps us)
                              (CL_Model_keyFrame L dsa (CL_NestCtx_hiAt ctx (LENGTH prog)) rho')
                              (CL_Model_LfpDatum_carrier L D (CL_Level_substFn phi lps us)
                                 (CL_Model_keyFrame L dsa (CL_NestCtx_hiAt ctx (LENGTH prog)) rho'))
                              t
                              g
                              j
                              fs))))))))
End

(* Lean: ConLeche.Model.MonoJ  Model_Inductives_PosDerivMono.lean:118 *)
Definition CL_Model_MonoJ_def:
  ((CL_Model_MonoJ : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list -> (CL_Name -> num) -> CL_NestCtx -> num -> CL_PosJ -> bool)
     (L:'V CL_SetTheory_ops)
     (env:CL_Env)
     (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)
     (phi:CL_Name -> num)
     (ctx:CL_NestCtx)
     (FF:num)
     (CL_PosJ_field prog dep _ e k _) <=>
     (~CL_NestFieldKind_flat k ==> CL_Model_ContCover L env (SND mp) ctx) ==>
     CL_NestCtx_hiAt ctx (LENGTH prog) <= dep ==>
     CL_Model_Rules_Frame dep e ==>
     (!(Deltaa:CL_Term_Term list) (ea:CL_Term_Term) (R:(num -> 'V) -> (num -> 'V) -> bool).
        CL_Model_CtxOkP L env (FST mp) phi dep Deltaa e ==>
        CL_Verify_denote (FST mp) env phi dep e = SOME ea ==>
        CL_Model_Rules_GradedTy L Deltaa ea ==>
        CL_Model_HoleRel L env (FST mp) phi ctx prog dep Deltaa R ==>
        CL_Semantics_MonoOn L R ea)) /\
  ((CL_Model_MonoJ : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list -> (CL_Name -> num) -> CL_NestCtx -> num -> CL_PosJ -> bool)
     (L:'V CL_SetTheory_ops)
     (env:CL_Env)
     (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)
     (phi:CL_Name -> num)
     (ctx:CL_NestCtx)
     (FF:num)
     (CL_PosJ_tele prog base nF j cur ks _ res) <=>
     ((?(k:CL_NestFieldKind). MEM k ks /\ ~CL_NestFieldKind_flat k) ==>
      CL_Model_ContCover L env (SND mp) ctx) ==>
     CL_NestCtx_hiAt ctx (LENGTH prog) <= base + j ==>
     CL_Model_Rules_Frame (base + j) cur ==>
     (!(Deltaa:CL_Term_Term list) (ca:CL_Term_Term) (R:(num -> 'V) -> (num -> 'V) -> bool).
        CL_Model_CtxOkP L env (FST mp) phi (base + j) Deltaa cur ==>
        CL_Verify_denote (FST mp) env phi (base + j) cur = SOME ca ==>
        CL_Model_Rules_GradedTy L Deltaa ca ==>
        CL_Model_HoleRel L env (FST mp) phi ctx prog (base + j) Deltaa R ==>
        CL_Model_PiPosThen L
          (CL_Model_ResultAt L env (FST mp) phi ctx.nP (CL_NestCtx_hiAt ctx (LENGTH prog)) (base + j + nF)
             res)
          nF
          R
          ca)) /\
  ((CL_Model_MonoJ : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list -> (CL_Name -> num) -> CL_NestCtx -> num -> CL_PosJ -> bool)
     (L:'V CL_SetTheory_ops)
     (env:CL_Env)
     (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)
     (phi:CL_Name -> num)
     (ctx:CL_NestCtx)
     (FF:num)
     (CL_PosJ_ctors prog hi us ds names holes cs) <=>
     CL_Model_ContCover L env (SND mp) ctx ==>
     CL_NestCtx_hiAt ctx (LENGTH prog) = hi ==>
     (!(Delta:CL_Term_Term list) (R:(num -> 'V) -> (num -> 'V) -> bool).
        CL_Model_HoleRel L env (FST mp) phi ctx prog hi Delta R ==>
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
                 CL_Model_CtxOkP L env (FST mp) phi hi Delta crest /\
                 CL_Verify_denote (FST mp) env phi hi crest = SOME ca /\
                 CL_Model_Rules_GradedTy L Delta ca)) ==>
           (!(x:CL_ConstantVal # num). MEM x cs ==> Q x) ==>
           (!(x:CL_ConstantVal # num).
              MEM x cs ==> CL_Model_CtorWalked L env (FST mp) phi ctx hi us ds names holes R x)))) /\
  ((CL_Model_MonoJ : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list -> (CL_Name -> num) -> CL_NestCtx -> num -> CL_PosJ -> bool)
     (L:'V CL_SetTheory_ops)
     (env:CL_Env)
     (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)
     (phi:CL_Name -> num)
     (ctx:CL_NestCtx)
     (FF:num)
     (CL_PosJ_frame prog us ds grp) <=>
     CL_Model_FrameMono L env mp phi ctx prog us ds grp) /\
  ((CL_Model_MonoJ : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list -> (CL_Name -> num) -> CL_NestCtx -> num -> CL_PosJ -> bool)
     (L:'V CL_SetTheory_ops)
     (env:CL_Env)
     (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)
     (phi:CL_Name -> num)
     (ctx:CL_NestCtx)
     (FF:num)
     (CL_PosJ_seed _) <=>
     T)
End
