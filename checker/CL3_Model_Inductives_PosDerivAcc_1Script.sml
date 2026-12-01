Theory CL3_Model_Inductives_PosDerivAcc_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_CheckerBase CLT3_Kernel_Env
  CLT3_Kernel_Inductives_Positivity CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Level
  CLT_Kernel_Name CLT_Model_Env_EnvModel CLT_Model_Rules_Inputs CLT_Model_Rules_Motive CLT_Semantics_Interp
  CLT_Semantics_Sat CLT_SetTheory_Core CLT_Term_Syntax CLT_Verify_Denote CL_T3FEnvOk CL_T3InstancesPairM
  CL_T3PairM CL_T3TeleS CL_T3Triple CLT3_Kernel_Name CLT_Verify_Level CLT_Verify_Shift CLT_Verify_Denote_Lemmas
  CLT_Verify_InferLeaves CLT3_Kernel_Error CL_Model_Rules_Sound_2 CLT3_Kernel_Inductives_FieldTele
  CLT_Term_Subst CL_Verify_Shift_2 CL_Verify_Denote_Lemmas_1 CL_Kernel_Name_1 CLT_Model_Currency
  CL_Verify_Shift_1 CLT_SetTheory_Derive_Empty CL3_Kernel_CheckerBase_1 CL3_Kernel_Inductives_Positivity_1
  CL3_Model_CtxOkP_1 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3
  CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7
  CL3_Model_Env_BlockLfp_8 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3
  CL3_Model_Env_EnvModelM_4 CL3_Model_Inductives_ContSem_1 CL3_Model_Inductives_ContSem_2
  CL3_Model_Inductives_ContSem_3 CL3_Model_Inductives_ContSem_4 CL3_Model_Inductives_ContSem_5
  CL3_Model_Inductives_NestPosAcc_1 CL3_Model_Inductives_NestPosAcc_2 CL3_Model_Inductives_NestPosMono_1
  CL3_Model_Inductives_NestPosMono_2 CL3_Model_Inductives_NestPosMono_3 CL3_Semantics_Inductives_HoleMono_1
  CL3_Semantics_Inductives_HoleMono_2 CL3_Verify_Inductives_PosDeriv_1 CL3_Verify_Inductives_PosDeriv_2
  CL3_Verify_Inductives_PosDeriv_3 CL3_Model_Inductives_ContLeaf_1 CL3_Model_Inductives_ContLeaf_2
  CL3_Model_Inductives_ContLeaf_3 CL3_Model_Inductives_ContLeaf_4 CL3_Model_Inductives_ContLeaf_5
  CL3_Model_Inductives_ContLeaf_6 CL3_Model_Inductives_ContWalk_1 CL3_Model_Inductives_ContWalk_2
  CL3_Model_Inductives_ContWalk_3 CL3_Model_Inductives_ContWalk_4 CL3_Model_Inductives_ContWalk_5
  CL3_Model_Inductives_ContWalk_6 CL3_Model_Inductives_ContWalk_7 CL3_Model_Inductives_ContWalk_8
  CL3_Model_Inductives_ContWalk_9 CL3_Model_Inductives_ContWalk_10 CL3_Model_Inductives_ContWalk_11
  CL3_Model_Inductives_ContWalk_12 CL3_Model_Inductives_ContWalk_13 CL3_Model_Inductives_ContWalk_14
  CL3_Model_Inductives_ContAccFrame_1 CL3_Model_Inductives_ContAccFrame_2 CL3_Model_Inductives_ContAccFrame_3
  CL3_Model_Inductives_ContAccFrame_4 CL3_Model_Inductives_ContAccFrame_5 CL3_Model_Inductives_ContAccFrame_6
  CL3_Model_Inductives_ContAccFrame_7 CL3_Model_Inductives_ContAccFrame_8 CL3_Model_Inductives_ContAccFrame_9
  CL3_Model_Inductives_ContAcc_1 CL3_Kernel_TypeChecker_1 CL3_Verify_InferLeaves_1 CL3_Verify_InferLeaves_2
  CL3_Verify_InferLeaves_3 CL3_Verify_InferLeaves_4 CL3_Verify_InferLeaves_5 CL3_Verify_InferLeaves_6
  CL3_Verify_InferLeaves_7 CL3_Semantics_Inductives_HoleAcc_1 CL3_Semantics_Inductives_HoleAcc_2
  CL3_Semantics_Inductives_HoleAcc_3 CL3_Verify_Rules_Bridge_1 CL3_Model_Inductives_PosDerivMono_1
  CL3_Model_Inductives_PosDerivMono_2 CL3_Model_Inductives_PosDerivMono_3 CL3_Model_Inductives_PosDerivMono_4
  CL3_Model_Inductives_PosDerivMono_5 CL3_Model_Inductives_PosDerivMono_6 CL3_Model_Inductives_PosDerivMono_7
  CL3_Model_Inductives_PosDerivMono_8 CL3_Model_Inductives_PosDerivMono_9 CL3_Model_Inductives_PosDerivMono_10
  CL3_Model_Inductives_PosDerivMono_11 CL3_Model_Inductives_ContFrame_1 CL3_Model_Inductives_ContFrame_2
  CL3_Model_Inductives_ContFrame_3 CL3_Model_Inductives_NestPosAccKit_1 CL3_Model_Inductives_ContN2_1
  CL3_Model_Inductives_ContN2_2 CL3_Model_Inductives_ContN2_3 CL3_Model_Inductives_ContN2_4
  CL3_Model_Inductives_ContN2_5 CL3_Model_Inductives_ContN2_6 CL3_Model_Inductives_ContN2_7
  CL3_Model_Inductives_ContN2_8 CL3_Model_Inductives_ContN2_9 CL3_Model_Inductives_ContN2_10
  CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3
  CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6
  CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9
  CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12
  CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.ContOk  Model_Inductives_PosDerivAcc.lean:73 *)
Definition CL_Model_ContOk_def:
  (CL_Model_ContOk : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list -> (CL_Name -> num) -> num -> CL_NestCtx -> bool)
    (L:'V CL_SetTheory_ops)
    (env:CL_Env)
    (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)
    (phi:CL_Name -> num)
    (w:num)
    (ctx:CL_NestCtx) <=>
    CL_Model_ContCover L env (SND mp) ctx /\ CL_Level_eval phi ctx.sort = w
End

(* Lean: ConLeche.Model.FrameAccJ  Model_Inductives_PosDerivAcc.lean:77 *)
Definition CL_Model_FrameAccJ_def:
  (CL_Model_FrameAccJ : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list -> (CL_Name -> num) -> num -> CL_NestCtx -> CL_NestHole list -> CL_Level list -> CL_Expr list -> (CL_Name # CL_Expr) list -> bool)
    (L:'V CL_SetTheory_ops)
    (env:CL_Env)
    (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)
    (phi:CL_Name -> num)
    (w:num)
    (ctx:CL_NestCtx)
    (prog:CL_NestHole list)
    (us:CL_Level list)
    (ds:CL_Expr list)
    (grp:(CL_Name # CL_Expr) list) <=>
    CL_Model_ContOk L env mp phi w ctx ==>
    (!(D:'V CL_Model_LfpDatum).
       MEM D (SND mp) ==>
       (!(mm:num).
          mm < D.k ==>
          CL_Model_LfpDatum_member D mm = FST (CL_List_headD grp (CL_instInhabitedName, CL_instInhabitedExpr)) ==>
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
                ((?(nP':num) (LL:(CL_ConstantVal # num) list).
                    CL_nestContainer ctx (CL_Model_LfpDatum_member D mm) = SOME (nP', LL) /\ LL <> []) \/
                 ALL_DISTINCT lps) ==>
                (!(Deltah:CL_Term_Term list) (R0:(num -> 'V) -> (num -> 'V) -> bool).
                   CL_Model_HoleRelA L env (FST mp) phi w ctx prog (CL_NestCtx_hiAt ctx (LENGTH prog)) Deltah R0 ==>
                   LENGTH Deltah = CL_NestCtx_hiAt ctx (LENGTH prog) ==>
                   (!(x:CL_Expr).
                      MEM x ds ==>
                      CL_Model_CtxOkP L env (FST mp) phi (CL_NestCtx_hiAt ctx (LENGTH prog)) Deltah x) ==>
                   (!(x:CL_Expr). MEM x ds ==> CL_Expr_LeavesBounded x) ==>
                   ALL_DISTINCT lps /\
                   CL_Model_GrpOk env ctx D (CL_NestCtx_hiAt ctx (LENGTH prog)) us ds grp /\
                   (!(rho:num -> 'V) (rho':num -> 'V).
                      CL_Model_fitRel L R0 D (CL_Level_substFn phi lps us) dsa (CL_NestCtx_hiAt ctx (LENGTH prog)) rho rho' ==>
                      D.w (CL_Level_substFn phi lps us) = w) /\
                   CL_Model_FrameAccOut L w ctx prog (CL_NestCtx_hiAt ctx (LENGTH prog))
                     (CL_Model_fitRel L R0 D (CL_Level_substFn phi lps us) dsa (CL_NestCtx_hiAt ctx (LENGTH prog)))
                     D (CL_Level_substFn phi lps us) dsa (CL_Model_InGrp D grp))))))
End

(* Lean: ConLeche.Model.AccJ  Model_Inductives_PosDerivAcc.lean:106 *)
Definition CL_Model_AccJ_def:
  ((CL_Model_AccJ : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list -> (CL_Name -> num) -> num -> CL_NestCtx -> num -> CL_PosJ -> bool)
     (L:'V CL_SetTheory_ops) (env:CL_Env)
     (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)
     (phi:CL_Name -> num) (w:num) (ctx:CL_NestCtx) (FF:num)
     (CL_PosJ_field prog dep _ e k nff) <=>
     (~CL_NestFieldKind_flat k ==> CL_Model_ContOk L env mp phi w ctx) ==>
     CL_NestCtx_hiAt ctx (LENGTH prog) <= dep ==>
     CL_Model_Rules_Frame dep e ==>
     (!(Deltaa:CL_Term_Term list) (ea:CL_Term_Term) (R:(num -> 'V) -> (num -> 'V) -> bool).
        CL_Model_CtxOkP L env (FST mp) phi dep Deltaa e ==>
        CL_Verify_denote (FST mp) env phi dep e = SOME ea ==>
        CL_Model_Rules_GradedTy L Deltaa ea ==>
        CL_Model_HoleRelA L env (FST mp) phi w ctx prog dep Deltaa R ==>
        CL_Model_AccConcl L w ctx prog dep e nff R ea /\
        CL_Model_OutOk L env (FST mp) phi ctx prog dep Deltaa k nff ea)) /\
  ((CL_Model_AccJ : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list -> (CL_Name -> num) -> num -> CL_NestCtx -> num -> CL_PosJ -> bool)
     (L:'V CL_SetTheory_ops) (env:CL_Env)
     (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)
     (phi:CL_Name -> num) (w:num) (ctx:CL_NestCtx) (FF:num)
     (CL_PosJ_tele prog base nF j cur ks nds res) <=>
     ((?(k:CL_NestFieldKind). MEM k ks /\ ~CL_NestFieldKind_flat k) ==> CL_Model_ContOk L env mp phi w ctx) ==>
     CL_NestCtx_hiAt ctx (LENGTH prog) <= base + j ==>
     CL_Model_Rules_Frame (base + j) cur ==>
     (!(Deltaa:CL_Term_Term list) (ca:CL_Term_Term) (R:(num -> 'V) -> (num -> 'V) -> bool).
        CL_Model_CtxOkP L env (FST mp) phi (base + j) Deltaa cur ==>
        CL_Verify_denote (FST mp) env phi (base + j) cur = SOME ca ==>
        CL_Model_Rules_GradedTy L Deltaa ca ==>
        CL_Model_HoleRelA L env (FST mp) phi w ctx prog (base + j) Deltaa R ==>
        CL_Model_PiAccThen L w ctx prog
          (CL_Model_ResultAt L env (FST mp) phi ctx.nP (CL_NestCtx_hiAt ctx (LENGTH prog)) (base + j + nF) res)
          nF (base + j) nds R ca /\
        CL_Model_OutTele L env (FST mp) phi ctx prog ks nds (base + j) Deltaa ca)) /\
  ((CL_Model_AccJ : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list -> (CL_Name -> num) -> num -> CL_NestCtx -> num -> CL_PosJ -> bool)
     (L:'V CL_SetTheory_ops) (env:CL_Env)
     (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)
     (phi:CL_Name -> num) (w:num) (ctx:CL_NestCtx) (FF:num)
     (CL_PosJ_ctors prog hi us ds names holes cs) <=>
     CL_Model_ContOk L env mp phi w ctx ==>
     CL_NestCtx_hiAt ctx (LENGTH prog) = hi ==>
     (!(Delta:CL_Term_Term list) (R:(num -> 'V) -> (num -> 'V) -> bool).
        CL_Model_HoleRelA L env (FST mp) phi w ctx prog hi Delta R ==>
        (!(Q:CL_ConstantVal # num -> bool).
           (!(x:CL_ConstantVal # num) (crest:CL_Expr).
              Q x ==>
              CL_nestCrest names us ds holes (CL_Expr_instantiateLevelParams (FST x).levelParams us (FST x).type) =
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
              MEM x cs ==>
              CL_Model_CtorWalkedA L env (FST mp) phi w ctx prog hi us ds names holes Delta R x)))) /\
  ((CL_Model_AccJ : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list -> (CL_Name -> num) -> num -> CL_NestCtx -> num -> CL_PosJ -> bool)
     (L:'V CL_SetTheory_ops) (env:CL_Env)
     (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)
     (phi:CL_Name -> num) (w:num) (ctx:CL_NestCtx) (FF:num)
     (CL_PosJ_frame prog us ds grp) <=>
     CL_Model_FrameAccJ L env mp phi w ctx prog us ds grp) /\
  ((CL_Model_AccJ : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list -> (CL_Name -> num) -> num -> CL_NestCtx -> num -> CL_PosJ -> bool)
     (L:'V CL_SetTheory_ops) (env:CL_Env)
     (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)
     (phi:CL_Name -> num) (w:num) (ctx:CL_NestCtx) (FF:num)
     (CL_PosJ_seed _) <=> T)
End

(* Lean: ConLeche.Model.acc_of_whnf  Model_Inductives_PosDerivAcc.lean:146 *)
Theorem CL_Model_acc_of_whnf:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       CL_Model_Rules_RulesInputs L env (FST mp) phi ==>
       (!(FF:num) (dep:num) (e:CL_Expr) (wt:CL_Expr).
          (CL_fueledOps CL_CheckMode_verified FF).whnf env dep e = CL_Except_ok wt ==>
          CL_Model_Rules_Frame dep e ==>
          (!(Deltaa:CL_Term_Term list) (ea:CL_Term_Term) (R:(num -> 'V) -> (num -> 'V) -> bool).
             CL_Model_CtxOkP L env (FST mp) phi dep Deltaa e ==>
             CL_Verify_denote (FST mp) env phi dep e = SOME ea ==>
             CL_Model_Rules_GradedTy L Deltaa ea ==>
             (!(rho:num -> 'V) (rho':num -> 'V).
                R rho rho' ==> CL_Semantics_Sat L Deltaa rho /\ CL_Semantics_Sat L Deltaa rho') ==>
             (!(w:num) (ctx:CL_NestCtx) (prog:CL_NestHole list) (k:CL_NestFieldKind) (nff:CL_Expr).
                (CL_Model_Rules_Frame dep wt ==>
                 CL_Model_CtxOkP L env (FST mp) phi dep Deltaa wt ==>
                 (!(l:num # CL_Expr). MEM l (CL_Expr_fvarLeaves wt) ==> MEM l (CL_Expr_fvarLeaves e)) ==>
                 (!(wa:CL_Term_Term).
                    CL_Verify_denote (FST mp) env phi dep wt = SOME wa ==>
                    CL_Model_Rules_GradedTy L Deltaa wa ==>
                    (!(rho:num -> 'V).
                       CL_Semantics_Sat L Deltaa rho ==>
                       CL_Semantics_interp L rho ea = CL_Semantics_interp L rho wa) ==>
                    CL_Model_AccConcl L w ctx prog dep e nff R wa /\
                    CL_Model_OutOk L env (FST mp) phi ctx prog dep Deltaa k nff wa)) ==>
                CL_Model_AccConcl L w ctx prog dep e nff R ea /\
                CL_Model_OutOk L env (FST mp) phi ctx prog dep Deltaa k nff ea))))
Proof
  rpt strip_tac >>
  fs [CL_fueledOps_def] >>
  `CL_Rules_Red env dep e wt` by metis_tac [CL_Rules_whnf_bridge] >>
  `CL_Model_CtxOk L env (FST mp) phi dep Deltaa e`
    by metis_tac [CL_Model_CtxOkP_toCtxOk] >>
  `CL_Model_Rules_Frame dep wt /\ CL_Model_Rules_LeavesSub wt e /\
   (?wa. CL_Verify_denote (FST mp) env phi dep wt = SOME wa /\
         CL_Model_Rules_GradedTy L Deltaa wa /\
         (!rho. CL_Semantics_Sat L Deltaa rho ==>
                CL_Semantics_interp L rho ea = CL_Semantics_interp L rho wa))`
    by metis_tac [CL_Model_Rules_red_sound_ty] >>
  fs [CL_Model_Rules_LeavesSub_def] >>
  `CL_Model_CtxOkP L env (FST mp) phi dep Deltaa wt`
    by metis_tac [CL_Model_CtxOkP_of_subset] >>
  `CL_Model_AccConcl L w ctx prog dep e nff R wa /\
   CL_Model_OutOk L env (FST mp) phi ctx prog dep Deltaa k nff wa`
    by metis_tac [] >>
  fs [CL_Model_AccConcl_def] >> rpt conj_tac
  >- (simp [CL_Semantics_PtOn_def] >> fs [CL_Semantics_PtOn_def] >> metis_tac [])
  >- (qexists_tac `A` >> simp [] >>
      qpat_x_assum `CL_SetTheory L` (fn h =>
        qpat_x_assum `!rho rho'. R rho rho' ==> _` (fn dom =>
          irule (MP (Q.SPECL [`w`, `CL_Model_HoleQ ctx prog dep`, `R`,
            `CL_Semantics_Sat L Deltaa`] (MATCH_MP CL_Semantics_AccOn_of_eqOn h)) dom) >>
          metis_tac [])))
  >- metis_tac [CL_Model_OutOk_congr_read]
QED

local
  fun open_imp th =
    if is_forall (concl th) then
      open_imp (SPEC (fst (dest_forall (concl th))) th)
    else if is_imp (concl th) then open_imp (UNDISCH th)
    else th
in
  fun acc_inst ss th =
    let val body = open_imp th
        val hs = List.filter (fn h => not (List.exists (aconv h) (hyp th))) (hyp body)
        val prem = list_mk_conj hs
        fun split [_] p = [p]
          | split (_ :: hs) p = CONJUNCT1 p :: split hs (CONJUNCT2 p)
          | split [] _ = []
        val facts = split hs (ASSUME prem)
    in Q.INST ss (DISCH prem (foldl (uncurry PROVE_HYP) body facts)) end
end

(* Lean: ConLeche.Model.frame_accD  Model_Inductives_PosDerivAcc.lean:175 *)
Theorem CL_Model_frame_accD:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       CL_Model_Rules_RulesInputs L env (FST mp) phi ==>
       (!(w:num) (ctx:CL_NestCtx) (FF:num) (prog:CL_NestHole list) (us:CL_Level list) (ds:CL_Expr list) (grp:(CL_Name # CL_Expr) list) (ctors:(CL_ConstantVal # num) list).
          grp <> [] ==>
          ALL_DISTINCT (MAP (\(x:CL_Name # CL_Expr). FST x) grp) ==>
          (!(p:CL_Name # CL_Expr).
             MEM p grp ==>
             (?(nI:num).
                CL_nestInstType_CheckM ctx (CL_fueledOps CL_CheckMode_verified FF) env (CL_NestCtx_hiAt ctx (LENGTH prog))
                  (<| cname := FST p ; lvls := us ; ds := ds |> : CL_NestKey) = CL_Except_ok (nI, SND p))) ==>
          MAP (\(x:CL_Name # CL_Expr). FST x) grp = FST (CL_List_headD grp (CL_instInhabitedName, CL_instInhabitedExpr)) :: CL_nestFrameMates ctx (FST (CL_List_headD grp (CL_instInhabitedName, CL_instInhabitedExpr))) ==>
          CL_groupCtors ctx (LENGTH ds) (MAP (\(x:CL_Name # CL_Expr). FST x) grp) = SOME ctors ==>
          (!(p:CL_Name # CL_Expr).
             MEM p grp ==>
             CL_familyKeyCheck_CheckM (CL_fueledOps CL_CheckMode_verified FF) env ctx.findQ (CL_NestCtx_hiAt ctx (LENGTH prog)) (FST p) us ds = CL_Except_ok ()) ==>
          (!(ts:CL_PosTree list).
             CL_PosD (CL_fueledOps CL_CheckMode_verified FF) env ctx
               (CL_PosJ_ctors (REVERSE (CL_grpNews us ds (CL_NestCtx_hiAt ctx (LENGTH prog)) grp) ++ prog) ((CL_NestCtx_hiAt ctx (LENGTH prog)) + LENGTH grp) us ds (MAP (\(x:CL_Name # CL_Expr). FST x) grp) (CL_grpHoles (CL_NestCtx_hiAt ctx (LENGTH prog)) grp) ctors) ts ==>
             CL_Model_AccJ L env mp phi w ctx FF
               (CL_PosJ_ctors (REVERSE (CL_grpNews us ds (CL_NestCtx_hiAt ctx (LENGTH prog)) grp) ++ prog) ((CL_NestCtx_hiAt ctx (LENGTH prog)) + LENGTH grp) us ds (MAP (\(x:CL_Name # CL_Expr). FST x) grp) (CL_grpHoles (CL_NestCtx_hiAt ctx (LENGTH prog)) grp) ctors) ==>
             CL_Model_FrameAccJ L env mp phi w ctx prog us ds grp)))
Proof
  PURE_REWRITE_TAC [CL_Model_FrameAccJ_def, CL_Model_AccJ_def] >>
  rpt (gen_tac ORELSE disch_tac) >>
  `CL_Model_ContCover L env (SND mp) ctx /\ CL_Level_eval phi ctx.sort = w`
    by fs [CL_Model_ContOk_def] >>
  `CL_Model_GrpOk env ctx D (CL_NestCtx_hiAt ctx (LENGTH prog)) us ds grp`
    by (match_mp_tac (acc_inst [] CL_Model_frame_grpOk) >> simp []) >>
  `CL_Model_GrpWf env ctx D (CL_NestCtx_hiAt ctx (LENGTH prog)) us ds grp`
    by fs [CL_Model_GrpOk_def] >>
  `ALL_DISTINCT D.names` by
    metis_tac [CL_Model_ContCover_def, CL_Model_ContBlockOk_def] >>
  `LENGTH D.names = D.k` by metis_tac [CL_Model_lfp_namesLen] >>
  `(!n. ctx.findQ n = CL_Env_findQ env n)` by fs [CL_Model_ContCover_def] >>
  `MEM (CL_Model_LfpDatum_member D mm) (MAP (\x. FST x) grp)` by
    (qpat_x_assum `MAP (\x. FST x) grp = _` (fn th => ONCE_REWRITE_TAC [th]) >> fs []) >>
  `(!x. MEM x ctors ==> CL_Name_nodup (FST x).levelParams)` by
    (drule CL_Model_posD_ctors_nodup >> simp []) >>
  `ALL_DISTINCT lps` by
    (match_mp_tac (acc_inst [`nPc` |-> `LENGTH (ds:CL_Expr list)`] CL_Model_frame_lps_nodup) >> simp []) >>
  `CL_NestCtx_hiAt ctx (LENGTH (REVERSE (CL_grpNews us ds
       (CL_NestCtx_hiAt ctx (LENGTH prog)) grp) ++ prog)) =
     CL_NestCtx_hiAt ctx (LENGTH prog) + LENGTH grp` by
    (simp [CL_grpNews_def, CL_NestCtx_hiAt_def] >> decide_tac) >>
  simp [] >> conj_tac
  >- (rpt gen_tac >> simp [CL_Model_fitRel_def] >> strip_tac >>
      `CL_Semantics_Sat L Deltah rho` by
        (qpat_x_assum `CL_Model_HoleRelA _ _ _ _ _ _ _ _ _ _`
          (mp_tac o REWRITE_RULE [CL_Model_HoleRelA_def]) >> metis_tac []) >>
      `D.w (CL_Level_substFn phi lps us) = CL_Level_eval phi ctx.sort` suffices_by fs [] >>
      match_mp_tac (acc_inst [`hi` |-> `CL_NestCtx_hiAt ctx (LENGTH (prog:CL_NestHole list))`,
          `mp` |-> `mp`, `env` |-> `env`, `grp` |-> `grp`, `ctx` |-> `ctx`,
          `ds` |-> `ds`, `dsa` |-> `dsa`, `Deltah` |-> `Deltah`, `rho` |-> `rho`]
          CL_Model_grp_sort) >> asm_rewrite_tac [])
  >- (match_mp_tac (acc_inst [`hi` |-> `CL_NestCtx_hiAt ctx (LENGTH (prog:CL_NestHole list))`, `Deltah` |-> `Deltah`, `FF` |-> `FF`, `ctors` |-> `ctors`, `mp` |-> `mp`, `env` |-> `env`, `phi` |-> `phi`, `lps` |-> `lps`, `us` |-> `us`, `ds` |-> `ds`]
          CL_Model_frameIterAcc) >>
      fs [CL_Model_ContCover_def, CL_Model_ContBlockOk_def] >>
      qpat_x_assum `!Delta R. CL_Model_HoleRelA _ _ _ _ _ _ _ _ Delta R ==> _`
        mp_tac >> simp [])
QED

(* Lean: ConLeche.Model.contNew_accD  Model_Inductives_PosDerivAcc.lean:220 *)
Theorem CL_Model_contNew_accD:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(w:num) (FF:num) (ctx:CL_NestCtx).
          CL_Model_ContOk L env mp phi w ctx ==>
          (!(prog:CL_NestHole list) (dep:num).
             CL_NestCtx_hiAt ctx (LENGTH prog) <= dep ==>
             (!(D:'V CL_Model_LfpDatum).
                MEM D (SND mp) ==>
                (!(mm:num).
                   mm < D.k ==>
                   (!(lps:CL_Name list).
                      (!(mm':num).
                         mm' < D.k ==>
                         (?(cv:CL_ConstantVal) (caps:CL_IndCaps).
                            CL_Env_findQ env (CL_Model_LfpDatum_member D mm') = SOME (CL_ConstantInfo_indInfo cv caps) /\
                            cv.levelParams = lps)) ==>
                      (!(us:CL_Level list).
                         LENGTH us = LENGTH lps ==>
                         (!(ds:CL_Expr list) (is:CL_Expr list).
                            (!(x:CL_Expr).
                               MEM x ds ==>
                               CL_Expr_WScoped (CL_NestCtx_hiAt ctx (LENGTH prog)) x /\ CL_Expr_looseBVarsBounded 0 x) ==>
                            (!(x:CL_Expr). MEM x ds ==> CL_Expr_LeavesBounded x) ==>
                            (!(psi:CL_Name -> num). LENGTH (D.params psi) = LENGTH ds) ==>
                            ((?(L':(CL_ConstantVal # num) list).
                                CL_nestContainer ctx (CL_Model_LfpDatum_member D mm) = SOME (LENGTH ds, L') /\ L' <> []) \/
                             ALL_DISTINCT lps) ==>
                            (!(wa:CL_Term_Term).
                               CL_Verify_denote (FST mp) env phi dep (CL_Expr_mkAppN (CL_Expr_const (CL_Model_LfpDatum_member D mm) us) (ds ++ is)) = SOME wa ==>
                               (!(Deltaa:CL_Term_Term list) (R:(num -> 'V) -> (num -> 'V) -> bool).
                                  CL_Model_CtxOkP L env (FST mp) phi dep Deltaa (CL_Expr_mkAppN (CL_Expr_const (CL_Model_LfpDatum_member D mm) us) (ds ++ is)) ==>
                                  CL_Model_Rules_GradedTy L Deltaa wa ==>
                                  CL_Model_HoleRelA L env (FST mp) phi w ctx prog dep Deltaa R ==>
                                  (!(isa:CL_Term_Term list).
                                     CL_Verify_DenoteSpine (FST mp) env phi dep is isa ==>
                                     (!(v:CL_Term_Term). MEM v isa ==> CL_Semantics_ConstOn L R v)) ==>
                                  (!(nI:num) (cty:CL_Expr).
                                     CL_nestInstType_CheckM ctx (CL_fueledOps CL_CheckMode_verified FF) env (CL_NestCtx_hiAt ctx (LENGTH prog))
                                       (<| cname := CL_Model_LfpDatum_member D mm ; lvls := us ; ds := ds |> : CL_NestKey) =
                                       CL_Except_ok (nI, cty) ==>
                                     LENGTH is = nI ==>
                                     (!(grp:(CL_Name # CL_Expr) list).
                                        CL_Model_LfpDatum_member D mm = FST (CL_List_headD grp (CL_instInhabitedName, CL_instInhabitedExpr)) ==>
                                        CL_Model_FrameAccJ L env mp phi w ctx prog us ds grp ==>
                                        CL_Model_AccConcl L w ctx prog dep (CL_Expr_mkAppN (CL_Expr_const (CL_Model_LfpDatum_member D mm) us) (ds ++ is)) (CL_Expr_mkAppN (CL_Expr_const (CL_Model_LfpDatum_member D mm) us) (ds ++ is)) R wa))))))))))))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  qabbrev_tac `b = CL_NestCtx_hiAt ctx (LENGTH prog)` >>
  `CL_Model_ContCover L env (SND mp) ctx` by fs [CL_Model_ContOk_def] >>
  `?cv caps. CL_Env_findQ env (CL_Model_LfpDatum_member D mm) =
      SOME (CL_ConstantInfo_indInfo cv caps) /\ cv.levelParams = lps`
    by metis_tac [] >>
  `?vs1. CL_Verify_DenoteSpine (FST mp) env phi dep ds vs1` by
    (drule CL_Verify_denote_mkAppN_inv >> strip_tac >>
     drule CL_Model_DenoteSpine_split >> metis_tac []) >>
  `!x. MEM x ds ==> CL_Expr_WScoped b x` by metis_tac [] >>
  `?dsa. CL_Verify_DenoteSpine (FST mp) env phi b ds dsa` by
    metis_tac [CL_Model_DenoteSpine_unlift] >>
  `CL_Model_HoleRelA L env (FST mp) phi w ctx prog b
      (DROP (dep - b) Deltaa) (CL_Semantics_FrameRel_drop R (dep - b))` by
    (qunabbrev_tac `b` >> metis_tac [CL_Model_HoleRelA_drop, LESS_EQ_REFL]) >>
  `LENGTH Deltaa = dep` by fs [CL_Model_CtxOkP_def] >>
  `LENGTH (DROP (dep - b) Deltaa) = b` by (simp [LENGTH_DROP] >> decide_tac) >>
  `!x. MEM x ds ==> CL_Model_CtxOkP L env (FST mp) phi b (DROP (dep-b) Deltaa) x` by
    (rpt strip_tac >>
     `!l. MEM l (CL_Expr_fvarLeaves x) ==>
        MEM l (CL_Expr_fvarLeaves (CL_Expr_mkAppN (CL_Expr_const
          (CL_Model_LfpDatum_member D mm) us) (ds ++ is))) /\ FST l < b` by
       metis_tac [CL_Model_leaves_mkAppN_arg, MEM_APPEND, CL_Expr_fvarLeaves_lt_of_wscoped] >>
     metis_tac [CL_Model_CtxOkP_drop]) >>
  `LENGTH (D.ids mm (CL_Level_substFn phi cv.levelParams us)) = nI` by
    (match_mp_tac (acc_inst [`hi` |-> `b`] CL_Model_ContCover_idsLen) >> simp []) >>
  `CL_Model_GrpOk env ctx D b us ds grp /\
   (!rho rho'. CL_Model_fitRel L (CL_Semantics_FrameRel_drop R (dep-b)) D
      (CL_Level_substFn phi lps us) dsa b rho rho' ==>
      D.w (CL_Level_substFn phi lps us) = w) /\
   CL_Model_FrameAccOut L w ctx prog b
     (CL_Model_fitRel L (CL_Semantics_FrameRel_drop R (dep-b)) D
       (CL_Level_substFn phi lps us) dsa b) D (CL_Level_substFn phi lps us) dsa
     (CL_Model_InGrp D grp)` by
    (qunabbrev_tac `b` >>
     qpat_x_assum `CL_Model_FrameAccJ _ _ _ _ _ _ _ _ _ _`
       (mp_tac o acc_inst
         [`Deltah` |-> `DROP (dep - CL_NestCtx_hiAt ctx (LENGTH prog)) (Deltaa:CL_Term_Term list)`,
          `R0` |-> `CL_Semantics_FrameRel_drop R (dep - CL_NestCtx_hiAt ctx (LENGTH prog))`] o
        REWRITE_RULE [CL_Model_FrameAccJ_def]) >> simp [] >> metis_tac []) >>
  `CL_Model_InGrp D grp mm` by
    (fs [CL_Model_InGrp_def, CL_Model_GrpOk_def] >> Cases_on `grp` >>
     fs [CL_List_headD_def]) >>
  match_mp_tac (acc_inst [`G` |-> `CL_Model_InGrp D grp`] CL_Model_accConcl_of_frameAccOut) >>
  simp [] >> rpt conj_tac >> first_assum ACCEPT_TAC
QED

(* Lean: ConLeche.Model.keyAcc_of_frameD  Model_Inductives_PosDerivAcc.lean:277 *)
Theorem CL_Model_keyAcc_of_frameD:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(w:num) (ctx:CL_NestCtx).
          CL_Model_ContOk L env mp phi w ctx ==>
          (!(FF:num) (key:CL_NestKey) (prog':CL_NestHole list) (grp:(CL_Name # CL_Expr) list).
             CL_ProgScoped ctx prog' ==>
             MEM key.cname (MAP (\(x:CL_Name # CL_Expr). FST x) grp) ==>
             (!(ts:CL_PosTree list).
                CL_PosD (CL_fueledOps CL_CheckMode_verified FF) env ctx (CL_PosJ_frame prog' key.lvls key.ds grp) ts ==>
                CL_Model_FrameAccJ L env mp phi w ctx prog' key.lvls key.ds grp ==>
                (!(x:CL_Expr). MEM x key.ds ==> CL_Expr_WScoped (CL_NestCtx_hiAt ctx 0) x /\ CL_Expr_looseBVarsBounded 0 x) ==>
                (!(x:CL_Expr). MEM x key.ds ==> CL_Expr_LeavesBounded x) ==>
                CL_Model_KeyAcc L env mp phi w ctx key))))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  `CL_Model_ContCover L env (SND mp) ctx` by fs [CL_Model_ContOk_def] >>
  mp_tac (acc_inst [] CL_Model_frame_keyBlock) >> simp [] >> strip_tac >>
  rw [CL_Model_KeyAcc_def] >> qexists_tac `D` >> simp [] >> qexists_tac `mm` >> simp [] >>
  rpt (gen_tac ORELSE disch_tac) >>
  `cv.levelParams = lps` by metis_tac [] >> simp [] >>
  rpt (gen_tac ORELSE disch_tac) >>
  qabbrev_tac `h = CL_NestCtx_hiAt ctx 0` >>
  qabbrev_tac `b = CL_NestCtx_hiAt ctx (LENGTH prog')` >>
  `b = h + LENGTH prog'` by
    (qunabbrev_tac `b` >> qunabbrev_tac `h` >> simp [CL_NestCtx_hiAt_def]) >>
  `h <= b /\ b - h = LENGTH prog'` by decide_tac >>
  qabbrev_tac `Delta = REPLICATE (LENGTH prog') (CL_Term_Term_sort 0) ++ Delta0` >>
  qabbrev_tac `ex = CL_Semantics_consList (REPLICATE (LENGTH prog') (CL_SetTheory_empty L))` >>
  qabbrev_tac `R0 = \sigma sigma'. ?rho rho'. R00 rho rho' /\
      sigma = ex rho /\ sigma' = ex rho'` >>
  qabbrev_tac `dsaL = MAP (\x. CL_Term_Term_liftN (LENGTH prog') x 0) dsa` >>
  `CL_Model_HoleRelA L env (FST mp) phi w ctx prog' b Delta R0` by
    (qunabbrev_tac `b` >> qunabbrev_tac `h` >> qunabbrev_tac `Delta` >>
     qunabbrev_tac `R0` >> qunabbrev_tac `ex` >> fs [CL_ProgScoped_def] >>
     irule CL_Model_HoleRelA_extendEmpty >> simp [] >> metis_tac []) >>
  `LENGTH Delta = b` by (qunabbrev_tac `Delta` >> simp [] >> decide_tac) >>
  `!x. MEM x key.ds ==> CL_Expr_WScoped h x` by metis_tac [] >>
  `!x. MEM x key.ds ==> CL_Expr_WScoped b x /\ CL_Expr_looseBVarsBounded 0 x` by
    metis_tac [CL_Expr_WScoped_mono] >>
  `CL_Verify_DenoteSpine (FST mp) env phi b key.ds dsaL` by
    (qunabbrev_tac `dsaL` >> `LENGTH prog' = b - h` by decide_tac >>
     pop_assum (fn th => ONCE_REWRITE_TAC [th]) >> metis_tac [CL_Model_DenoteSpine_lift]) >>
  `!x. MEM x key.ds ==> CL_Model_CtxOkP L env (FST mp) phi b Delta x` by
    (rpt strip_tac >> qunabbrev_tac `Delta` >>
     `CL_Model_CtxOkP L env (FST mp) phi h Delta0 x` by metis_tac [] >>
     `CL_Model_CtxOkP L env (FST mp) phi (h + LENGTH prog')
         (REPLICATE (LENGTH prog') (CL_Term_Term_sort 0) ++ Delta0) x` by
       (irule CL_Model_CtxOkP_extend >> fs [CL_Model_CtxOkP_def] >> metis_tac []) >>
     metis_tac []) >>
  qabbrev_tac `psi = CL_Level_substFn phi lps key.lvls` >>
  `LENGTH (D.params psi) = LENGTH key.ds` by metis_tac [] >>
  `LENGTH key.lvls = LENGTH lps` by metis_tac [] >>
  `(!rho rho'. CL_Model_fitRel L R0 D psi dsaL b rho rho' ==> D.w psi = w) /\
   CL_Model_FrameAccOut L w ctx prog' b (CL_Model_fitRel L R0 D psi dsaL b)
     D psi dsaL (CL_Model_InGrp D grp)` by
    (qunabbrev_tac `psi` >> qunabbrev_tac `b` >>
     qpat_x_assum `CL_Model_FrameAccJ _ _ _ _ _ _ _ _ _ _`
       (mp_tac o acc_inst [`mm` |-> `mm0`, `dsa` |-> `dsaL`, `Deltah` |-> `Delta`] o
        REWRITE_RULE [CL_Model_FrameAccJ_def]) >> simp [] >> metis_tac []) >>
  `!rho. CL_Model_keyFrame L dsaL b (ex rho) = CL_Model_keyFrame L dsa h rho` by
    (qunabbrev_tac `dsaL` >> qunabbrev_tac `ex` >>
     qpat_x_assum `b = h + _` SUBST1_TAC >>
     metis_tac [SIMP_RULE (srw_ss()) [LENGTH_REPLICATE]
       (Q.SPECL [`dsa`, `h`, `REPLICATE (LENGTH prog') (CL_SetTheory_empty L)`]
          (UNDISCH (Q.SPEC `L` CL_Model_keyFrame_lift)))]) >>
  `(!rho rho'. CL_Model_fitRel L R00 D psi dsa h rho rho' ==>
     CL_Model_fitRel L R0 D psi dsaL b (ex rho) (ex rho'))` by
    (simp [CL_Model_fitRel_def, CL_Model_KeyFit_def, Abbr `R0`] >> metis_tac []) >>
  `CL_Model_FrameAccOut L w ctx prog' b (CL_Model_fitRel L R0 D psi dsaL b)
     D psi dsaL (\c. c = mm)` by
    (match_mp_tac (acc_inst [`G` |-> `CL_Model_InGrp D grp`] CL_Model_FrameAccOut_mono) >> simp []) >>
  conj_tac
  >- (rpt strip_tac >> metis_tac [])
  >- (qunabbrev_tac `b` >> qunabbrev_tac `h` >> qunabbrev_tac `R0` >>
      qunabbrev_tac `ex` >> qunabbrev_tac `dsaL` >>
      match_mp_tac (acc_inst [`prog` |-> `prog'`] CL_Model_frameAccOut_unextend) >> simp [])
QED
