Theory CL3_Model_Inductives_TargetNodeCalls_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_CheckerBase CLT3_Kernel_Inductives_BlockShape
  CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Inductives_RecCheck CLT_Kernel_Env CLT_Kernel_Expr
  CLT_Kernel_Name CLT_SetTheory_Core CLT_SetTheory_Derive_LfpTuple CLT_Verify_Shift CL_Verify_Subst_1
  CLT_Model_Env_EnvModel CLT_SetTheory_Derive_Pt CLT_Term_Syntax CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM
  CL_T3TeleS CL_T3Triple CL_Verify_Shift_1 CLT3_Kernel_Error CLT3_Kernel_Name CLT3_Kernel_Env
  CLT_Kernel_ExprOps CLT3_Kernel_ExprOps CL3_Kernel_Inductives_Positivity_1
  CL3_Model_Inductives_BlockHoleRead_1 CL3_Model_Inductives_BlockHoleRead_2
  CL3_Model_Inductives_TargetCallTie_1 CL3_Model_Inductives_TargetNodeRb_1
  CL3_Verify_Inductives_ClassMatchRun_1 CL3_Verify_Inductives_ClassMatchRun_2 CL3_Verify_Inductives_PosDeriv_1
  CL3_Verify_Inductives_PosDeriv_2 CL3_Verify_Inductives_PosDeriv_3 CL3_Verify_Inductives_PosNodes_1
  CL3_Verify_SubstFvars_1 CL3_Verify_SubstFvars_2 CL3_Verify_SubstFvars_3 CL3_Model_Env_BlockLfp_1
  CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5
  CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_Inductives_BlockRep_1
  CL3_Model_Inductives_BlockRep_2 CL3_Model_Inductives_BlockRep_3 CL3_Model_Inductives_BlockRep_4
  CL3_Model_Inductives_BlockRep_5 CL3_Model_Inductives_NestPosMono_1 CL3_Model_Inductives_NestPosMono_2
  CL3_Model_Inductives_NestPosMono_3 CL3_Model_Inductives_TargetClasses_1 CL3_Model_Inductives_TargetClasses_2
  CL3_Model_Inductives_TargetClasses_3 CL3_Model_Inductives_TargetClasses_4
  CL3_Model_Inductives_TargetClasses_5 CL3_Model_Inductives_TargetClasses_6
  CL3_Model_Inductives_TargetClasses_7 CL3_Model_Inductives_TargetClasses_8
  CL3_Model_Inductives_TargetNodeAdm_1 CL3_Model_Inductives_TargetNodeAdm_2
  CL3_Model_Inductives_TargetNodeAdm_3 CL3_Model_Inductives_TargetNodeAdm_4 CL3_Semantics_NoBVar_1
  CL3_Verify_Inductives_HoleImg_1 CL3_Model_Inductives_TargetCallMaj_1 CL3_Verify_Subst_1 CL3_Verify_Subst_2
  CL3_Verify_Subst_3 CL3_Verify_Subst_4 CL3_Verify_Subst_5 CL3_Verify_Subst_6 CL3_Kernel_Inductives_RecCheck_1
  CL3_Kernel_CheckerBase_1 CL3_Model_Inductives_TargetCallEntry_1 CL3_Model_Inductives_TargetNodeCalls_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.substFvars_congr_s  Model_Inductives_TargetNodeCalls.lean:148 *)
Theorem CL_Model_substFvars_congr_s:
  !(b:num) (D:num) (s:num -> CL_Expr) (s':num -> CL_Expr).
    (!(v:num). v < b ==> s v = s' v) ==>
    (!(X:CL_Expr). CL_Expr_substFvars b D s X = CL_Expr_substFvars b D s' X)
Proof
  rpt gen_tac >> strip_tac >> Induct >> simp [CL_Expr_substFvars_def] >>
  rw [] >> simp []
QED

(* Lean: ConLeche.Model.callSubst_suffix  Model_Inductives_TargetNodeCalls.lean:167 *)
Theorem CL_Model_callSubst_suffix:
  !(ctx:CL_NestCtx) (X:CL_NestHole list) (anc:CL_NestHole list) (fvsF:CL_Expr list) (v:num).
    v < CL_NestCtx_hiAt ctx (LENGTH anc) ==>
    CL_Model_callSubst ctx (X ++ anc) fvsF v = CL_Model_callSubst ctx anc fvsF v
Proof
  rpt strip_tac >>
  `v < CL_NestCtx_hiAt ctx (LENGTH (X ++ anc))` by
    (gvs [CL_NestCtx_hiAt_def] >> decide_tac) >>
  simp [CL_Model_callSubst_def, CL_nestHoleImg_suffix]
QED

(* Lean: ConLeche.Model.nodeRb_erasedEq_prog  Model_Inductives_TargetNodeCalls.lean:177 *)
Theorem CL_Model_nodeRb_erasedEq_prog:
  !(ctx:CL_NestCtx) (occ:CL_NestHole list) (a:CL_NestHole list) (X:CL_NestHole list).
    a = occ \/ a = [] ==>
    (!(x:CL_Expr).
       CL_Expr_fvarsBelow (CL_NestCtx_hiAt ctx (LENGTH a)) x ==>
       (!(fvsF:CL_Expr list) (b:num) (D:num).
          CL_NestCtx_hiAt ctx (LENGTH (X ++ a)) <= b ==>
          CL_Expr_ErasedEq (CL_Model_nodeRb ctx occ x)
            (CL_Expr_substFvars b D (CL_Model_callSubst ctx (X ++ a) fvsF) x)))
Proof
  rpt gen_tac >> disch_tac >> rpt strip_tac >>
  `CL_NestCtx_hiAt ctx (LENGTH a) <= CL_NestCtx_hiAt ctx (LENGTH occ)` by
    (fs [CL_NestCtx_hiAt_def] >> gvs [] >> decide_tac) >>
  `CL_NestCtx_hiAt ctx (LENGTH a) <= b` by
    (qpat_x_assum `CL_NestCtx_hiAt ctx (LENGTH (X ++ a)) <= b` mp_tac >>
     simp [CL_NestCtx_hiAt_def] >> decide_tac) >>
  `CL_Expr_fvarsBelow (CL_NestCtx_hiAt ctx (LENGTH occ)) x` by
    metis_tac [CL_Expr_fvarsBelow_mono] >>
  `CL_Expr_substFvars (CL_NestCtx_hiAt ctx (LENGTH a)) D
     (CL_Model_callSubst ctx occ fvsF) x =
   CL_Expr_substFvars (CL_NestCtx_hiAt ctx (LENGTH a)) D
     (CL_Model_callSubst ctx (X ++ a) fvsF) x` by
    (irule CL_Model_substFvars_congr_s >> rpt strip_tac >>
     simp [CL_Model_callSubst_suffix] >>
     qpat_x_assum `a = occ \/ a = []` strip_assume_tac >> gvs [] >>
     metis_tac [Q.SPECL [`ctx`,`occ`,`[]`] CL_Model_callSubst_suffix |> SIMP_RULE list_ss []]) >>
  `CL_Expr_substFvars (CL_NestCtx_hiAt ctx (LENGTH occ)) D
     (CL_Model_callSubst ctx occ fvsF) x =
   CL_Expr_substFvars (CL_NestCtx_hiAt ctx (LENGTH a)) D
     (CL_Model_callSubst ctx occ fvsF) x` by
    (irule CL_Model_substFvars_congr_below >> simp []) >>
  `CL_Expr_substFvars b D (CL_Model_callSubst ctx (X ++ a) fvsF) x =
   CL_Expr_substFvars (CL_NestCtx_hiAt ctx (LENGTH a)) D
     (CL_Model_callSubst ctx (X ++ a) fvsF) x` by
    (irule CL_Model_substFvars_congr_below >> simp []) >>
  qspecl_then [`ctx`,`occ`,`fvsF`,`CL_NestCtx_hiAt ctx (LENGTH occ)`,`D`]
    mp_tac CL_Model_readback_erasedEq_substFvars >>
  simp [] >> disch_then (qspec_then `x` mp_tac) >> simp []
QED

(* Lean: ConLeche.Model.Expr.ErasedEqL.toErasedEqs  Model_Inductives_TargetNodeCalls.lean:206 *)
Theorem CL_Model_Expr_ErasedEqL_toErasedEqs:
  !(ass:CL_Expr list) (bs:CL_Expr list). CL_Model_Expr_ErasedEqL ass bs ==> CL_ErasedEqs ass bs
Proof
  Induct >> Cases_on `bs` >> simp [CL_Model_Expr_ErasedEqL_def, CL_ErasedEqs_def]
QED

Theorem node_major_by_erased_params[local]:
  !FF envC p formerTys ctx M oo P.
    M.member = NONE /\
    MEM M.ind (MAP (\x. FST x) (CL_PosTree_grp oo)) /\
    CL_Model_ClassMatches FF envC p formerTys M (CL_PosTree_key oo).lvls P /\
    CL_Model_Expr_ErasedEqL P
      (MAP (CL_Model_nodeRb ctx (CL_PosTree_occ oo)) (CL_PosTree_key oo).ds) ==>
    CL_Model_NodeMajor FF envC p formerTys ctx M oo
Proof
  rw [CL_Model_NodeMajor_def, CL_Model_ClassMatches_def] >>
  drule CL_Model_Expr_ErasedEqL_toErasedEqs >>
  disch_then (fn h => mp_tac (MATCH_MP
    (Q.SPECL [`CL_fueledOps CL_CheckMode_verified FF`, `envC`, `p`, `formerTys`,
             `M.pfvs`, `M.lvls`, `(CL_PosTree_key oo).lvls`, `M.ds`, `P`,
             `MAP (CL_Model_nodeRb ctx (CL_PosTree_occ oo)) (CL_PosTree_key oo).ds`]
       CL_targetClassMatch_congr) h)) >>
  simp []
QED

Theorem node_ok_anc_cases[local]:
  !ops env ctx oo. CL_PosNodeOk ops env ctx oo ==>
    (CL_PosTree_anc oo = CL_PosTree_occ oo \/ CL_PosTree_anc oo = [])
Proof
  simp [CL_PosNodeOk_def] >> metis_tac []
QED

(* Lean: ConLeche.Model.nodeMajor_of_call  Model_Inductives_TargetNodeCalls.lean:211 *)
Theorem CL_Model_nodeMajor_of_call:
  !(ops:CL_CheckerOps_CheckM) (env:CL_Env) (ctx:CL_NestCtx) (oo:CL_PosTree).
    CL_PosNodeOk ops env ctx oo ==>
    (!(FF:num) (envC:CL_Env) (p:CL_BlockShape) (formerTys:CL_Expr list) (M:CL_TargetMajor).
       M.member = NONE ==>
       MEM M.ind (MAP (\(x:CL_Name # CL_Expr). FST x) (CL_PosTree_grp oo)) ==>
       (!(us':CL_Level list).
          us' = (CL_PosTree_key oo).lvls ==>
          (!(P:CL_Expr list).
             CL_Model_ClassMatches FF envC p formerTys M us' P ==>
             (!(args:CL_Expr list) (X:CL_NestHole list) (prog:CL_NestHole list).
                prog = X ++ CL_PosTree_anc oo ==>
                (!(b:num) (D:num) (fvsF:CL_Expr list).
                   CL_NestCtx_hiAt ctx (LENGTH prog) <= b ==>
                   LENGTH P = LENGTH (CL_PosTree_key oo).ds ==>
                   TAKE (LENGTH (CL_PosTree_key oo).ds) args = (CL_PosTree_key oo).ds ==>
                   (!(q:num) (xM:CL_Expr) (xW:CL_Expr).
                      oEL q P = SOME xM ==>
                      oEL q args = SOME xW ==>
                      CL_Expr_ErasedEq xM (CL_Expr_substFvars b D (CL_Model_callSubst ctx prog fvsF) xW)) ==>
                   CL_Model_NodeMajor FF envC p formerTys ctx M oo)))))
Proof
  rpt strip_tac >> gvs [] >> irule node_major_by_erased_params >> simp [] >>
  qexists_tac `P` >> simp [] >> irule CL_Model_erasedEqL_of_getElem >> simp [] >>
  rpt strip_tac >>
  rename1 `CL_Expr_ErasedEq _ rb` >>
  `?x. oEL q (CL_PosTree_key oo).ds = SOME x /\ rb = CL_Model_nodeRb ctx (CL_PosTree_occ oo) x` by
    (qpat_x_assum `oEL q (MAP _ _) = SOME _` mp_tac >>
     simp [oEL_EQ_EL, EL_MAP] >> metis_tac []) >>
  `oEL q args = SOME x` by metis_tac [oEL_TAKE_E] >>
  `MEM x (CL_PosTree_key oo).ds` by metis_tac [oEL_EQ_EL, MEM_EL] >>
  `CL_Expr_fvarsBelow (CL_NestCtx_hiAt ctx (LENGTH (CL_PosTree_anc oo))) x` by
    metis_tac [CL_Model_posNodeOk_dsAnc, CL_Expr_WScoped_fvarsBelow] >>
  `CL_Expr_ErasedEq (CL_Model_nodeRb ctx (CL_PosTree_occ oo) x)
     (CL_Expr_substFvars b D (CL_Model_callSubst ctx (X ++ CL_PosTree_anc oo) fvsF) x)` by
    (irule CL_Model_nodeRb_erasedEq_prog >> simp [] >>
     metis_tac [node_ok_anc_cases]) >>
  metis_tac [CL_Expr_ErasedEq_symm, CL_Expr_ErasedEq_trans]
QED

(* Lean: ConLeche.Model.nodeMajor_of_pre  Model_Inductives_TargetNodeCalls.lean:251 *)
Theorem CL_Model_nodeMajor_of_pre:
  !(ops:CL_CheckerOps_CheckM) (env:CL_Env) (ctx:CL_NestCtx) (oo:CL_PosTree).
    CL_PosNodeOk ops env ctx oo ==>
    (!(FF:num) (envC:CL_Env) (p:CL_BlockShape) (formerTys:CL_Expr list) (M:CL_TargetMajor).
       M.member = NONE ==>
       MEM M.ind (MAP (\(x:CL_Name # CL_Expr). FST x) (CL_PosTree_grp oo)) ==>
       (!(us':CL_Level list).
          us' = (CL_PosTree_key oo).lvls ==>
          (!(P:CL_Expr list).
             CL_Model_ClassMatches FF envC p formerTys M us' P ==>
             (!(SS:CL_NestHole list) (X:CL_NestHole list).
                SS = X ++ CL_PosTree_anc oo ==>
                LENGTH P = LENGTH (CL_PosTree_key oo).ds ==>
                (!(q:num) (xM:CL_Expr) (xP:CL_Expr).
                   oEL q P = SOME xM ==>
                   oEL q
                     (MAP (\(x:CL_Expr). CL_Expr_replaceFVars (CL_nestHoleImg ctx SS) x)
                        (CL_PosTree_key oo).ds) =
                     SOME xP ==>
                   CL_Expr_ErasedEq xM xP) ==>
                CL_Model_NodeMajor FF envC p formerTys ctx M oo))))
Proof
  rpt strip_tac >> gvs [] >> irule node_major_by_erased_params >> simp [] >>
  qexists_tac `P` >> simp [] >> irule CL_Model_erasedEqL_of_getElem >> simp [] >>
  metis_tac [CL_Model_entryDs_readback]
QED
