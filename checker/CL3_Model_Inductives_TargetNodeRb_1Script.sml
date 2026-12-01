Theory CL3_Model_Inductives_TargetNodeRb_1
Ancestors
  CLT_Prelude list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT3_Kernel_Inductives_Positivity CLT_Kernel_Name CLT_Kernel_ExprOps CLT_Verify_Shift CL_Verify_Subst_1
  CLT3_Kernel_Error CLT3_Kernel_Env CLT3_Kernel_Inductives_RecCheck CLT_Kernel_Env
  CLT3_Kernel_Inductives_BlockShape CLT_Term_Syntax CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_Verify_Denote
  CL_Verify_Shift_1 CLT_Semantics_Interp CL_Verify_Denote_ErasedEq_1 CLT_Verify_Denote_Lemmas
  CL3_Kernel_Inductives_Positivity_1 CL3_Verify_SubstFvars_1 CL3_Verify_SubstFvars_2 CL3_Verify_SubstFvars_3
  CL3_Verify_Inductives_NestCallSyn_1 CL3_Verify_Inductives_NestCallSyn_2 CL3_Verify_Inductives_NestNfScope_1
  CL3_Verify_Inductives_NestNfScope_2 CL3_Verify_Inductives_NestNfScope_3 CL3_Verify_Inductives_NestNfScope_4
  CL3_Kernel_Inductives_RecCheck_1 CL3_Kernel_CheckerBase_1 CL3_Verify_Inductives_PosNodes_1
  CL3_Verify_Inductives_PosDeriv_1 CL3_Verify_Inductives_PosDeriv_2 CL3_Verify_Inductives_PosDeriv_3
  CL3_Verify_Inductives_ClassGenScope_1 CL3_Verify_Inductives_ClassGenScope_2
  CL3_Verify_Inductives_ClassGenScope_3 CL3_Verify_Inductives_ClassGenScope_4 CL3_Model_Reading_SubstFvars_1
  CL3_Semantics_SubstAV_1 CL3_Semantics_SubstAV_2 CL3_Model_Inductives_ContN2_1 CL3_Model_Inductives_ContN2_2
  CL3_Model_Inductives_ContN2_3 CL3_Model_Inductives_ContN2_4 CL3_Model_Inductives_ContN2_5
  CL3_Model_Inductives_ContN2_6 CL3_Model_Inductives_ContN2_7 CL3_Model_Inductives_ContN2_8
  CL3_Model_Inductives_ContN2_9 CL3_Model_Inductives_ContN2_10 CL3_Model_Inductives_BlockHoleRead_1
  CL3_Model_Inductives_BlockHoleRead_2 CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
  CL3_Model_Inductives_ContSubst_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.nodeRb  Model_Inductives_TargetNodeRb.lean:50 *)
Definition CL_Model_nodeRb_def:
  (CL_Model_nodeRb : CL_NestCtx -> CL_NestHole list -> CL_Expr -> CL_Expr) (ctx:CL_NestCtx)
    (occ:CL_NestHole list)
    (e:CL_Expr) =
    CL_Expr_replaceFVars (CL_nestHoleImg ctx occ) e
End

(* Lean: ConLeche.Model.nestHoleImg_none_of_lt  Model_Inductives_TargetNodeRb.lean:56 *)
Theorem CL_Model_nestHoleImg_none_of_lt:
  !(ctx:CL_NestCtx) (i:num). i < ctx.nP ==> (!(prog:CL_NestHole list). CL_nestHoleImg ctx prog i = NONE)
Proof
  rpt gen_tac >> strip_tac >> Induct_on `prog`
  >- simp [CL_nestHoleImg_def, arithmeticTheory.NOT_LESS_EQUAL]
  >> rw [CL_nestHoleImg_def] >> fs [CL_NestCtx_hiAt_def] >> decide_tac
QED

(* Lean: ConLeche.Model.nestHoleImg_append  Model_Inductives_TargetNodeRb.lean:65 *)
Theorem CL_Model_nestHoleImg_append:
  !(ctx:CL_NestCtx) (X:CL_NestHole list) (anc:CL_NestHole list) (v:num).
    v < CL_NestCtx_hiAt ctx (LENGTH anc) ==> CL_nestHoleImg ctx (X ++ anc) v = CL_nestHoleImg ctx anc v
Proof
  gen_tac >> Induct_on `X` >> simp [] >> rpt strip_tac
  >> `v <> CL_NestCtx_hiAt ctx (LENGTH (X ++ anc))` by
       (fs [CL_NestCtx_hiAt_def] >> decide_tac)
  >> simp [CL_nestHoleImg_def]
QED

(* Lean: ConLeche.Model.nodeImg  Model_Inductives_TargetNodeRb.lean:76 *)
Definition CL_Model_nodeImg_def:
  (CL_Model_nodeImg : CL_NestCtx -> CL_NestHole list -> num -> CL_Expr) (ctx:CL_NestCtx)
    (occ:CL_NestHole list)
    (i:num) =
    if i < ctx.nP then
      CL_Expr_fvar i (CL_Expr_sort CL_Level_zero)
    else
      CL_Option_getD (CL_nestHoleImg ctx occ i) CL_instInhabitedExpr
End

(* Lean: ConLeche.Model.nodeRb_erasedEq_substFvars  Model_Inductives_TargetNodeRb.lean:81 *)
Theorem CL_Model_nodeRb_erasedEq_substFvars:
  !(ctx:CL_NestCtx) (occ:CL_NestHole list) (D:num) (x:CL_Expr).
    CL_Expr_fvarsBelow (CL_NestCtx_hiAt ctx (LENGTH occ)) x ==>
    CL_Expr_ErasedEq (CL_Model_nodeRb ctx occ x)
      (CL_Expr_substFvars (CL_NestCtx_hiAt ctx (LENGTH occ)) D (CL_Model_nodeImg ctx occ) x)
Proof
  rpt strip_tac >> rw [CL_Model_nodeRb_def]
  >> irule CL_Expr_replaceFVars_erasedEq_substFvars >> rw []
  >> Cases_on `v < ctx.nP`
  >- simp [CL_Model_nodeImg_def, CL_Model_nestHoleImg_none_of_lt,
           CL_Option_getD_def, CL_Expr_ErasedEq_def]
  >> `?e. CL_nestHoleImg ctx occ v = SOME e` by
       metis_tac [CL_nestHoleImg_isSome, arithmeticTheory.NOT_LESS]
  >> simp [CL_Model_nodeImg_def, CL_Option_getD_def, CL_Expr_ErasedEq_rfl]
QED

(* Lean: ConLeche.Model.ClassMatches  Model_Inductives_TargetNodeRb.lean:95 *)
Definition CL_Model_ClassMatches_def:
  (CL_Model_ClassMatches : num -> CL_Env -> CL_BlockShape -> CL_Expr list -> CL_TargetMajor -> CL_Level list -> CL_Expr list -> bool)
    (FF:num)
    (envC:CL_Env)
    (p:CL_BlockShape)
    (formerTys:CL_Expr list)
    (M:CL_TargetMajor)
    (lvls:CL_Level list)
    (eds:CL_Expr list) <=>
    CL_targetClassMatch_CheckM (CL_fueledOps CL_CheckMode_verified FF) envC p formerTys M.pfvs M.lvls M.ds
      lvls
      eds =
      CL_Except_ok T
End

(* Lean: ConLeche.Model.NodeMajor  Model_Inductives_TargetNodeRb.lean:104 *)
Definition CL_Model_NodeMajor_def:
  (CL_Model_NodeMajor : num -> CL_Env -> CL_BlockShape -> CL_Expr list -> CL_NestCtx -> CL_TargetMajor -> CL_PosTree -> bool)
    (FF:num)
    (envC:CL_Env)
    (p:CL_BlockShape)
    (formerTys:CL_Expr list)
    (ctx:CL_NestCtx)
    (M:CL_TargetMajor)
    (t:CL_PosTree) <=>
    M.member = NONE /\
    MEM M.ind (MAP (\(x:CL_Name # CL_Expr). FST x) (CL_PosTree_grp t)) /\
    CL_Model_ClassMatches FF envC p formerTys M (CL_PosTree_key t).lvls
      (MAP (CL_Model_nodeRb ctx (CL_PosTree_occ t)) (CL_PosTree_key t).ds)
End

(* Lean: ConLeche.Model.nodeImgX  Model_Inductives_TargetNodeRb.lean:118 *)
Definition CL_Model_nodeImgX_def:
  (CL_Model_nodeImgX : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> (CL_Name -> num) -> CL_NestCtx -> CL_NestHole list -> num -> num -> CL_Term_Term)
    (L:'V CL_SetTheory_ops)
    (env:CL_Env)
    (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (phi:CL_Name -> num)
    (ctx:CL_NestCtx)
    (occ:CL_NestHole list)
    (d:num)
    (i:num) =
    CL_Option_getD (CL_Verify_denote m env phi d (CL_Model_nodeImg ctx occ i)) CL_Term_Term_prf
End

(* Lean: ConLeche.Model.nodeImg_hs  Model_Inductives_TargetNodeRb.lean:123 *)
Theorem CL_Model_nodeImg_hs:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(ctx:CL_NestCtx) (occ:CL_NestHole list) (rP:num).
          ctx.nP <= rP ==>
          (!(x:CL_Expr). MEM x ctx.params ==> CL_ScB ctx.nP x) ==>
          CL_ProgScB ctx occ ==>
          (!(i:num).
             i < CL_NestCtx_hiAt ctx (LENGTH occ) ==>
             (?(x:CL_Term_Term). CL_Verify_denote m env phi rP (CL_Model_nodeImg ctx occ i) = SOME x)) ==>
          (!(i:num).
             i < CL_NestCtx_hiAt ctx (LENGTH occ) ==>
             CL_Expr_WScoped rP (CL_Model_nodeImg ctx occ i) /\
             CL_Expr_looseBVarsBounded 0 (CL_Model_nodeImg ctx occ i) /\
             CL_Verify_denote m env phi rP (CL_Model_nodeImg ctx occ i) =
               SOME (CL_Model_nodeImgX L env m phi ctx occ rP i))))
Proof
  rpt strip_tac
  >> `CL_ScB ctx.nP (CL_Model_nodeImg ctx occ i)` by
       (rw [CL_Model_nodeImg_def]
        >- metis_tac [CL_ScB_fvar, CL_ScB_sort]
        >> `?e. CL_nestHoleImg ctx occ i = SOME e` by
             metis_tac [CL_nestHoleImg_isSome, arithmeticTheory.NOT_LESS]
        >> simp [CL_Option_getD_def] >> metis_tac [CL_nestHoleImg_scb])
  >> `CL_ScB rP (CL_Model_nodeImg ctx occ i)` by metis_tac [CL_ScB_mono]
  >> `?x. CL_Verify_denote m env phi rP (CL_Model_nodeImg ctx occ i) = SOME x` by metis_tac []
  >> fs [CL_ScB_def, CL_Model_nodeImgX_def, CL_Option_getD_def]
QED

(* Lean: ConLeche.Model.interp_readback  Model_Inductives_TargetNodeRb.lean:149 *)
Theorem CL_Model_interp_readback:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(ctx:CL_NestCtx) (occ:CL_NestHole list) (rP:num).
          (!(i:num).
             i < CL_NestCtx_hiAt ctx (LENGTH occ) ==>
             CL_Expr_WScoped rP (CL_Model_nodeImg ctx occ i) /\
             CL_Expr_looseBVarsBounded 0 (CL_Model_nodeImg ctx occ i) /\
             CL_Verify_denote m env phi rP (CL_Model_nodeImg ctx occ i) =
               SOME (CL_Model_nodeImgX L env m phi ctx occ rP i)) ==>
          (!(e:CL_Expr).
             CL_Expr_WScoped (CL_NestCtx_hiAt ctx (LENGTH occ)) e ==>
             (!(ea:CL_Term_Term).
                CL_Verify_denote m env phi (CL_NestCtx_hiAt ctx (LENGTH occ)) e = SOME ea ==>
                (!(sigma:num -> 'V).
                   ?(eb:CL_Term_Term).
                     CL_Verify_denote m env phi rP (CL_Model_nodeRb ctx occ e) = SOME eb /\
                     CL_Semantics_interp L sigma eb =
                       CL_Semantics_interp L
                         (CL_Semantics_substE L
                            (CL_Model_substTau (CL_NestCtx_hiAt ctx (LENGTH occ)) rP
                               (CL_Model_nodeImgX L env m phi ctx occ rP))
                            0
                            sigma)
                         ea)))))
Proof
  rpt strip_tac
  >> `CL_Expr_fvarsBelow (CL_NestCtx_hiAt ctx (LENGTH occ)) e` by
       metis_tac [CL_Expr_WScoped_fvarsBelow]
  >> `CL_Expr_ErasedEq (CL_Model_nodeRb ctx occ e)
         (CL_Expr_substFvars (CL_NestCtx_hiAt ctx (LENGTH occ)) rP
           (CL_Model_nodeImg ctx occ) e)` by metis_tac [CL_Model_nodeRb_erasedEq_substFvars]
  >> `CL_Verify_denote m env phi rP (CL_Model_nodeRb ctx occ e) =
       CL_Verify_denote m env phi rP
         (CL_Expr_substFvars (CL_NestCtx_hiAt ctx (LENGTH occ)) rP
           (CL_Model_nodeImg ctx occ) e)` by metis_tac [CL_Verify_denote_erasedEq]
  >> drule CL_Model_denote_substFvars
  >> disch_then (qspecl_then [`env`, `phi`, `m`] mp_tac) >> simp []
  >> disch_then (qspecl_then
       [`CL_NestCtx_hiAt ctx (LENGTH occ)`, `rP`, `CL_Model_nodeImg ctx occ`,
        `CL_Model_nodeImgX L env m phi ctx occ rP`] mp_tac) >> simp []
  >> disch_then (qspecl_then [`e`, `0`] mp_tac) >> simp []
  >> strip_tac
  >> simp [CL_Semantics_interp_substAV]
QED

(* Lean: ConLeche.Model.keyFrame_readback  Model_Inductives_TargetNodeRb.lean:167 *)
Theorem CL_Model_keyFrame_readback:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(ctx:CL_NestCtx) (occ:CL_NestHole list) (rP:num).
          (!(i:num).
             i < CL_NestCtx_hiAt ctx (LENGTH occ) ==>
             CL_Expr_WScoped rP (CL_Model_nodeImg ctx occ i) /\
             CL_Expr_looseBVarsBounded 0 (CL_Model_nodeImg ctx occ i) /\
             CL_Verify_denote m env phi rP (CL_Model_nodeImg ctx occ i) =
               SOME (CL_Model_nodeImgX L env m phi ctx occ rP i)) ==>
          (!(ds:CL_Expr list) (dsa:CL_Term_Term list) (dsM:CL_Expr list).
             (!(x:CL_Expr). MEM x ds ==> CL_Expr_WScoped (CL_NestCtx_hiAt ctx (LENGTH occ)) x) ==>
             CL_Verify_DenoteSpine m env phi (CL_NestCtx_hiAt ctx (LENGTH occ)) ds dsa ==>
             CL_Model_Expr_ErasedEqL dsM (MAP (CL_Model_nodeRb ctx occ) ds) ==>
             (!(sigma:num -> 'V).
                CL_Model_keyFrame L
                  (MAP
                     (\(x:CL_Expr).
                        CL_Option_getD (CL_Verify_denote m env phi rP x) CL_Term_instInhabitedTerm)
                     dsM)
                  rP
                  sigma =
                  CL_Model_keyFrame L dsa (CL_NestCtx_hiAt ctx (LENGTH occ))
                    (CL_Semantics_substE L
                       (CL_Model_substTau (CL_NestCtx_hiAt ctx (LENGTH occ)) rP
                          (CL_Model_nodeImgX L env m phi ctx occ rP))
                       0
                       sigma)))))
Proof
  rpt gen_tac >> disch_tac >> rpt gen_tac >> disch_tac
  >> rpt gen_tac >> disch_tac
  >> qx_gen_tac `ds` >> qx_gen_tac `dsa` >> qx_gen_tac `dsM`
  >> rpt disch_tac >> qx_gen_tac `sigma`
  >> qabbrev_tac `b = CL_NestCtx_hiAt ctx (LENGTH occ)`
  >> qabbrev_tac `ims = CL_Model_nodeImgX L env m phi ctx occ rP`
  >> qabbrev_tac `rho = CL_Semantics_substE L (CL_Model_substTau b rP ims) 0 sigma`
  >> `(\j. sigma (j + rP)) = (\j. rho (j + b))` by
       (rw [FUN_EQ_THM, Abbr `rho`]
        >> drule CL_Model_substE_substTau
        >> disch_then (qspecl_then [`0`, `b`, `rP`, `ims`, `sigma`] mp_tac)
        >> simp [] >> disch_then SUBST1_TAC
        >> qspecl_then
            [`MAP (\mm. CL_Semantics_interp L sigma (ims mm)) (COUNT_LIST b)`,
             `\q. sigma (q + rP)`, `j`] mp_tac CL_Semantics_consList_apply_add
        >> simp [LENGTH_COUNT_LIST])
  >> simp [CL_Model_keyFrame_def]
  >> AP_THM_TAC >> AP_TERM_TAC
  >> qpat_x_assum `CL_Model_Expr_ErasedEqL _ _` mp_tac
  >> qpat_x_assum `CL_Verify_DenoteSpine _ _ _ _ _ _` mp_tac
  >> qpat_x_assum `!x. MEM x ds ==> _` mp_tac
  >> MAP_EVERY qid_spec_tac [`dsM`, `dsa`, `ds`]
  >> Induct
  >- (Cases_on `dsa` >> Cases_on `dsM`
      >> simp [Once CL_Verify_DenoteSpine_cases, CL_Model_Expr_ErasedEqL_def])
  >> rpt gen_tac >> Cases_on `dsa` >> Cases_on `dsM`
  >> simp [Once CL_Verify_DenoteSpine_cases, CL_Model_Expr_ErasedEqL_def]
  >> rpt (disch_then strip_assume_tac)
  >- (`CL_Expr_WScoped b h` by
        (qpat_x_assum `!x. x = h \/ MEM x ds ==> _` (qspec_then `h` mp_tac) >> simp [])
      >> qpat_x_assum `CL_Expr_ErasedEq h'' _`
           (fn he => assume_tac (Q.SPEC `rP` (MATCH_MP
             (Q.SPECL [`m`, `env`, `phi`, `h''`, `CL_Model_nodeRb ctx occ h`]
               CL_Verify_denote_erasedEq) he)))
      >> `?eb. CL_Verify_denote m env phi rP (CL_Model_nodeRb ctx occ h) = SOME eb /\
               CL_Semantics_interp L sigma eb = CL_Semantics_interp L rho h'` by
           (unabbrev_all_tac
            >> mp_tac (Q.SPEC `L` CL_Model_interp_readback) >> simp []
            >> disch_then (qspecl_then [`env`, `phi`, `m`] mp_tac) >> simp []
            >> disch_then (qspecl_then [`ctx`, `occ`, `rP`] mp_tac) >> simp []
            >> disch_then (qspec_then `h` mp_tac) >> simp []
            >> disch_then (qspec_then `h'` mp_tac) >> simp []
            >> disch_then (qspec_then `sigma` ACCEPT_TAC))
      >> simp [CL_Option_getD_def])
  >> first_x_assum irule >> simp []
QED
