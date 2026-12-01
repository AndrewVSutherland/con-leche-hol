Theory CL3_Model_Inductives_PosDerivNodes_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT3_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Term_Syntax CLT_Kernel_Name CLT3_Kernel_Inductives_Positivity CLT_Kernel_Basis_Names CLT_SetTheory_Core
  CLT3_Kernel_Error CLT_Model_Rules_Inputs CLT3_Kernel_Name CLT_Kernel_Expr CLT_Verify_Inductives_NestedRead
  CLT3_Kernel_Inductives_FieldTele CLT3_Kernel_Env CLT_Kernel_ExprOps CLT_Kernel_CoreDefs
  CLT_Semantics_Tower_TowerKit CLT_Rules_Rel CL_Verify_InstLevels_1 CLT_Kernel_Level CL_Verify_EnvWF_1
  CLT_Model_Env_EnvModel CLT_Model_Rules_Motive CLT_Verify_EnvWF CL_Kernel_Name_1 CLT_Verify_Level
  CLT_Verify_Shift CLT_Verify_Denote_Lemmas CLT_Verify_Denote CLT_Verify_InferLeaves
  CL3_Model_Inductives_ContSem_1 CL3_Model_Inductives_ContSem_2 CL3_Model_Inductives_ContSem_3
  CL3_Model_Inductives_ContSem_4 CL3_Model_Inductives_ContSem_5 CL3_Model_Env_BlockLfp_1
  CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5
  CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Model_Inductives_PosDerivMono_1 CL3_Model_Inductives_PosDerivMono_2 CL3_Model_Inductives_PosDerivMono_3
  CL3_Model_Inductives_PosDerivMono_4 CL3_Model_Inductives_PosDerivMono_5 CL3_Model_Inductives_PosDerivMono_6
  CL3_Model_Inductives_PosDerivMono_7 CL3_Model_Inductives_PosDerivMono_8 CL3_Model_Inductives_PosDerivMono_9
  CL3_Model_Inductives_PosDerivMono_10 CL3_Model_Inductives_PosDerivMono_11 CL3_Model_CtxOkP_1
  CL3_Verify_Inductives_PosDeriv_1 CL3_Verify_Inductives_PosDeriv_2 CL3_Verify_Inductives_PosDeriv_3
  CL3_Model_Inductives_ContWalk_1 CL3_Model_Inductives_ContWalk_2 CL3_Model_Inductives_ContWalk_3
  CL3_Model_Inductives_ContWalk_4 CL3_Model_Inductives_ContWalk_5 CL3_Model_Inductives_ContWalk_6
  CL3_Model_Inductives_ContWalk_7 CL3_Model_Inductives_ContWalk_8 CL3_Model_Inductives_ContWalk_9
  CL3_Model_Inductives_ContWalk_10 CL3_Model_Inductives_ContWalk_11 CL3_Model_Inductives_ContWalk_12
  CL3_Model_Inductives_ContWalk_13 CL3_Model_Inductives_ContWalk_14 CL3_Kernel_Inductives_Positivity_1
  CL3_Verify_Inductives_PosDerivInv_1 CL3_Verify_Inductives_PosDerivInv_2 CL3_Verify_Inductives_PosDerivInv_3
  CL3_Verify_Inductives_PosDerivInv_4 CL3_Verify_Inductives_PosDerivInv_5 CL3_Verify_Inductives_PosDerivInv_6
  CL3_Verify_Inductives_PosDerivInv_7 CL3_Verify_Inductives_PosDerivInv_8 CL3_Model_Reading_SubstFvars_1
  CL3_Semantics_Inductives_FieldsEqOn_1 CL3_Verify_Inductives_NestContInv_1 CL3_Verify_Inductives_NestContInv_2
  CL3_Kernel_TypeChecker_1 CL3_Semantics_SubstAV_1 CL3_Semantics_SubstAV_2 CL3_Kernel_CheckerBase_1
  CL3_Model_Inductives_TypeStep_1 CL3_Model_Inductives_PosDerivNodes_1 CL3_Model_Inductives_PosDerivNodes_2
  CL3_Model_Inductives_PosDerivNodes_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

local
  fun apply_fact th [] = th
    | apply_fact th (SOME qs :: tail) = apply_fact (Q.SPECL qs th) tail
    | apply_fact th (NONE :: tail) =
        let val (p,_) = dest_imp (concl th)
        in apply_fact (MP th (ASSUME p)) tail end
in
  fun use_fact th steps ttac (asl,w) =
    let val th' = apply_fact th steps
        fun discharge p acc =
          let val proof = TAC_PROOF ((asl,p), first_assum ACCEPT_TAC ORELSE simp [])
                      handle HOL_ERR _ =>
                        (print "Could not discharge: "; print_term p;
                         raise mk_HOL_ERR "frame" "use_fact" "premise")
          in PROVE_HYP proof acc end
    in ttac (List.foldl (fn (p,acc) => discharge p acc) th' (List.filter (fn p => not (List.exists (aconv p) (hyp th))) (hyp th'))) (asl,w) end
end

(* Lean: ConLeche.Model.key_block  Model_Inductives_PosDerivNodes.lean:253 *)
Theorem CL_Model_key_block:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(ctx:CL_NestCtx).
          CL_Model_ContCover L env (SND mp) ctx ==>
          (!(n:CL_Name) (nPc:num) (L1:(CL_ConstantVal # num) list).
             CL_nestContainer ctx n = SOME (nPc, L1) ==>
             ~MEM n ctx.names ==>
             n <> CL_quotName ==>
             (?(D:'V CL_Model_LfpDatum).
                MEM D (SND mp) /\
                (?(mm:num).
                   mm < D.k /\
                   CL_Model_LfpDatum_member D mm = n /\
                   (?(cv:CL_ConstantVal) (caps:CL_IndCaps) (lps:CL_Name list).
                      CL_Env_findQ env n = SOME (CL_ConstantInfo_indInfo cv caps) /\
                      (!(mm':num).
                         mm' < D.k ==>
                         (?(cv1:CL_ConstantVal) (caps1:CL_IndCaps).
                            CL_Env_findQ env (CL_Model_LfpDatum_member D mm') =
                              SOME (CL_ConstantInfo_indInfo cv1 caps1) /\
                            cv1.levelParams = lps)) /\
                      (!(psi:CL_Name -> num). LENGTH (D.params psi) = nPc) /\
                      cv.levelParams = lps /\
                      ((?(nP':num) (L':(CL_ConstantVal # num) list).
                          CL_nestContainer ctx (CL_Model_LfpDatum_member D mm) = SOME (nP', L') /\ L' <> []) \/
                       ALL_DISTINCT lps)))))))
Proof
  rpt (gen_tac ORELSE disch_tac)
  >> drule CL_Model_nestContainer_find >> strip_tac
  >> `!n. ctx.findQ n = CL_Env_findQ env n` by fs [CL_Model_ContCover_def]
  >> `CL_Env_findQ env n = SOME (CL_ConstantInfo_indInfo cv caps)` by fs []
  >> `?D. MEM D (SND mp) /\ ?mm. mm < D.k /\ CL_Model_LfpDatum_member D mm = n` by
       (fs [CL_Model_ContCover_def] >> first_x_assum irule >> simp [])
  >> use_fact CL_Model_contBlock_facts
       [SOME [`L`],NONE,SOME [`env`,`mp`],NONE,SOME [`ctx`],NONE,
        SOME [`D`],NONE,SOME [`mm`],NONE,SOME [`cv`,`caps`],NONE,
        SOME [`nPc`,`L1`],NONE] strip_assume_tac
  >> qexists_tac `D` >> (conj_tac >- first_assum ACCEPT_TAC)
  >> qexists_tac `mm` >> rpt (conj_tac >- first_assum ACCEPT_TAC)
  >> qexistsl_tac [`cv`,`caps`,`lps`]
  >> REPEAT CONJ_TAC >> TRY (first_assum ACCEPT_TAC)
  >> ((DISJ2_TAC >> first_assum ACCEPT_TAC) ORELSE
      (DISJ1_TAC >> qexistsl_tac [`nPc`,`L'`] >> simp []))
QED

Theorem frame_ctor_wf:
  CL_Model_EnvModel L env m /\
  CL_Env_findQ env n = SOME (CL_ConstantInfo_ctorInfo cv np nF iT) ==>
  ~CL_Expr_hasFvar cv.type /\ CL_Expr_looseBVarsBounded 0 cv.type
Proof
  strip_tac
  >> drule CL_Env_findQ_mem >> strip_tac
  >> `CL_ConstWF env (CL_ConstantInfo_ctorInfo cv np nF iT)` by
       fs [CL_Model_EnvModel_def, CL_EnvWF_def]
  >> fs [CL_ConstWF_def, CL_ConstantInfo_toConstantVal_def]
QED

Theorem frame_group_ctor:
  CL_Model_ContBlockOk env ctx D /\ CL_Model_GrpWf env ctx D hi us ds grp /\
  CL_groupCtors ctx (LENGTH ds) (MAP FST grp) = SOME ctors /\ MEM x ctors ==>
  ?c j iT. CL_Model_InGrp (D:'V CL_Model_LfpDatum) grp c /\ j < D.nctors c /\
    CL_Env_findQ env (D.ctorName c j) = SOME (CL_ConstantInfo_ctorInfo (FST x) (LENGTH ds) (SND x) iT)
Proof
  strip_tac
  >> drule CL_groupCtors_spec >> strip_tac
  >> first_x_assum (drule_then strip_assume_tac)
  >> rename1 `CL_nestContainer ctx cn = SOME (nP1, cs)`
  >> `?p. MEM p grp /\ FST p = cn` by metis_tac [MEM_MAP]
  >> `?c. c < D.k /\ cn = CL_Model_LfpDatum_member D c` by
       (qpat_x_assum `CL_Model_GrpWf _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [CL_Model_GrpWf_def])
        >> qpat_x_assum `!p. MEM p grp ==> _` (qspec_then `p` mp_tac) >> simp [] >> metis_tac [])
  >> `?nP2 cs2. CL_nestContainer ctx (CL_Model_LfpDatum_member D c) = SOME (nP2,cs2) /\
        LENGTH cs2 = D.nctors c /\
        (!j. j < LENGTH cs2 ==> ?iT. CL_Env_findQ env (D.ctorName c j) =
          SOME (CL_ConstantInfo_ctorInfo (FST (EL j cs2)) nP2 (SND (EL j cs2)) iT))` by
       (qpat_x_assum `CL_Model_ContBlockOk _ _ _` (strip_assume_tac o REWRITE_RULE [CL_Model_ContBlockOk_def])
        >> qpat_x_assum `!c. c < D.k ==> ?nP1 cs1. _` (qspec_then `c` mp_tac) >> simp [])
  >> gvs []
  >> qpat_x_assum `MEM x (_:(CL_ConstantVal # num) list)`
       (strip_assume_tac o REWRITE_RULE [MEM_EL])
  >> rename1 `x = EL j _`
  >> qexistsl_tac [`c`,`j`]
  >> simp [CL_Model_InGrp_def, ETA_THM]
  >> first_x_assum (qspec_then `j` mp_tac) >> simp []
QED

(* Lean: ConLeche.Model.frame_nodes  Model_Inductives_PosDerivNodes.lean:277 *)
Theorem CL_Model_frame_nodes:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       CL_Model_Rules_RulesInputs L env (FST mp) phi ==>
       (!(ctx:CL_NestCtx).
          CL_Model_ContCover L env (SND mp) ctx ==>
          (!(FF:num) (Delta0:CL_Term_Term list).
             LENGTH Delta0 = CL_NestCtx_hiAt ctx 0 ==>
             (!(prog:CL_NestHole list) (us:CL_Level list) (ds:CL_Expr list) (grp:(CL_Name # CL_Expr) list) (ctors:(CL_ConstantVal # num) list).
                grp <> [] ==>
                ALL_DISTINCT (MAP (\(x:CL_Name # CL_Expr). FST x) grp) ==>
                (!(p:CL_Name # CL_Expr).
                   MEM p grp ==>
                   (?(nI:num).
                      CL_nestInstType_CheckM ctx (CL_fueledOps CL_CheckMode_verified FF) env
                        (CL_NestCtx_hiAt ctx (LENGTH prog))
                        (<| cname := FST p ; lvls := us ; ds := ds |> : CL_NestKey) =
                        CL_Except_ok (nI, SND p))) ==>
                MAP (\(x:CL_Name # CL_Expr). FST x) grp =
                  FST (CL_List_headD grp (CL_instInhabitedName, CL_instInhabitedExpr)) ::
                    CL_nestFrameMates ctx
                      (FST (CL_List_headD grp (CL_instInhabitedName, CL_instInhabitedExpr))) ==>
                CL_groupCtors ctx (LENGTH ds) (MAP (\(x:CL_Name # CL_Expr). FST x) grp) = SOME ctors ==>
                (!(p:CL_Name # CL_Expr).
                   MEM p grp ==>
                   CL_familyKeyCheck_CheckM (CL_fueledOps CL_CheckMode_verified FF) env ctx.findQ
                     (CL_NestCtx_hiAt ctx (LENGTH prog))
                     (FST p)
                     us
                     ds =
                     CL_Except_ok ()) ==>
                (!(ts:CL_PosTree list).
                   CL_PosD (CL_fueledOps CL_CheckMode_verified FF) env ctx
                     (CL_PosJ_ctors
                        (REVERSE (CL_grpNews us ds (CL_NestCtx_hiAt ctx (LENGTH prog)) grp) ++ prog)
                        (CL_NestCtx_hiAt ctx (LENGTH prog) + LENGTH grp)
                        us
                        ds
                        (MAP (\(x:CL_Name # CL_Expr). FST x) grp)
                        (CL_grpHoles (CL_NestCtx_hiAt ctx (LENGTH prog)) grp)
                        ctors)
                     ts ==>
                   CL_Model_NodeJ L env mp phi ctx FF Delta0
                     (CL_PosJ_ctors
                        (REVERSE (CL_grpNews us ds (CL_NestCtx_hiAt ctx (LENGTH prog)) grp) ++ prog)
                        (CL_NestCtx_hiAt ctx (LENGTH prog) + LENGTH grp)
                        us
                        ds
                        (MAP (\(x:CL_Name # CL_Expr). FST x) grp)
                        (CL_grpHoles (CL_NestCtx_hiAt ctx (LENGTH prog)) grp)
                        ctors)
                     ts ==>
                   CL_Model_FrameNodes L env mp phi ctx Delta0 prog us ds grp ts)))))
Proof
  PURE_REWRITE_TAC [CL_Model_FrameNodes_def]
  >> rpt (gen_tac ORELSE disch_tac)
  >> qpat_x_assum `CL_Model_EnvModel _ _ _ /\ _` strip_assume_tac
  >> `!n. ctx.findQ n = CL_Env_findQ env n` by fs [CL_Model_ContCover_def]
  >> `CL_Model_ContBlockOk env ctx D` by fs [CL_Model_ContCover_def]
  >> `ALL_DISTINCT D.names` by fs [CL_Model_ContBlockOk_def]
  >> use_fact CL_Model_lfp_namesLen
       [SOME [`L`],NONE,SOME [`env`,`mp`],NONE,SOME [`D`],NONE] assume_tac
  >> use_fact CL_Model_frame_grpOk
       [SOME [`L`],NONE,SOME [`env`,`mp`],NONE,SOME [`ctx`,`FF`],NONE,
        SOME [`CL_NestCtx_hiAt ctx (LENGTH (prog:CL_NestHole list))`,`us`,`ds`,`grp`],
        NONE,NONE,NONE,NONE,NONE,SOME [`D`],NONE,SOME [`mm`],NONE,NONE,
        SOME [`lps`],NONE] (strip_assume_tac o REWRITE_RULE [CL_Model_GrpOk_def])
  >> `MEM (CL_Model_LfpDatum_member D mm) (MAP FST grp)` by
       (Cases_on `grp` >> fs [CL_List_headD_def])
  >> `!x. MEM x ctors ==> CL_Name_nodup (FST x).levelParams` by
       (drule CL_Model_posD_ctors_nodup >> simp [])
  >> use_fact CL_Model_frame_lps_nodup
       [SOME [`L`],NONE,SOME [`env`,`mp`],NONE,SOME [`ctx`],NONE,
        SOME [`D`],NONE,SOME [`mm`],NONE,SOME [`lps`],NONE,
        SOME [`LENGTH (ds:CL_Expr list)`,`grp`],NONE,SOME [`ctors`],NONE,NONE,NONE] assume_tac
  >> use_fact CL_Model_stackCtx_length_hi
       [SOME [`L`],NONE,SOME [`env`,`FST (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)`],NONE,SOME [`phi`,`ctx`,`Delta0`],NONE,
        SOME [`prog`]] assume_tac
  >> use_fact CL_Model_stackCtx_frame
       [SOME [`L`],NONE,SOME [`env`,`FST (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)`],NONE,
        SOME [`phi`,`ctx`,`Delta0`,`FF`,`CL_NestCtx_hiAt ctx (LENGTH (prog:CL_NestHole list))`,`us`,`ds`,`grp`],
        NONE,SOME [`prog`]] assume_tac
  >> `CL_NestCtx_hiAt ctx (LENGTH (REVERSE (CL_grpNews us ds (CL_NestCtx_hiAt ctx (LENGTH prog)) grp) ++ prog)) =
          CL_NestCtx_hiAt ctx (LENGTH prog) + LENGTH grp` by
       (PURE_REWRITE_TAC [CL_grpNews_def, CL_NestCtx_hiAt_def, LENGTH_APPEND, LENGTH_REVERSE, LENGTH_MAP]
        >> decide_tac)
  >> qpat_x_assum `CL_Model_NodeJ _ _ _ _ _ _ _ _ _`
       (mp_tac o REWRITE_RULE [CL_Model_NodeJ_def])
  >> qpat_x_assum `CL_NestCtx_hiAt ctx (LENGTH (REVERSE _ ++ prog)) = _` (fn h =>
       qpat_x_assum `CL_Model_stackCtx _ _ _ _ _ (REVERSE _ ++ prog) _ = _` (fn h' =>
         PURE_REWRITE_TAC [h,h',REFL_CLAUSE,IMP_CLAUSES]))
  >> disch_then (qspec_then `\x. ?c j iT.
       CL_Model_InGrp (D:'V CL_Model_LfpDatum) grp c /\ j < D.nctors c /\
       CL_Env_findQ env (D.ctorName c j) = SOME (CL_ConstantInfo_ctorInfo (FST x) (LENGTH ds) (SND x) iT)` mp_tac)
  >> BETA_TAC
  >> impl_tac
  >- (rpt strip_tac
      >> fs [CL_Model_InGrp_def]
      >> `~CL_Expr_hasFvar (CL_Expr_instantiateLevelParams (FST x).levelParams us (FST x).type) /\
          CL_Expr_looseBVarsBounded 0 (CL_Expr_instantiateLevelParams (FST x).levelParams us (FST x).type)` by
           (drule_all frame_ctor_wf >> simp [CL_Expr_hasFvar_instantiateLevelParams,
                                          CL_Expr_looseBVarsBounded_instantiateLevelParams])
      >> use_fact CL_Model_crest_frame
           [SOME [`L`],NONE,SOME [`env`,`phi`,`mp`],NONE,
            SOME [`D`],NONE,NONE,NONE,SOME [`ctx`],NONE,SOME [`lps`],NONE,NONE,SOME [`us`],NONE,
            SOME [`CL_NestCtx_hiAt ctx (LENGTH (prog:CL_NestHole list))`,`ds`],NONE,SOME [`dsa`],NONE,NONE,
            SOME [`grp`],NONE,NONE,SOME [`CL_Model_stackCtx (L:'V CL_SetTheory_ops) env (FST (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)) phi ctx prog Delta0`],NONE,NONE,NONE,
            SOME [`CL_Expr_instantiateLevelParams (FST (x:CL_ConstantVal # num)).levelParams us (FST x).type`,`crest`],NONE,NONE,NONE]
           strip_assume_tac
      >> use_fact CL_Model_crest_read
           [SOME [`L`],NONE,SOME [`env`,`phi`,`mp`],NONE,
            SOME [`D`],NONE,NONE,NONE,SOME [`ctx`],NONE,SOME [`lps`],NONE,NONE,SOME [`us`],NONE,
            SOME [`CL_NestCtx_hiAt ctx (LENGTH (prog:CL_NestHole list))`,`ds`],NONE,SOME [`dsa`],NONE,NONE,
            SOME [`grp`],NONE,SOME [`c`,`j`],NONE,NONE,SOME [`FST (x:CL_ConstantVal # num)`,`SND (x:CL_ConstantVal # num)`,`iT`],NONE]
           strip_assume_tac
      >> gvs []
      >> rename1 `CL_inferTypeCore CL_CheckMode_verified F env FF _ crest = CL_Except_ok ty`
      >> `CL_Model_CtxOk L env (FST mp) phi
                     (LENGTH grp + CL_NestCtx_hiAt ctx (LENGTH (prog:CL_NestHole list)))
                     (REVERSE (CL_Model_grpTys L env (FST mp) phi
                       (CL_NestCtx_hiAt ctx (LENGTH prog)) grp) ++ CL_Model_stackCtx L env (FST mp) phi ctx prog Delta0) crest` by
                   (irule CL_Model_CtxOkP_toCtxOk >> simp [])
      >> (fn (asl,w) =>
           let val ca = rand w
           in use_fact CL_Model_gradedTy_of_sort
                   [SOME [`L`],NONE,SOME [`env`,`FST (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)`],NONE,SOME [`phi`],NONE,
                    SOME [`FF`,`LENGTH (grp:(CL_Name # CL_Expr) list) + CL_NestCtx_hiAt ctx (LENGTH (prog:CL_NestHole list))`,`crest`,`ty`,`u`],
                    NONE,NONE,NONE,SOME [`REVERSE (CL_Model_grpTys (L:'V CL_SetTheory_ops) env (FST (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)) phi
                       (CL_NestCtx_hiAt ctx (LENGTH (prog:CL_NestHole list))) grp) ++ CL_Model_stackCtx L env (FST mp) phi ctx prog Delta0`,`^ca`],
                    NONE,NONE] ACCEPT_TAC (asl,w)
           end))
  >> disch_then irule
  >> rpt strip_tac
  >> irule frame_group_ctor
  >> qexistsl_tac [`ctors`,`ctx`,`CL_NestCtx_hiAt ctx (LENGTH (prog:CL_NestHole list))`,`us`]
  >> fs [ETA_THM]
QED

(* Lean: ConLeche.Model.frameNodes_of  Model_Inductives_PosDerivNodes.lean:348 *)
Theorem CL_Model_frameNodes_of:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(ctx:CL_NestCtx).
          CL_Model_ContCover L env (SND mp) ctx ==>
          (!(FF:num) (Delta0:CL_Term_Term list) (prog:CL_NestHole list) (us:CL_Level list) (ds:CL_Expr list) (grp:(CL_Name # CL_Expr) list) (ts:CL_PosTree list).
             CL_PosD (CL_fueledOps CL_CheckMode_verified FF) env ctx (CL_PosJ_frame prog us ds grp) ts ==>
             CL_Model_FrameNodes L env mp phi ctx Delta0 prog us ds grp ts ==>
             (!(x:CL_Expr).
                MEM x ds ==>
                CL_Expr_WScoped (CL_NestCtx_hiAt ctx (LENGTH prog)) x /\ CL_Expr_looseBVarsBounded 0 x) ==>
             (!(dsa:CL_Term_Term list).
                CL_Verify_DenoteSpine (FST mp) env phi (CL_NestCtx_hiAt ctx (LENGTH prog)) ds dsa ==>
                (!(x:CL_Expr).
                   MEM x ds ==>
                   CL_Model_CtxOkP L env (FST mp) phi (CL_NestCtx_hiAt ctx (LENGTH prog))
                     (CL_Model_stackCtx L env (FST mp) phi ctx prog Delta0)
                     x) ==>
                (!(x:CL_Expr). MEM x ds ==> CL_Expr_LeavesBounded x) ==>
                CL_Model_NodesSem L env (FST mp) phi ctx Delta0 ts))))
Proof
  rpt (gen_tac ORELSE disch_tac)
  >> drule CL_Model_posD_frame_inv >> simp [] >> strip_tac
  >> rename1 `CL_nestContainer ctx _ = SOME (LENGTH ds, cs)`
  >> use_fact CL_Model_key_block
       [SOME [`L`],NONE,SOME [`env`,`mp`],NONE,SOME [`ctx`],NONE,
        SOME [`FST (CL_List_headD grp (CL_instInhabitedName,CL_instInhabitedExpr))`,
              `LENGTH (ds:CL_Expr list)`,`cs`],NONE,NONE,NONE]
       strip_assume_tac
  >> Cases_on `grp` >> fs [CL_List_headD_def]
  >> qpat_x_assum `!p. _ ==> ?nI. CL_nestInstType_CheckM _ _ _ _ _ = _` (qspec_then `h` mp_tac)
  >> simp [] >> strip_tac
  >> drule CL_nestInstType_inv >> strip_tac
  >> `!n. ctx.findQ n = CL_Env_findQ env n` by fs [CL_Model_ContCover_def]
  >> fs [CL_NestInstFacts_def, CL_ConstantInfo_11]
  >> qpat_x_assum `CL_Model_FrameNodes _ _ _ _ _ _ _ _ _ _ _` (fn th =>
       use_fact (REWRITE_RULE [CL_Model_FrameNodes_def, CL_List_headD_def] th)
         [SOME [`D`],NONE,SOME [`mm`],NONE,NONE,SOME [`lps`],NONE,NONE,NONE,
          SOME [`dsa`],NONE,NONE,NONE,NONE,NONE] ACCEPT_TAC)
QED
