Theory CL3_Model_Inductives_TargetNodeDynOf_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Prelude CLT3_Prelude
  CLT3_Kernel_Error CLT_Kernel_Env CLT_Term_Syntax CLT3_Kernel_Name CLT_Kernel_Expr
  CLT3_Kernel_Inductives_Positivity CLT_Kernel_Name CLT3_Kernel_Env CLT_Kernel_Basis_Names CLT_SetTheory_Core
  CLT3_Kernel_ExprOps CL_Kernel_Name_1 CLT_Verify_Shift CLT_Kernel_ExprOps CL3_Model_Cover_1 CL3_Model_Cover_2
  CL3_Model_Cover_3 CL3_Model_Cover_4 CL3_Model_Cover_5 CL3_Verify_Inductives_PosNodes_1
  CL3_Verify_Inductives_PosDeriv_1 CL3_Verify_Inductives_PosDeriv_2 CL3_Verify_Inductives_PosDeriv_3
  CL3_Model_Inductives_ContSem_1 CL3_Model_Inductives_ContSem_2 CL3_Model_Inductives_ContSem_3
  CL3_Model_Inductives_ContSem_4 CL3_Model_Inductives_ContSem_5 CL3_Model_Inductives_BlockRep_1
  CL3_Model_Inductives_BlockRep_2 CL3_Model_Inductives_BlockRep_3 CL3_Model_Inductives_BlockRep_4
  CL3_Model_Inductives_BlockRep_5 CL3_Model_Inductives_ContWalk_1 CL3_Model_Inductives_ContWalk_2
  CL3_Model_Inductives_ContWalk_3 CL3_Model_Inductives_ContWalk_4 CL3_Model_Inductives_ContWalk_5
  CL3_Model_Inductives_ContWalk_6 CL3_Model_Inductives_ContWalk_7 CL3_Model_Inductives_ContWalk_8
  CL3_Model_Inductives_ContWalk_9 CL3_Model_Inductives_ContWalk_10 CL3_Model_Inductives_ContWalk_11
  CL3_Model_Inductives_ContWalk_12 CL3_Model_Inductives_ContWalk_13 CL3_Model_Inductives_ContWalk_14
  CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4
  CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8
  CL3_Model_Inductives_TargetNodeTie_1 CL3_Model_Inductives_TargetNodeTie_2 CL3_Model_Inductives_TargetClass_1
  CL3_Model_Inductives_TargetClass_2 CL3_Model_Inductives_PosDerivMono_1 CL3_Model_Inductives_PosDerivMono_2
  CL3_Model_Inductives_PosDerivMono_3 CL3_Model_Inductives_PosDerivMono_4 CL3_Model_Inductives_PosDerivMono_5
  CL3_Model_Inductives_PosDerivMono_6 CL3_Model_Inductives_PosDerivMono_7 CL3_Model_Inductives_PosDerivMono_8
  CL3_Model_Inductives_PosDerivMono_9 CL3_Model_Inductives_PosDerivMono_10 CL3_Model_Inductives_PosDerivMono_11
  CL3_Verify_Inductives_NestContInv_1 CL3_Verify_Inductives_NestContInv_2 CL3_Kernel_Inductives_Positivity_1
  CL3_Model_Inductives_TargetNodeAdm_1 CL3_Model_Inductives_TargetNodeAdm_2
  CL3_Model_Inductives_TargetNodeAdm_3 CL3_Model_Inductives_TargetNodeAdm_4
  CL3_Model_Inductives_TargetNodeCover_1 CL3_Model_Inductives_TargetNodeCover_2
  CL3_Model_Inductives_TargetNodeCover_3 CL3_Model_Inductives_TargetNodeCover_4
  CL3_Model_Inductives_TargetNodeCover_5 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Kernel_CheckerBase_1
  CL3_Kernel_Inductives_BlockInstall_1 CL3_Model_Inductives_BlockDatum_1 CL3_Model_Inductives_BlockDatum_2
  CL3_Model_Inductives_BlockDatum_3 CL3_Model_Inductives_BlockDatum_4 CL3_Model_Inductives_BlockDatum_5
  CL3_Model_Inductives_TargetNodeDynOf_1 CL3_Model_Inductives_TargetNodeDynOf_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem dyn_mem_eraseDups_loop[local]:
  !xs bs x. MEM x (CL_List_eraseDups_loop xs bs) <=> MEM x xs \/ MEM x bs
Proof
  Induct >> simp [CL_List_eraseDups_loop_def, MEM_REVERSE] >>
  rw [] >> metis_tac []
QED

Theorem dyn_mem_eraseDups[local]:
  MEM x (CL_List_eraseDups xs) <=> MEM x xs
Proof
  simp [CL_List_eraseDups_def, dyn_mem_eraseDups_loop]
QED

Theorem dyn_member_mem[local]:
  LENGTH (D:'V CL_Model_LfpDatum).names = D.k /\ i < D.k ==> MEM (CL_Model_LfpDatum_member D i) D.names
Proof
  rw [CL_Model_LfpDatum_member_def, CL_List_getD_def, oEL_THM,
      CL_Option_getD_def] >> simp [EL_MEM]
QED

(* Specialise a chain of alternating universal quantifiers and premises. *)
fun dyn_from finish th groups =
  let
    fun step th [] = finish th
      | step th [qs] = finish (Q.SPECL qs th)
      | step th (qs::rest) =
          let val sth = Q.SPECL qs th
          in SUBGOAL_THEN (fst (dest_imp (concl sth)))
               (fn prem => step (MP sth prem) rest) >-
             (FIRST_ASSUM ACCEPT_TAC ORELSE asm_simp_tac (srw_ss()) [])
          end
  in step th groups end;

fun dyn_assume th =
  if is_conj (concl th) then CONJUNCTS_THEN2 dyn_assume dyn_assume th
  else if is_exists (concl th) then CHOOSE_THEN dyn_assume th
  else ASSUME_TAC th;

val dyn_take = dyn_from dyn_assume;

(* Lean: ConLeche.Model.dyn_nodeBlock  Model_Inductives_TargetNodeDynOf.lean:152 *)
Theorem CL_Model_dyn_nodeBlock:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(FF:num) (envI:CL_Env) (envC:CL_Env) (mk:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envI (FST mk) /\ CL_Model_EnvModelM L envI (FST mk) (SND mk) ==>
       (!(mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
          CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
          (!(ctx:CL_NestCtx) (d:'V CL_Model_BlockData) (ns:CL_PosTree list).
             CL_Model_DynCtx L FF envI envC mk mpC ctx d ns ==>
             (!(t:CL_PosTree).
                MEM t ns ==>
                MEM (CL_Model_lfpSel L envC mpC (CL_Model_BlockData_toLfp d) (CL_PosTree_key t).cname)
                  (SND mk) /\
                (CL_Model_lfpSel L envC mpC (CL_Model_BlockData_toLfp d) (CL_PosTree_key t).cname).N =
                  (CL_Model_lfpSel L envC mpC (CL_Model_BlockData_toLfp d) (CL_PosTree_key t).cname).k /\
                ALL_DISTINCT
                  (CL_Model_lfpSel L envC mpC (CL_Model_BlockData_toLfp d) (CL_PosTree_key t).cname).names /\
                LENGTH
                  (CL_Model_lfpSel L envC mpC (CL_Model_BlockData_toLfp d) (CL_PosTree_key t).cname).names =
                  (CL_Model_lfpSel L envC mpC (CL_Model_BlockData_toLfp d) (CL_PosTree_key t).cname).k /\
                (!(c:num).
                   c < (CL_Model_lfpSel L envC mpC (CL_Model_BlockData_toLfp d) (CL_PosTree_key t).cname).k ==>
                   CL_Model_InGrp
                     (CL_Model_lfpSel L envC mpC (CL_Model_BlockData_toLfp d) (CL_PosTree_key t).cname)
                     (CL_PosTree_grp t)
                     c) /\
                (?(mm:num).
                   mm < (CL_Model_lfpSel L envC mpC (CL_Model_BlockData_toLfp d) (CL_PosTree_key t).cname).k /\
                   CL_Model_LfpDatum_member
                     (CL_Model_lfpSel L envC mpC (CL_Model_BlockData_toLfp d) (CL_PosTree_key t).cname)
                     mm =
                     FST (CL_List_headD (CL_PosTree_grp t) (CL_instInhabitedName, CL_instInhabitedExpr)) /\
                   (?(cv:CL_ConstantVal) (caps:CL_IndCaps).
                      CL_Env_findQ envI
                        (CL_Model_LfpDatum_member
                           (CL_Model_lfpSel L envC mpC (CL_Model_BlockData_toLfp d) (CL_PosTree_key t).cname)
                           mm) =
                        SOME (CL_ConstantInfo_indInfo cv caps) /\
                      (!(mm':num).
                         mm' <
                           (CL_Model_lfpSel L envC mpC (CL_Model_BlockData_toLfp d) (CL_PosTree_key t).cname).k ==>
                         (?(cv':CL_ConstantVal) (caps':CL_IndCaps).
                            CL_Env_findQ envI
                              (CL_Model_LfpDatum_member
                                 (CL_Model_lfpSel L envC mpC (CL_Model_BlockData_toLfp d)
                                    (CL_PosTree_key t).cname)
                                 mm') =
                              SOME (CL_ConstantInfo_indInfo cv' caps') /\
                            cv'.levelParams = cv.levelParams)) /\
                      CL_Model_lpsOf envC (CL_PosTree_key t).cname = cv.levelParams /\
                      ALL_DISTINCT cv.levelParams /\
                      LENGTH (CL_PosTree_key t).lvls = LENGTH cv.levelParams /\
                      (!(psi':CL_Name -> num).
                         LENGTH
                           ((CL_Model_lfpSel L envC mpC (CL_Model_BlockData_toLfp d) (CL_PosTree_key t).cname).params
                              psi') =
                           LENGTH (CL_PosTree_key t).ds) /\
                      ((?(nP':num) (L1:(CL_ConstantVal # num) list).
                          CL_nestContainer ctx
                            (CL_Model_LfpDatum_member
                               (CL_Model_lfpSel L envC mpC (CL_Model_BlockData_toLfp d)
                                  (CL_PosTree_key t).cname)
                               mm) =
                            SOME (nP', L1) /\
                          L1 <> []) \/
                       ALL_DISTINCT cv.levelParams) /\
                      CL_Model_GrpWf envI ctx
                        (CL_Model_lfpSel L envC mpC (CL_Model_BlockData_toLfp d) (CL_PosTree_key t).cname)
                        (CL_NestCtx_hiAt ctx (LENGTH (CL_PosTree_anc t)))
                        (CL_PosTree_key t).lvls
                        (CL_PosTree_key t).ds
                        (CL_PosTree_grp t)))))))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  qpat_x_assum `CL_Model_DynCtx _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [CL_Model_DynCtx_def]) >>
  rename1 `envC = CL_consBlockCtors nPc memberCtors envI` >>
  `CL_PosNodeOk (CL_fueledOps CL_CheckMode_verified FF) envI ctx t` by
    (first_x_assum irule >> first_assum ACCEPT_TAC) >>
  `CL_PosD (CL_fueledOps CL_CheckMode_verified FF) envI ctx
     (CL_PosJ_frame (CL_PosTree_anc t) (CL_PosTree_key t).lvls (CL_PosTree_key t).ds (CL_PosTree_grp t))
     (CL_PosTree_kids t)` by
    (qpat_x_assum `CL_PosNodeOk _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [CL_PosNodeOk_def]) >> first_assum ACCEPT_TAC) >>
  dyn_from (strip_assume_tac o SIMP_RULE (srw_ss()) []) CL_Model_posD_frame_inv
    [[`envI`,`CL_fueledOps CL_CheckMode_verified FF`,`ctx`,
      `CL_PosJ_frame (CL_PosTree_anc t) (CL_PosTree_key t).lvls (CL_PosTree_key t).ds (CL_PosTree_grp t)`,
      `CL_PosTree_kids t`], []] >>
  rename1 `CL_nestContainer ctx _ = SOME (LENGTH (CL_PosTree_key t).ds, ctorList)` >>
  dyn_take CL_Model_posD_frame_full
    [[`CL_fueledOps CL_CheckMode_verified FF`,`envI`,`ctx`,`CL_PosTree_anc t`,
      `(CL_PosTree_key t).lvls`,`(CL_PosTree_key t).ds`,`CL_PosTree_grp t`,`CL_PosTree_kids t`], []] >>
  rename1 `CL_groupCtors _ _ _ = SOME ctors` >>
  dyn_from (strip_assume_tac o SIMP_RULE (srw_ss()) []) CL_Model_posD_ctors_nodup
    [[`envI`,`CL_fueledOps CL_CheckMode_verified FF`,`ctx`,
      `CL_PosJ_ctors
        (REVERSE (CL_grpNews (CL_PosTree_key t).lvls (CL_PosTree_key t).ds
                   (CL_NestCtx_hiAt ctx (LENGTH (CL_PosTree_anc t))) (CL_PosTree_grp t)) ++ CL_PosTree_anc t)
        (CL_NestCtx_hiAt ctx (LENGTH (CL_PosTree_anc t)) + LENGTH (CL_PosTree_grp t))
        (CL_PosTree_key t).lvls (CL_PosTree_key t).ds (MAP (\x. FST x) (CL_PosTree_grp t))
        (CL_grpHoles (CL_NestCtx_hiAt ctx (LENGTH (CL_PosTree_anc t))) (CL_PosTree_grp t)) ctors`,
      `CL_PosTree_kids t`], []] >>
  `?p ps. CL_PosTree_grp t = p::ps` by
    (Cases_on `CL_PosTree_grp t` >> fs []) >>
  rename1 `CL_PosTree_grp t = pHead::pTail` >>
  `MEM pHead (CL_PosTree_grp t)` by simp [] >>
  `MEM (FST (CL_List_headD (CL_PosTree_grp t) (CL_instInhabitedName, CL_instInhabitedExpr)))
       (MAP (\x. FST x) (CL_PosTree_grp t))` by simp [CL_List_headD_def] >>
  dyn_take CL_Model_posNodeOk_blk
    [[`L`],[`envI`,`mk`],[`ctx`,`CL_fueledOps CL_CheckMode_verified FF`],[`t`],
     [`FST (CL_List_headD (CL_PosTree_grp t) (CL_instInhabitedName, CL_instInhabitedExpr))`],[]] >>
  rename1 `MEM (CL_PosTree_key t).cname (Dold:'V CL_Model_LfpDatum).names` >>
  `MEM Dold (SND mpC)` by (first_x_assum irule >> first_assum ACCEPT_TAC) >>
  dyn_take CL_Model_lfp_namesLen [[`L`],[`envI`,`mk`],[`Dold`],[]] >>
  dyn_take CL_Model_exists_member_of_mem_names [[`Dold`],[`(CL_PosTree_key t).cname`],[]] >>
  rename1 `CL_Model_LfpDatum_member Dold i = (CL_PosTree_key t).cname` >>
  dyn_take CL_Model_LfpCover_member_find [[`L`],[`envC`,`mpC`],[`Dold`],[`i`],[]] >>
  rename1 `CL_Env_findQ envC (CL_Model_LfpDatum_member Dold i) = SOME (CL_ConstantInfo_indInfo cvC capsC)` >>
  `CL_Env_findQ envC (CL_PosTree_key t).cname = SOME (CL_ConstantInfo_indInfo cvC capsC)` by metis_tac [] >>
  dyn_take CL_Model_lfpSel_spec
    [[`L`],[`envC`,`mpC`],[`[]`],[`CL_Model_BlockData_toLfp d`,`Dold`],
      [`(CL_PosTree_key t).cname`],[`cvC`,`capsC`],[]] >>
  dyn_take CL_Model_lfp_names_all
    [[`L`],[`envC`,`mpC`],[`[]`],[`Dold`],[`(CL_PosTree_key t).cname`],[`cvC`,`capsC`],[]] >>
  qabbrev_tac `D = CL_Model_lfpSel L envC mpC (CL_Model_BlockData_toLfp d) (CL_PosTree_key t).cname` >>
  `(D:'V CL_Model_LfpDatum).names = (Dold:'V CL_Model_LfpDatum).names` by metis_tac [] >>
  `MEM D (SND mk)` by
    (`D = CL_Model_BlockData_toLfp d \/ MEM D (SND mk)` by
       (first_x_assum irule >> first_assum ACCEPT_TAC) >> metis_tac []) >>
  dyn_take CL_Model_lfp_namesLen [[`L`],[`envI`,`mk`],[`D`],[]] >>
  `CL_Model_ContBlockOk envI ctx D` by
    (qpat_x_assum `CL_Model_ContCover _ _ _ _` mp_tac >>
     simp [CL_Model_ContCover_def]) >>
  `(D:'V CL_Model_LfpDatum).N = D.k` by
    (qpat_x_assum `CL_Model_LfpCover _ _ _ _` mp_tac >> simp [CL_Model_LfpCover_def]) >>
  `!(n:CL_Name). ctx.findQ n = CL_Env_findQ envI n` by
    (qpat_x_assum `CL_Model_ContCover _ _ _ _` mp_tac >> simp [CL_Model_ContCover_def]) >>
  `MEM (FST (CL_List_headD (CL_PosTree_grp t) (CL_instInhabitedName, CL_instInhabitedExpr))) (D:'V CL_Model_LfpDatum).names` by
    metis_tac [] >>
  dyn_take CL_Model_exists_member_of_mem_names
    [[`D`],[`FST (CL_List_headD (CL_PosTree_grp t) (CL_instInhabitedName, CL_instInhabitedExpr))`],[]] >>
  rename1 `CL_Model_LfpDatum_member D mm = FST (CL_List_headD _ _)` >>
  dyn_take CL_Model_nestContainer_find
    [[`ctx`,`FST (CL_List_headD (CL_PosTree_grp t) (CL_instInhabitedName, CL_instInhabitedExpr))`,
      `(LENGTH (CL_PosTree_key t).ds, ctorList)`],[]] >>
  rename1 `ctx.findQ _ = SOME (CL_ConstantInfo_indInfo cv caps)` >>
  `CL_Env_findQ envI (CL_Model_LfpDatum_member D mm) = SOME (CL_ConstantInfo_indInfo cv caps)` by metis_tac [] >>
  `CL_nestContainer ctx (CL_Model_LfpDatum_member D mm) = SOME (LENGTH (CL_PosTree_key t).ds, ctorList)` by metis_tac [] >>
  dyn_take CL_Model_contBlock_facts
    [[`L`],[`envI`,`mk`],[`ctx`],[`D`],[`mm`],[`cv`,`caps`],
     [`LENGTH (CL_PosTree_key t).ds`,`ctorList`],[]] >>
  rename1 `(cv:CL_ConstantVal).levelParams = lps` >>
  (Q.SUBGOAL_THEN `(?nP' cs. CL_nestContainer ctx (CL_Model_LfpDatum_member D mm) = SOME (nP',cs) /\ cs <> []) \/
      ALL_DISTINCT lps` ASSUME_TAC >- metis_tac []) >>
  `MEM (CL_Model_LfpDatum_member D mm) (MAP (\x. FST x) (CL_PosTree_grp t))` by metis_tac [] >>
  dyn_take CL_Model_frame_lps_nodup
    [[`L`],[`envI`,`mk`],[`ctx`],[`D`],[`mm`],[`lps`],
     [`LENGTH (CL_PosTree_key t).ds`,`CL_PosTree_grp t`],[`ctors`],[],[],[]] >>
  `caps.all = (D:'V CL_Model_LfpDatum).names` by
    (qpat_x_assum `CL_Model_ContBlockOk _ _ _` mp_tac >>
     simp [CL_Model_ContBlockOk_def] >> metis_tac []) >>
  `CL_nestBlockOf ctx (FST (CL_List_headD (CL_PosTree_grp t) (CL_instInhabitedName, CL_instInhabitedExpr))) = (D:'V CL_Model_LfpDatum).names` by
    (simp [CL_nestBlockOf_def] >> asm_simp_tac (srw_ss()) []) >>
  qpat_x_assum `!p. MEM p (CL_PosTree_grp t) ==> ?nI. CL_nestInstType_CheckM _ _ _ _ _ = _`
    (fn th => assume_tac th >> strip_assume_tac (MP (Q.SPEC `pHead` th) (ASSUME ``MEM pHead (CL_PosTree_grp t)``))) >>
  qpat_x_assum `CL_nestInstType_CheckM _ _ _ _ _ = CL_Except_ok (_,SND pHead)`
    (dyn_assume o MATCH_MP CL_nestInstType_inv) >>
  `LENGTH (CL_PosTree_key t).lvls = LENGTH cv.levelParams` by
    gvs [CL_NestInstFacts_def, CL_List_headD_def, CL_NestKey_accessors, CL_NestKey_accfupds] >>
  dyn_take CL_Model_posNodeOk_lps
    [[`L`],[`envI`,`envC`,`mk`],[`mpC`],[`ctx`,`CL_fueledOps CL_CheckMode_verified FF`],[],
     [`nPc`,`memberCtors`],[`t`],
     [`FST (CL_List_headD (CL_PosTree_grp t) (CL_instInhabitedName, CL_instInhabitedExpr))`],[]] >>
  dyn_take CL_Model_blk_lps_envC
    [[`L`],[`envI`,`envC`,`mk`],[`mpC`],[`ctx`],[],[`nPc`,`memberCtors`],[`D`],[]] >>
  `CL_Env_findQ envC (CL_Model_LfpDatum_member D mm) = SOME (CL_ConstantInfo_indInfo cv caps)` by
    metis_tac [CL_ConstantInfo_11, SOME_11] >>
  `CL_Model_lpsOf envC (CL_PosTree_key t).cname = cv.levelParams` by
    (qpat_x_assum `CL_Model_lpsOf envC _ = CL_Model_lpsOf envC _` SUBST1_TAC >>
     qpat_x_assum `CL_Model_LfpDatum_member D mm = _` (SUBST1_TAC o SYM) >>
     simp [CL_Model_lpsOf_def, CL_ConstantInfo_toConstantVal_def]) >>
  dyn_take CL_Model_posD_frame_ktys
    [[`CL_fueledOps CL_CheckMode_verified FF`,`envI`,`ctx`,`CL_PosTree_anc t`,
      `(CL_PosTree_key t).lvls`,`(CL_PosTree_key t).ds`,`CL_PosTree_grp t`,`CL_PosTree_kids t`], []] >>
  dyn_from (strip_assume_tac o REWRITE_RULE [CL_Model_GrpOk_def]) CL_Model_frame_grpOk
    [[`L`],[`envI`,`mk`],[`ctx`,`FF`],
     [`CL_NestCtx_hiAt ctx (LENGTH (CL_PosTree_anc t))`, `(CL_PosTree_key t).lvls`,
      `(CL_PosTree_key t).ds`,`CL_PosTree_grp t`],[],[],[],[],[`D`],[`mm`],[],[`lps`],[]] >>
  `ALL_DISTINCT (D:'V CL_Model_LfpDatum).names` by fs [CL_Model_ContBlockOk_def] >>
  `!c. c < D.k ==> CL_Model_InGrp D (CL_PosTree_grp t) c` by
    (gen_tac >> disch_tac >> REWRITE_TAC [CL_Model_InGrp_def] >>
     conj_tac >- first_assum ACCEPT_TAC >>
     `MEM (CL_Model_LfpDatum_member D c) (D:'V CL_Model_LfpDatum).names` by
       (irule dyn_member_mem >> asm_simp_tac bool_ss []) >>
     qpat_x_assum `MAP _ (CL_PosTree_grp t) = _` SUBST1_TAC >>
     REWRITE_TAC [CL_nestFrameMates_def, MEM, MEM_FILTER, dyn_mem_eraseDups] >>
     qpat_x_assum `CL_nestBlockOf ctx _ = (D:'V CL_Model_LfpDatum).names` SUBST1_TAC >>
     qpat_x_assum `MEM (CL_Model_LfpDatum_member D c) (D:'V CL_Model_LfpDatum).names`
       (fn th => REWRITE_TAC [th]) >>
     simp []) >>
  rpt (conj_tac >- (first_assum ACCEPT_TAC)) >>
  qexists_tac `mm` >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl_tac [`cv`,`caps`] >>
  asm_simp_tac bool_ss [] >> metis_tac []
QED
