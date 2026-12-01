Theory CL3_Model_Inductives_GenNodeList_6
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation
  pred_set pair CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Env
  CLT3_Kernel_ExprOps CLT3_Kernel_FEnv CLT3_Kernel_Inductives_BlockShape
  CLT3_Kernel_Inductives_ClassRead CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Inductives_RecCheck
  CLT_Kernel_Basis_Names CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Name CLT_Verify_EnvWF
  CLT_Kernel_CoreDefs CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Env CLT_Term_Syntax CLT_SetTheory_Derive_Pt CLT_Kernel_Level
  CLT_Verify_Inductives_NestedRead CLT3_Kernel_Inductives_BlockInstall CLT_Semantics_Sat
  CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_SetModel_TupleTower CLT3_Kernel_CheckerBase
  CL3_Kernel_CheckerBase_1 CL3_Kernel_Inductives_RecCheck_1 CL3_Verify_Inductives_PosNodes_1
  CL3_Verify_Inductives_PosDerivFun_3 CL3_Model_Inductives_TargetNodeSem_2
  CL3_Model_Inductives_TargetNodeSem_3 CL3_Model_Inductives_PosDerivNodes_1
  CL3_Model_Inductives_BlockPosRun_1 CL3_Model_Inductives_BlockPosRun_7
  CL3_Model_Inductives_DeclBlock_5 CL3_Model_Inductives_FormerInEnv_1 CL3_Verify_Inductives_PosAnn_1
  CL3_Verify_Inductives_PosAnn_3 CL3_Model_Inductives_PosDerivTie_1
  CL3_Verify_Inductives_PosDerivInv_7 CL3_Model_Inductives_BlockStageCtors_1
  CL3_Model_Inductives_BlockStageCtors_2 CL3_Model_Inductives_BlockDatum_1
  CL3_Model_Inductives_BlockDatum_2 CL3_Model_Inductives_BlockDatum_4
  CL3_Model_Inductives_LfpCover_1 CL3_Model_Inductives_GenNodeList_5
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem nodeList_getD:
  oEL i xs = SOME x ==> CL_List_getD xs i d = x
Proof
  simp [CL_List_getD_def, CL_Option_getD_def]
QED

Theorem nodeList_oEL_MEM:
  oEL i xs = SOME x ==> MEM x xs
Proof
  simp [oEL_EQ_EL] >> metis_tac [MEM_EL]
QED

Theorem nodeList_ann_get:
  oEL i ss = SOME (t,p) ==>
  CL_List_getD (MAP FST ss) i d = t /\ CL_List_getD ss i e = (t,p)
Proof
  simp [CL_List_getD_def, CL_Option_getD_def, oEL_EQ_EL, oEL_THM] >>
  strip_tac >> fs [EL_MAP] >> metis_tac [FST]
QED

Theorem nodeList_ann_fst:
  oEL i ss = SOME e ==> CL_List_getD (MAP FST ss) i d = FST e
Proof
  Cases_on ‘e’ >> simp [nodeList_ann_get]
QED

Theorem nodeList_parents:
  (!r. MEM r roots ==> CL_PosTree_occ r = []) ==>
  ?par. CL_Model_ParentPtrs (CL_PosTree_forest roots) par
Proof
  strip_tac >>
  qspec_then ‘roots’ strip_assume_tac CL_PosTree_annF_spec >>
  qabbrev_tac ‘ss = CL_PosTree_annF 0 0 roots’ >>
  qexists_tac ‘\b. SND (CL_List_getD ss (b - 1) ARB)’ >>
  qpat_x_assum ‘MAP _ ss = _’ (SUBST1_TAC o SYM) >>
  fs [CL_Model_ParentPtrs_def, CL_AnnParOk_def, CL_AnnKidsOk_def, ETA_THM] >>
  conj_tac
  >- (gen_tac >> rpt (disch_then strip_assume_tac) >>
      ‘b - 1 < LENGTH ss’ by decide_tac >>
      Cases_on ‘EL (b - 1) ss’ >>
      ‘oEL (b - 1) ss = SOME (q,r)’ by simp [oEL_THM] >>
      drule_then assume_tac nodeList_ann_get >> fs [] >>
      qpat_x_assum ‘oEL (b - 1) ss = SOME (q,r)’ (fn h =>
        qpat_x_assum ‘!q u p. _ ==> p = 0 /\ _ \/ _’
          (strip_assume_tac o (fn th => MATCH_MP th h) o Q.SPECL [‘b - 1’,‘q’,‘r’]))
      >- metis_tac [] >>
      drule_then assume_tac nodeList_ann_fst >> fs [] >> decide_tac) >>
  gen_tac >> rpt (disch_then strip_assume_tac) >> gen_tac >> strip_tac >>
  ‘b - 1 < LENGTH ss’ by decide_tac >>
  Cases_on ‘EL (b - 1) ss’ >>
  ‘oEL (b - 1) ss = SOME (q,r)’ by simp [oEL_THM] >>
  drule_then assume_tac nodeList_ann_get >> fs [] >>
  qpat_x_assum ‘oEL (b - 1) ss = SOME (q,r)’ (fn h =>
    qpat_x_assum ‘!q u p. _ ==> !k. _’
      (mp_tac o Q.SPEC ‘k’ o (fn th => MATCH_MP th h) o Q.SPECL [‘b - 1’,‘q’,‘r’])) >>
  impl_tac >- simp [] >>
  strip_tac >> qexists_tac ‘q' + 1’ >>
  ‘b - 1 + 1 = b’ by decide_tac >> fs [] >>
  drule_then assume_tac nodeList_ann_get >> fs [] >>
  fs [oEL_EQ_EL] >> decide_tac
QED

Theorem nodeList_WF_ctor:
  CL_EnvWF env /\ CL_Env_findQ env (cv:CL_ConstantVal).name = SOME (CL_ConstantInfo_ctorInfo cv np nFields nm) ==>
  ~CL_Expr_hasFvar cv.type /\ CL_Expr_looseBVarsBounded 0 cv.type
Proof
  ‘!(xs:CL_ConstantInfo list) P x. FIND P xs = SOME x ==> MEM x xs’ by
    (Induct >> simp [FIND_thm] >> rpt gen_tac >> IF_CASES_TAC >> simp [] >> metis_tac []) >>
  strip_tac >>
  ‘MEM (CL_ConstantInfo_ctorInfo cv np nFields nm) env.consts’ by
    (fs [CL_Env_findQ_def] >> metis_tac []) >>
  ‘CL_ConstWF env (CL_ConstantInfo_ctorInfo cv np nFields nm)’ by
    (fs [CL_EnvWF_def] >> metis_tac []) >>
  fs [CL_ConstWF_def, CL_ConstantInfo_toConstantVal_def]
QED

Theorem nodeList_forest_flat:
  MEM t (CL_PosTree_forest (FLAT tss)) <=>
  ?ts. MEM ts tss /\ MEM t (CL_PosTree_forest ts)
Proof
  simp [CL_Model_PosTree_mem_forest_iff, MEM_FLAT] >> metis_tac []
QED

Theorem nodeList_forest_pack:
  (!ts. MEM ts tss ==>
    (!r. MEM r ts ==> CL_PosTree_occ r = []) /\
    (!t. MEM t (CL_PosTree_forest ts) ==> good t)) ==>
  ?ns. (!ts t. MEM ts tss /\ MEM t (CL_PosTree_forest ts) ==> MEM t ns) /\
    (!t. MEM t ns ==> good t) /\
    (!t k. MEM t ns /\ MEM k (CL_PosTree_kids t) ==> MEM k ns) /\
    (!t. MEM t ns /\ CL_PosTree_occ t <> [] ==> ?p. MEM p ns /\ MEM t (CL_PosTree_kids p)) /\
    (?par. CL_Model_ParentPtrs ns par)
Proof
  strip_tac >> qexists_tac ‘CL_PosTree_forest (FLAT tss)’ >>
  ‘!r. MEM r (FLAT tss) ==> CL_PosTree_occ r = []’ by metis_tac [MEM_FLAT] >>
  rpt conj_tac
  >- metis_tac [nodeList_forest_flat]
  >- metis_tac [nodeList_forest_flat]
  >- metis_tac [CL_Model_PosTree_mem_forest_kid]
  >- metis_tac [CL_Model_PosTree_forest_parent]
  >- metis_tac [nodeList_parents]
QED

(* Specialize alternating binders and premises without simplifying away the
   next binder. Leave all premises to be discharged in the local context. *)
fun nodeList_specialize th [] = DISCH_ALL th
  | nodeList_specialize th (q::qs) =
      if is_imp (concl th) then nodeList_specialize (UNDISCH th) (q::qs)
      else nodeList_specialize (Q.SPEC q th) qs;

(* Lean: ConLeche.Model.genRecCtx_nodes  Model_Inductives_GenNodeList.lean:462 *)
Theorem CL_Model_genRecCtx_nodes:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(FF:num) (block:CL_ConstantInfo list) (envC:CL_Env) (envI:CL_Env) (pp:CL_BlockShape) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       (!(dR:'V CL_Model_BlockData) (isRecR:bool) (A:num -> (CL_Name -> num) -> CL_Term_Term) (kindsR:CL_NestFieldKind list list list) (nfsR:CL_Expr list list) (posR:CL_NestState) (nested:bool).
          CL_Model_RecCtxBase L FF envC envI pp mpC dR isRecR A kindsR nfsR posR ==>
          (!(R:CL_ConstantVal list # CL_ClassRead # CL_NestCtx # CL_Expr list # CL_ClassKey list # CL_TargetMajor list # CL_NestState # CL_TargetMajor list # CL_ClassCtor list list # CL_Expr list # CL_Expr list # CL_ConstantVal list).
             CL_GenRecRun CL_CheckMode_verified FF (CL_mkFEnv envI) envI (CL_mkFEnv envC) pp nested posR block out (FST R) (FST (SND R)) (FST (SND (SND R))) (FST (SND (SND (SND R)))) (FST (SND (SND (SND (SND R))))) (FST (SND (SND (SND (SND (SND R)))))) (FST (SND (SND (SND (SND (SND (SND R))))))) (FST (SND (SND (SND (SND (SND (SND (SND R)))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND R))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND R)))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) ==>
             (!(mk:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
                CL_Model_EnvModel L envI (FST mk) /\ CL_Model_EnvModelM L envI (FST mk) (SND mk) ==>
                CL_Model_LfpCover L envI (SND mk) (CL_BlockShape_memberNames pp) ==>
                CL_Model_BlockHoleCtxFacts L envI (FST mk) dR (CL_BlockShape_lps pp) (CL_BlockShape_formers pp) pp isRecR ==>
                (?(fvsP:CL_Expr list) (ns:CL_PosTree list).
                   (FST (SND (SND R))) = (CL_BlockShape_nestCtx pp fvsP (CL_Env_findQ envI)) /\
                   (!(t:CL_PosTree). MEM t ns ==> CL_PosNodeOk (CL_fueledOps CL_CheckMode_verified FF) envI (CL_BlockShape_nestCtx pp fvsP (CL_Env_findQ envI)) t) /\
                   (!(t:CL_PosTree). MEM t ns ==> (!(k:CL_PosTree). MEM k (CL_PosTree_kids t) ==> MEM k ns)) /\
                   (!(t:CL_PosTree). MEM t ns ==> CL_PosTree_occ t <> [] ==> (?(p:CL_PosTree). MEM p ns /\ MEM t (CL_PosTree_kids p))) /\
                   (!(t:CL_PosTree). MEM t ns ==>
                      (!(psi:CL_Name -> num).
                         CL_Model_NodeSemAt L envI (FST mk) psi (CL_BlockShape_nestCtx pp fvsP (CL_Env_findQ envI)) (REVERSE (CL_Model_BlockData_holeCtx dR psi)) t)) /\
                   (!(t:CL_PosTree). MEM t ns ==>
                      CL_FrameRec (CL_fueledOps CL_CheckMode_verified FF) envI (CL_BlockShape_nestCtx pp fvsP (CL_Env_findQ envI)) (FST (SND (SND (SND (SND (SND (SND R))))))).ctorNfs (CL_PosTree_anc t) (CL_PosTree_key t).lvls (CL_PosTree_key t).ds (CL_PosTree_grp t)) /\
                   CL_Model_MemberForests FF envI pp nfsR fvsP (FST (SND (SND (SND (SND (SND (SND R))))))).ctorNfs ns /\
                   (?(par:num -> num). CL_Model_ParentPtrs ns par) /\
                   (!(c:num).
                      c < LENGTH (CL_tgtRs out) ==>
                      (CL_Model_tgtMajor out c).member = NONE ==>
                      (?(t:CL_PosTree). MEM t ns /\ CL_Model_NodeMajor FF envC pp (MAP (\(x:CL_ConstantVal). x.type) (CL_BlockShape_formers pp)) (CL_BlockShape_nestCtx pp fvsP (CL_Env_findQ envI)) (CL_Model_tgtMajor out c) t)))))))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  rpt gen_tac >> strip_tac >> gen_tac >> strip_tac >>
  gen_tac >> rpt strip_tac >>
  ‘CL_EnvWF envI’ by fs [CL_Model_EnvModel_def] >>
  ‘CL_EnvWF envC’ by fs [CL_Model_EnvModel_def] >>
  qpat_x_assum ‘CL_Model_RecCtxBase _ _ _ _ _ _ _ _ _ _ _ _’
    (strip_assume_tac o REWRITE_RULE [CL_Model_RecCtxBase_def]) >>
  ‘!cv. MEM cv (CL_BlockShape_formers pp) ==> ~CL_Expr_hasFvar cv.type’ by
    (qspec_then ‘L’ mp_tac CL_Model_formers_closed >> simp [] >>
     disch_then (qspecl_then [‘envI’, ‘FST mk’] mp_tac) >> simp [] >>
     disch_then (qspecl_then [‘CL_BlockShape_formers pp’, ‘\c. CL_blockCapsAt pp c isRecR’,
       ‘\c cvTb. CL_Model_FormerData L envI (FST mk) cvTb (dR.nP + CL_Model_BlockData_nIdxAt dR c) dR.resSort (dR.ppsM c)’] mp_tac) >>
     fs [CL_Model_BlockHoleCtxFacts_def]) >>
  ‘!c cs j ctor. oEL c (CL_BlockShape_memberCtors pp) = SOME cs /\ oEL j cs = SOME ctor ==>
     oEL j (dR.ctorsM c) = SOME ctor /\ ~CL_Expr_hasFvar (FST ctor).type /\
     CL_Expr_looseBVarsBounded 0 (FST ctor).type’ by
    (rpt gen_tac >> strip_tac >>
     ‘c < LENGTH (CL_BlockShape_memberCtors pp)’ by fs [oEL_EQ_EL] >>
     ‘cs = dR.ctorsM c’ by metis_tac [optionTheory.SOME_11] >>
     ‘c < dR.k’ by (fs [CL_Model_BlockNamesOk_def] >> metis_tac []) >>
     qpat_x_assum ‘CL_Model_BlockCtorsCore _ _ _ _ _ _ _ _ _ _’
       (strip_assume_tac o REWRITE_RULE [CL_Model_BlockCtorsCore_def]) >>
     ‘CL_Env_findQ envC (FST ctor).name = SOME (CL_ConstantInfo_ctorInfo (FST ctor) dR.nP (SND ctor) (CL_Model_BlockData_memberName dR c))’ by metis_tac [] >>
     drule_all nodeList_WF_ctor >> gvs []) >>
  ‘!c cs. oEL c (CL_BlockShape_memberCtors pp) = SOME cs ==>
     !j ctor. oEL j cs = SOME ctor ==> ~CL_Expr_hasFvar (FST ctor).type’ by metis_tac [] >>
  ‘!c cs. oEL c (CL_BlockShape_memberCtors pp) = SOME cs ==>
     !ctor. MEM ctor cs ==> (FST ctor).levelParams = CL_BlockShape_lps pp’ by
    (rpt strip_tac >> ‘?j. oEL j cs = SOME ctor’ by metis_tac [oEL_EQ_EL,MEM_EL] >>
     fs [CL_Model_BlockHoleCtxFacts_def] >> metis_tac []) >>
  ‘MAP (\(x:CL_MemberShape). x.cvT) pp.members = CL_BlockShape_formers pp’ by
    (qspec_then ‘L’ mp_tac CL_Model_blockMembers_read >> simp [] >>
     disch_then (qspecl_then [‘pp’,‘pk’,‘uOfD’,‘ppsOf’,‘CL_BlockShape_formers pp’] mp_tac) >>
     fs [CL_Model_BlockCtorsStage_def]) >>
  qspecl_then [‘envC’,‘envI’] mp_tac CL_Model_genOutsideClass_reachedNode >>
  simp [] >> disch_then (qspecl_then [‘FF’,‘pp’,‘kindsR’,‘nfsR’,‘posR’,‘nested’,‘block’,‘out’] mp_tac) >>
  simp [] >> disch_then (qspec_then ‘R’ mp_tac) >> simp [] >>
  rpt (impl_tac >- (first_assum ACCEPT_TAC ORELSE (fs [] >> NO_TAC))) >> strip_tac >>
  qspec_then ‘envI’ mp_tac CL_Model_checkBlockPositivity_derivM >>
  simp [] >> disch_then (qspecl_then [‘FF’,‘pp’,‘kindsR’,‘nfsR’,‘posR’] mp_tac) >>
  simp [] >> rpt (impl_tac >- (first_assum ACCEPT_TAC ORELSE (fs [] >> NO_TAC))) >> strip_tac >>
  ‘CL_NestRootOk (CL_BlockShape_nestCtx pp fvsP (CL_Env_findQ envI))’ by
    (irule CL_nestRootOk_of_open >> qexistsl_tac [‘cvTa0.type’,‘rest’] >> simp [CL_BlockShape_nestCtx_def]) >>
  ‘CL_Model_ContCover L envI (SND mk) (CL_BlockShape_nestCtx pp fvsP (CL_Env_findQ envI))’ by
    (qspec_then ‘L’ mp_tac CL_Model_contCover_of >> simp [] >>
     disch_then (qspecl_then [‘envI’,‘mk’] mp_tac) >> simp [] >>
     disch_then (qspec_then ‘CL_BlockShape_nestCtx pp fvsP (CL_Env_findQ envI)’ mp_tac) >>
     simp [CL_BlockShape_nestCtx_def]) >>
  ‘dR.memberNames = CL_BlockShape_memberNames pp /\ dR.nP = pp.nP /\ dR.k = LENGTH dR.memberNames’ by
    (qpat_x_assum ‘dR = CL_Model_blockDataOf _ _ _ _ _’ SUBST1_TAC >>
     simp [CL_Model_blockDataOf_def, CL_Model_blockDataPre_def, CL_Model_BlockData_withPhi_def,
           CL_BlockShape_k_def, CL_BlockShape_memberNames_def]) >>
  qpat_x_assum ‘dR = CL_Model_blockDataOf _ _ _ _ _’
    (fn th => assume_tac (EQ_MP (SYM (SPEC (concl th) markerTheory.Abbrev_def)) th)) >>
  qabbrev_tac ‘ctx = CL_BlockShape_nestCtx pp fvsP (CL_Env_findQ envI)’ >>
  qabbrev_tac ‘ops = CL_fueledOps CL_CheckMode_verified FF’ >>
  qabbrev_tac ‘tbl = (FST (SND (SND (SND (SND (SND (SND R))))))).ctorNfs’ >>
  ‘!m cs j ctor crest ks tyN ts. oEL m (CL_BlockShape_memberCtors pp) = SOME cs /\
     oEL j cs = SOME ctor /\ CL_nestCrest ctx.names (MAP CL_Level_param (CL_BlockShape_lps pp)) fvsP holes (FST ctor).type = SOME crest /\
     CL_MemberCtorD ops envI ctx (SND ctor) crest ks tyN ts ==>
     !psi. CL_Model_NodesSem L envI (FST mk) psi ctx (REVERSE (CL_Model_BlockData_holeCtx dR psi)) ts’ by
    (rpt strip_tac >>
     qpat_x_assum ‘!c cs. oEL c _ = SOME cs ==> !j ctor. _ ==> ?cr ts. _’
       (qspecl_then [‘m’,‘cs’] mp_tac) >> simp [] >>
     disch_then (qspecl_then [‘j’,‘ctor’] mp_tac) >> simp [] >> strip_tac >>
     qpat_x_assum ‘!c cs j ctor. _ ==> oEL j (dR.ctorsM c) = _ /\ _’
       (qspecl_then [‘m’,‘cs’,‘j’,‘ctor’] mp_tac) >> simp [] >> strip_tac >>
     mp_tac (nodeList_specialize CL_Model_memberCtor_nodesSem
       [‘L’,‘envI’,‘mk’,‘FF’,‘dR’,‘CL_BlockShape_lps pp’,‘CL_BlockShape_formers pp’,‘pp’,‘isRecR’,‘pp’,
        ‘cvTa0’,‘fvsP’,‘rest’,‘holes’,‘m’,‘j’,‘ctor’,‘crest’,‘ty’,‘u’,‘tyN’,‘ks’,‘ts’,‘psi’]) >>
     fs [Abbr ‘ctx’, Abbr ‘ops’, CL_fueledOps_def]) >>
  ‘!key ts. CL_PosD ops envI ctx (CL_PosJ_seed key) ts ==>
     !psi. CL_Model_NodesSem L envI (FST mk) psi ctx (REVERSE (CL_Model_BlockData_holeCtx dR psi)) ts’ by
    (rpt strip_tac >> mp_tac (nodeList_specialize CL_Model_seed_nodesSem
       [‘L’,‘envI’,‘mk’,‘FF’,‘dR’,‘CL_BlockShape_lps pp’,‘CL_BlockShape_formers pp’,‘pp’,‘isRecR’,‘pp’,
        ‘cvTa0’,‘fvsP’,‘rest’,‘holes’,‘key’,‘ts’,‘psi’]) >> fs [Abbr ‘ctx’, Abbr ‘ops’]) >>
  qabbrev_tac ‘good = \t. CL_PosNodeOk ops envI ctx t /\
    (!psi. CL_Model_NodeSemAt L envI (FST mk) psi ctx (REVERSE (CL_Model_BlockData_holeCtx dR psi)) t) /\
    CL_FrameRec ops envI ctx tbl (CL_PosTree_anc t) (CL_PosTree_key t).lvls (CL_PosTree_key t).ds (CL_PosTree_grp t)’ >>
  qabbrev_tac ‘ok = \ts. (!r. MEM r ts ==> CL_PosTree_occ r = []) /\
    (!t. MEM t (CL_PosTree_forest ts) ==> good t)’ >>
  ‘!m cs j ctor crest ks tyN ts. oEL m (CL_BlockShape_memberCtors pp) = SOME cs /\ oEL j cs = SOME ctor /\
     CL_nestCrest ctx.names (MAP CL_Level_param (CL_BlockShape_lps pp)) fvsP holes (FST ctor).type = SOME crest /\
     CL_MemberCtorD ops envI ctx (SND ctor) crest ks tyN ts /\ CL_TreeRec ops envI ctx tbl ts ==> ok ts’ by
    (rpt strip_tac >> drule_then strip_assume_tac CL_memberCtorD_nodes >>
     ‘!psi. CL_Model_NodesSem L envI (FST mk) psi ctx (REVERSE (CL_Model_BlockData_holeCtx dR psi)) ts’ by metis_tac [] >>
     fs [Abbr ‘ok’, Abbr ‘good’, CL_Model_NodesSem_def, CL_TreeRec_def]) >>
  ‘!key ts. CL_PosD ops envI ctx (CL_PosJ_seed key) ts /\ CL_TreeRec ops envI ctx tbl ts ==> ok ts’ by
    (rpt strip_tac >> drule_then strip_assume_tac CL_seedD_nodes >>
     ‘!psi. CL_Model_NodesSem L envI (FST mk) psi ctx (REVERSE (CL_Model_BlockData_holeCtx dR psi)) ts’ by metis_tac [] >>
     fs [Abbr ‘ok’, Abbr ‘good’, CL_Model_NodesSem_def, CL_TreeRec_def]) >>
  ‘!c. ?ts. ok ts /\ (c < LENGTH out /\ (CL_Model_tgtMajor out c).member = NONE ==>
     ?t. MEM t (CL_PosTree_forest ts) /\ CL_Model_NodeMajor FF envC pp
       (MAP (\(x:CL_ConstantVal). x.type) (CL_BlockShape_formers pp)) ctx (CL_Model_tgtMajor out c) t)’ by
    (gen_tac >> Cases_on ‘c < LENGTH out /\ (CL_Model_tgtMajor out c).member = NONE’ >> fs []
     >- (qpat_x_assum ‘!c. c < LENGTH out ==> _’ (qspec_then ‘c’ mp_tac) >> simp [] >> strip_tac >>
         (qexists_tac ‘ts’ >> conj_tac >- metis_tac [] >>
          qexists_tac ‘t’ >> simp [CL_Model_PosTree_mem_forest_of_reached])) >>
     qexists_tac ‘[]’ >> simp [Abbr ‘ok’,CL_PosTree_nodes_def]) >>
  pop_assum (Q.X_CHOOSE_THEN ‘tsC’ assume_tac o CONV_RULE SKOLEM_CONV) >>
  ‘!m j. ?ts. ok ts /\
     !cs ctor. oEL m (CL_BlockShape_memberCtors pp) = SOME cs ==> oEL j cs = SOME ctor ==>
       ?crest ks. CL_nestCrest ctx.names (MAP CL_Level_param (CL_BlockShape_lps pp)) fvsP holes (FST ctor).type = SOME crest /\
         CL_MemberCtorD ops envI ctx (SND ctor) crest ks (CL_List_getD (CL_List_getD nfsR m []) j CL_instInhabitedExpr) ts /\
         (?ty u. CL_inferTypeCore CL_CheckMode_verified F envI FF (CL_NestCtx_hiAt ctx 0) crest = CL_Except_ok ty /\
                 CL_ensureSortCore CL_CheckMode_verified F envI FF (CL_NestCtx_hiAt ctx 0) ty = CL_Except_ok u) /\
         MEM (<| ctor := (FST ctor).name; lvls := MAP CL_Level_param ctx.lps; ds := ctx.params;
           ty := CL_Expr_replaceFVars (CL_nestHoleImg ctx []) (CL_List_getD (CL_List_getD nfsR m []) j CL_instInhabitedExpr) |> : CL_NestCtorNf) tbl’ by
    (rpt gen_tac >> Cases_on ‘?cs ctor. oEL m (CL_BlockShape_memberCtors pp) = SOME cs /\ oEL j cs = SOME ctor’
     >- (pop_assum strip_assume_tac >>
         qpat_x_assum ‘!c cs. oEL c _ = SOME cs ==> !j ctor. _ ==> ?cr ts. _’
           (qspecl_then [‘m’,‘cs’] mp_tac) >> simp [] >>
         disch_then (qspecl_then [‘j’,‘ctor’] mp_tac) >> simp [] >> strip_tac >>
         ‘CL_TreeRec ops envI ctx tbl ts’ by (irule CL_TreeRec_mono >> qexists_tac ‘posR.ctorNfs’ >> simp []) >>
         ‘MEM ctor cs’ by metis_tac [nodeList_oEL_MEM] >>
         ‘(FST ctor).levelParams = ctx.lps’ by (simp [Abbr ‘ctx’, CL_BlockShape_nestCtx_def] >> metis_tac []) >>
         ‘ctx.params = fvsP /\ ctx.lps = CL_BlockShape_lps pp’ by simp [Abbr ‘ctx’, CL_BlockShape_nestCtx_def] >>
         qabbrev_tac ‘tyN = CL_List_getD (CL_List_getD nfsR m []) j CL_instInhabitedExpr’ >>
         qabbrev_tac ‘ks = CL_List_getD (CL_List_getD kindsR m []) j []’ >>
         qabbrev_tac ‘entry = (<| ctor := (FST ctor).name; lvls := MAP CL_Level_param ctx.lps; ds := ctx.params;
           ty := CL_Expr_replaceFVars (CL_nestHoleImg ctx []) tyN |> : CL_NestCtorNf)’ >>
         ‘MEM entry posR.ctorNfs’ by
           (mp_tac (nodeList_specialize CL_rootEntry_mem
              [‘ops’,‘envI’,‘ctx’,‘holes’,‘posR.ctorNfs’,‘CL_BlockShape_memberCtors pp’,‘m’,‘cs’,‘ctor’,‘crest’,‘ks’,‘tyN’,‘ts’]) >>
            fs [Abbr ‘entry’]) >>
         ‘MEM entry tbl’ by
           (qpat_x_assum ‘!e. MEM e posR.ctorNfs ==> MEM e tbl’ (qspec_then ‘entry’ mp_tac) >> simp []) >>
         qexists_tac ‘ts’ >> conj_tac >- metis_tac [] >>
         simp [] >> qexists_tac ‘ks’ >> fs [Abbr ‘entry’, CL_fueledOps_def, Abbr ‘ops’] >>
         qexistsl_tac [‘ty’,‘u’] >> simp []) >>
     qexists_tac ‘[]’ >> simp [Abbr ‘ok’,CL_PosTree_nodes_def] >> metis_tac []) >>
  pop_assum (Q.X_CHOOSE_THEN ‘tsM’ assume_tac o CONV_RULE SKOLEM_CONV) >>
  qabbrev_tac ‘ssC = GENLIST tsC (LENGTH out)’ >>
  qabbrev_tac ‘ssM = FLAT (GENLIST (\m. GENLIST (tsM m) (LENGTH (CL_List_getD (CL_BlockShape_memberCtors pp) m []))) (LENGTH (CL_BlockShape_memberCtors pp)))’ >>
  ‘!ts. MEM ts (ssC ++ ssM) ==> ok ts’ by
    (simp [Abbr ‘ssC’, Abbr ‘ssM’, MEM_GENLIST, MEM_FLAT] >> rpt strip_tac >> gvs [MEM_GENLIST]) >>
  ‘!ts. MEM ts (ssC ++ ssM) ==> (!r. MEM r ts ==> CL_PosTree_occ r = []) /\ (!t. MEM t (CL_PosTree_forest ts) ==> good t)’ by
    (gen_tac >> strip_tac >>
     qpat_x_assum ‘!ts. MEM ts (ssC ++ ssM) ==> ok ts’ (qspec_then ‘ts’ mp_tac) >>
     simp [Abbr ‘ok’]) >>
  drule_then strip_assume_tac nodeList_forest_pack >>
  ‘!c. c < LENGTH out ==> MEM (tsC c) (ssC ++ ssM)’ by
    (simp [Abbr ‘ssC’, MEM_GENLIST] >> metis_tac []) >>
  ‘!m cs j ctor. oEL m (CL_BlockShape_memberCtors pp) = SOME cs /\ oEL j cs = SOME ctor ==>
      MEM (tsM m j) (ssC ++ ssM)’ by
    (rpt strip_tac >>
     ‘CL_List_getD (CL_BlockShape_memberCtors pp) m [] = cs’ by metis_tac [nodeList_getD] >>
     fs [Abbr ‘ssM’, MEM_FLAT, MEM_GENLIST, oEL_EQ_EL] >>
     disj2_tac >> qexists_tac ‘GENLIST (tsM m) (LENGTH (CL_List_getD (CL_BlockShape_memberCtors pp) m []))’ >>
     conj_tac >- (qexists_tac ‘m’ >> simp []) >>
     simp [MEM_GENLIST] >> qexists_tac ‘j’ >> gvs []) >>
  qexistsl_tac [‘fvsP’,‘ns’] >>
  fs [Abbr ‘good’, Abbr ‘ctx’, Abbr ‘ops’, Abbr ‘tbl’, Abbr ‘dR’, CL_tgtRs_def] >>
  rpt conj_tac
  >- (qpat_x_assum ‘!t k. MEM t ns /\ MEM k (CL_PosTree_kids t) ==> MEM k ns’ mp_tac >>
      rpt (pop_assum (K ALL_TAC)) >> metis_tac [])
  >- (PURE_REWRITE_TAC [CL_Model_MemberForests_def] >> qexistsl_tac [‘cvTa0’,‘rest’,‘holes’] >> simp [] >>
      rpt strip_tac >>
      qpat_x_assum ‘!m j. ok (tsM m j) /\ _’ (qspecl_then [‘m’,‘j’] strip_assume_tac) >>
      qpat_x_assum ‘!cs ctor. oEL m _ = SOME cs ==> _’ (qspecl_then [‘cs’,‘ctor’] mp_tac) >> simp [] >> strip_tac >>
      qexistsl_tac [‘crest’,‘ks’,‘tsM m j’] >> simp [] >>
      qpat_x_assum ‘!ts t. _ /\ MEM t (CL_PosTree_forest ts) ==> MEM t ns’ (qspec_then ‘tsM m j’ mp_tac) >>
      qpat_x_assum ‘!m cs j ctor. _ ==> MEM (tsM m j) _ \/ _’ (qspecl_then [‘m’,‘cs’,‘j’,‘ctor’] mp_tac) >> simp [])
  >- (qexists_tac ‘par’ >> simp [])
  >- (rpt strip_tac >>
      qpat_x_assum ‘!c. ok (tsC c) /\ _’ (qspec_then ‘c’ mp_tac) >> simp [] >> strip_tac >>
      qexists_tac ‘t’ >> simp [] >>
      qpat_x_assum ‘!ts t. _ /\ MEM t (CL_PosTree_forest ts) ==> MEM t ns’ (qspecl_then [‘tsC c’,‘t’] mp_tac) >> simp [] >>
      qpat_x_assum ‘!c. c < LENGTH out ==> MEM (tsC c) _ \/ _’ (qspec_then ‘c’ mp_tac) >> simp [])
QED
