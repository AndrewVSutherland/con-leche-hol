Theory CL3_Model_Inductives_TargetNodeDynOf_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Kernel_Expr CLT_Kernel_Name CLT_Semantics_Interp CLT3_Kernel_Inductives_Positivity CLT_Kernel_Env
  CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_Verify_Denote CLT3_Kernel_Env
  CLT3_Kernel_Inductives_BlockInstall CLT3_Kernel_Inductives_BlockShape CL3_Model_Inductives_TargetNodeAdm_1
  CL3_Model_Inductives_TargetNodeAdm_2 CL3_Model_Inductives_TargetNodeAdm_3
  CL3_Model_Inductives_TargetNodeAdm_4 CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
  CL3_Model_Inductives_TargetNodeTie_1 CL3_Model_Inductives_TargetNodeTie_2 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Model_Inductives_TargetNodeRb_1 CL3_Model_Inductives_FormerInEnv_1 CL3_Model_Inductives_FormerInEnv_2
  CL3_Verify_Inductives_PosNodes_1 CL3_Model_Inductives_ContSem_1 CL3_Model_Inductives_ContSem_2
  CL3_Model_Inductives_ContSem_3 CL3_Model_Inductives_ContSem_4 CL3_Model_Inductives_ContSem_5
  CL3_Model_Inductives_BlockRep_1 CL3_Model_Inductives_BlockRep_2 CL3_Model_Inductives_BlockRep_3
  CL3_Model_Inductives_BlockRep_4 CL3_Model_Inductives_BlockRep_5 CL3_Model_Env_BlockLfp_1
  CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5
  CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Verify_Inductives_PosDeriv_1
  CL3_Verify_Inductives_PosDeriv_2 CL3_Verify_Inductives_PosDeriv_3 CL3_Model_Inductives_BlockStageCtors_1
  CL3_Model_Inductives_BlockStageCtors_2 CL3_Model_Inductives_BlockStageCtors_3
  CL3_Model_Inductives_BlockStageCtors_4 CL3_Verify_Inductives_ClassGenScope_1
  CL3_Verify_Inductives_ClassGenScope_2 CL3_Verify_Inductives_ClassGenScope_3
  CL3_Verify_Inductives_ClassGenScope_4 CL3_Model_Inductives_StructFrameKit_1
  CL3_Model_Inductives_StructFrameKit_2 CL3_Model_Inductives_StructFrameKit_3
  CL3_Model_Inductives_StructFrameKit_4 CL3_Model_Inductives_StructFrameKit_5
  CL3_Model_Inductives_StructFrameKit_6 CL3_Model_Inductives_StructFrameKit_7
  CL3_Model_Inductives_StructFrameKit_8 CL3_Model_Inductives_StructFrameKit_9
  CL3_Model_Inductives_StructFrameKit_10 CL3_Model_Inductives_TargetNodeList_1
  CL3_Model_Inductives_TargetNodeList_2 CL3_Model_Inductives_TargetNodeList_3
  CL3_Model_Inductives_TargetNodeList_4 CL3_Model_Inductives_TargetNodeList_5
  CL3_Model_Inductives_TargetNodeList_6 CL3_Model_Inductives_TargetNodeList_8
  CL3_Model_Inductives_TargetNodeList_9 CL3_Kernel_CheckerBase_1 CL3_Model_Inductives_PosDerivNodes_1
  CL3_Model_Inductives_PosDerivNodes_2 CL3_Model_Inductives_PosDerivNodes_3
  CL3_Model_Inductives_PosDerivNodes_4 CL3_Model_Inductives_PosDerivNodes_5 CL3_Model_Cover_1 CL3_Model_Cover_2
  CL3_Model_Cover_3 CL3_Model_Cover_4 CL3_Model_Cover_5 CL3_Kernel_Inductives_BlockInstall_1
  CL3_Model_Inductives_BlockAbsRead_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.trueVal_append  Model_Inductives_TargetNodeDynOf.lean:70 *)
Theorem CL_Model_trueVal_append:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envC:CL_Env) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       (!(ctx:CL_NestCtx) (psi:CL_Name -> num) (rho:num -> 'V) (xs:'V list) (hs:CL_NestHole list) (prog:CL_NestHole list).
          CL_Model_trueVal L envC mpC ctx psi rho xs (hs ++ prog) =
            CL_Semantics_consList
              (MAP (CL_Semantics_interp L (CL_Semantics_consList xs rho))
                 (MAP
                    (\(j:num).
                       CL_Option_getD
                         (CL_Verify_denote (FST mpC) envC psi (LENGTH xs)
                            (CL_Model_nodeImg ctx (hs ++ prog) (CL_NestCtx_hiAt ctx (LENGTH prog) + j)))
                         CL_Term_Term_prf)
                    (COUNT_LIST (LENGTH hs))))
              (CL_Model_trueVal L envC mpC ctx psi rho xs prog)))
Proof
  rpt strip_tac >>
  sg `CL_Model_nodeHv (FST mpC) envC ctx psi (hs ++ prog) (LENGTH xs) =
   CL_Model_nodeHv (FST mpC) envC ctx psi prog (LENGTH xs) ++
   MAP (\j. CL_Option_getD
       (CL_Verify_denote (FST mpC) envC psi (LENGTH xs)
          (CL_Model_nodeImg ctx (hs ++ prog) (CL_NestCtx_hiAt ctx (LENGTH prog) + j)))
       CL_Term_Term_prf) (COUNT_LIST (LENGTH hs))`
  >| [(`CL_NestCtx_hiAt ctx (LENGTH (hs ++ prog)) - ctx.nP =
      LENGTH hs + (CL_NestCtx_hiAt ctx (LENGTH prog) - ctx.nP)` by
       (simp [CL_NestCtx_hiAt_def] >> decide_tac) >>
     simp [CL_Model_nodeHv_def, MAP_COUNT_LIST, Once GENLIST_APPEND] >>
     MK_COMB_TAC
     >| [AP_TERM_TAC >> irule GENLIST_CONG >> rw [] >>
         AP_THM_TAC >> AP_TERM_TAC >> AP_TERM_TAC >>
         irule CL_Model_nodeImg_suffix >> decide_tac,
         irule GENLIST_CONG >> rw [] >>
         AP_THM_TAC >> AP_TERM_TAC >> AP_TERM_TAC >> AP_TERM_TAC >>
         simp [CL_NestCtx_hiAt_def] >> decide_tac]),
  simp [CL_Model_trueVal_def, CL_Model_nodeTrueVal_def, MAP_APPEND,
        CL_Semantics_consList_append]]
QED

(* Lean: ConLeche.Model.DynCtx  Model_Inductives_TargetNodeDynOf.lean:98 *)
Definition CL_Model_DynCtx_def:
  CL_Model_DynCtx (L:'V CL_SetTheory_ops) (FF:num) (envI:CL_Env) (envC:CL_Env)
    (mk:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)
    (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)
    (ctx:CL_NestCtx)
    (d:'V CL_Model_BlockData)
    (ns:CL_PosTree list) <=>
    CL_Model_LfpCover L envC (SND mpC) [] /\
    MEM (CL_Model_BlockData_toLfp d) (SND mpC) /\
    CL_Model_ContCover L envI (SND mk) ctx /\
    (!(D:'V CL_Model_LfpDatum). MEM D (SND mk) ==> MEM D (SND mpC)) /\
    (!(n:CL_Name). IS_SOME (CL_Env_findQ envI n) ==> FST mpC n = FST mk n) /\
    (!(D:'V CL_Model_LfpDatum). MEM D (SND mpC) ==> D = CL_Model_BlockData_toLfp d \/ MEM D (SND mk)) /\
    (!(psi:CL_Name -> num) (dd:num) (e:CL_Expr) (ea:CL_Term_Term).
       CL_Verify_denote (FST mk) envI psi dd e = SOME ea ==>
       CL_Verify_denote (FST mpC) envC psi dd e = SOME ea) /\
    (?(nP:num) (memberCtors:(CL_Name # (CL_ConstantVal # num) list) list).
       envC = CL_consBlockCtors nP memberCtors envI) /\
    (!(t:CL_PosTree). MEM t ns ==> CL_PosNodeOk (CL_fueledOps CL_CheckMode_verified FF) envI ctx t) /\
    (!(t:CL_PosTree). MEM t ns ==> (!(k:CL_PosTree). MEM k (CL_PosTree_kids t) ==> MEM k ns)) /\
    (!(t:CL_PosTree).
       MEM t ns ==> CL_PosTree_occ t <> [] ==> (?(p:CL_PosTree). MEM p ns /\ MEM t (CL_PosTree_kids p))) /\
    (!(t:CL_PosTree).
       MEM t ns ==>
       (!(psi:CL_Name -> num).
          CL_Model_NodeSemAt L envI (FST mk) psi ctx (REVERSE (CL_Model_BlockData_holeCtx d psi)) t)) /\
    CL_Model_NodeListFacts L envC mpC ctx ns /\
    ctx.nP = d.nP /\
    (LENGTH ctx.params = ctx.nP /\
     (!(i:num) (x:CL_Expr). oEL i ctx.params = SOME x ==> (?(ty:CL_Expr). x = CL_Expr_fvar i ty))) /\
    (!(x:CL_Expr). MEM x ctx.params ==> CL_ScB ctx.nP x) /\
    ctx.names = (CL_Model_BlockData_toLfp d).names /\
    (!(psi:CL_Name -> num). LENGTH (REVERSE (CL_Model_BlockData_holeCtx d psi)) = CL_NestCtx_hiAt ctx 0) /\
    (!(n:CL_Name).
       MEM n ctx.names ==>
       (?(cv:CL_ConstantVal) (caps:CL_IndCaps).
          CL_Env_findQ envI n = SOME (CL_ConstantInfo_indInfo cv caps) /\ cv.levelParams = ctx.lps)) /\
    (?(formers:CL_ConstantVal list) (p:CL_BlockShape) (isRec:bool).
       CL_Model_BlockNamesOk d formers /\
       (!(c:num) (cvTb:CL_ConstantVal).
          oEL c formers = SOME cvTb ==>
          CL_Model_FormerInEnv L envI (FST mk) cvTb (CL_blockCapsAt p c isRec) /\
          CL_Model_FormerData L envI (FST mk) cvTb (d.nP + CL_Model_BlockData_nIdxAt d c) d.resSort
            (d.ppsM c)))
End
