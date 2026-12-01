Theory CL3_Model_Inductives_BlockStageRec_5
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_CoreDefs CLT_Kernel_Env CLT_Term_Syntax CLT3_Kernel_Inductives_BlockShape CLT_Verify_EnvPreds
  CLT_Kernel_Expr CLT_Kernel_Name CLT_Semantics_Interp CLT_Semantics_WellDenoted CLT_Kernel_ExprOps
  CLT_Kernel_CoreDefs CLT_Verify_Denote_VClosed CLT_SetTheory_Core CLT_Model_Env_EnvModel
  CLT_Kernel_Basis_Names CLT_Model_Env_Laws CLT_Verify_Denote_Pinned CLT_Verify_EnvWF CLT_Kernel_Level
  CLT_Model_Currency CLT_Verify_Denote CL3_Semantics_IndBlockFacts_1 CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2
  CL3_Verify_EnvWF_3 CL3_Kernel_Inductives_BlockInstall_1 CL3_Verify_Inductives_BlockWF_1
  CL3_Verify_Inductives_BlockWF_2 CL3_Verify_Inductives_BlockWF_3 CL3_Verify_Inductives_BlockWF_4
  CL3_Verify_Extend_Recs_1 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3
  CL3_Model_Env_EnvModelM_4 CL3_Model_Swap_1 CL3_Model_Swap_2 CL3_Model_Swap_3 CL3_Verify_Denote_ConstsBound_1
  CL3_Verify_Denote_ConstsBound_2 CL3_Verify_Denote_EnvExtend_1 CL3_Verify_Denote_EnvExtend_2
  CL3_Verify_Denote_EnvExtend_3 CL3_Verify_Denote_EnvExtend_4 CL3_Verify_Denote_EnvExtend_5
  CL3_Verify_Denote_AcvalCongr_1 CL3_Model_Inductives_BlockStageRec_1 CL3_Model_Inductives_BlockStageRec_2
  CL3_Model_Inductives_BlockStageRec_3 CL3_Model_Inductives_BlockStageRec_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.envModelM_consBlockRecsR  Model_Inductives_BlockStageRec.lean:446 *)
Theorem CL_Model_envModelM_consBlockRecsR:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(R:num -> CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list)) -> bool # CL_RecRule list) (q:CL_BlockShape) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list) (envC:CL_Env) (acv:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       ALL_DISTINCT
         (MAP (\(x:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))). (FST x).name) rs) ==>
       (!(r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
          MEM r rs ==> CL_Env_findQ envC (FST r).name = NONE) ==>
       (!(r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
          MEM r rs ==> ~MEM (FST r).name CL_reservedBasisNames) ==>
       (!(r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
          MEM r rs ==> ~CL_natOpName (FST r).name) ==>
       (!(r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
          MEM r rs ==>
          ~CL_Expr_hasFvar (FST r).type /\
          CL_Expr_allLevelParamsDefined (FST r).levelParams (FST r).type /\
          CL_Expr_constsResolve envC (FST r).type /\
          CL_Expr_looseBVarsBounded 0 (FST r).type /\
          CL_LitShapeAt (FST r)) ==>
       (!(n:CL_Name).
          (!(r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
             MEM r rs ==> n <> (FST r).name) ==>
          acv n = FST mpC n) ==>
       (!(r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
          MEM r rs ==> (!(psi:CL_Name -> num). CL_Term_Term_Closed (acv (FST r).name psi))) ==>
       (!(r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
          MEM r rs ==>
          (!(psi1:CL_Name -> num) (psi2:CL_Name -> num).
             (!(p:CL_Name). MEM p (FST r).levelParams ==> psi1 p = psi2 p) ==>
             acv (FST r).name psi1 = acv (FST r).name psi2)) ==>
       (!(r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
          MEM r rs ==>
          (!(psi:CL_Name -> num) (rho:num -> 'V). CL_Semantics_WellDenoted L rho (acv (FST r).name psi))) ==>
       (!(r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
          MEM r rs ==>
          (!(psi:CL_Name -> num).
             ?(ta:CL_Term_Term).
               CL_Verify_denote (FST mpC) envC psi 0 (FST r).type = SOME ta /\
               (!(rho:num -> 'V). CL_Model_WellDenotedTy L rho ta) /\
               (!(rho:num -> 'V).
                  L.Mem (CL_Semantics_interp L rho (acv (FST r).name psi)) (CL_Semantics_interp L rho ta)))) ==>
       (!(r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
          MEM r rs ==>
          (!(m':num) (env':CL_Env).
             CL_EnvWF env' ==>
             CL_Expr_constsResolve env' (FST r).type ==>
             CL_EnvWF
               <| consts := (CL_ConstantInfo_recInfo (FST r) (CL_BlockShape_majorIdxAt q m')
                             (CL_BlockShape_rulePrefixAt q m')
                             F
                             [] ::
                             env'.consts) ;
                  tables := env'.tables |>)) ==>
       CL_EnvWF (CL_consBlockRecsR R q 0 rs envC) ==>
       (!(n:CL_Name) (cv:CL_ConstantVal) (mI:num) (rP:num) (isK:bool) (rules:CL_RecRule list).
          CL_Env_findQ (CL_consBlockRecsR R q 0 rs envC) n =
            SOME (CL_ConstantInfo_recInfo cv mI rP isK rules) ==>
          CL_Env_findQ (CL_consBlockRecsBare q 0 (CL_Model_bareOf rs) envC) n =
            SOME (CL_ConstantInfo_recInfo cv mI rP F []) ==>
          cv.name = n ==>
          (!(r:CL_RecRule).
             MEM r rules ==>
             (?(cvj:CL_ConstantVal) (cnP:num) (cnF:num) (iT:CL_Name).
                CL_Env_findQ (CL_consBlockRecsBare q 0 (CL_Model_bareOf rs) envC) r.ctor =
                  SOME (CL_ConstantInfo_ctorInfo cvj cnP cnF iT)))) ==>
       (!(m3:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
          CL_Model_EnvModel L (CL_consBlockRecsR R q 0 rs envC) m3 ==>
          m3 = acv ==>
          (!(phi:CL_Name -> num). CL_Model_RecRules L (CL_consBlockRecsR R q 0 rs envC) m3 phi)) ==>
       (?(mp':(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
          (CL_Model_EnvModel L (CL_consBlockRecsR R q 0 rs envC) (FST mp') /\
           CL_Model_EnvModelM L (CL_consBlockRecsR R q 0 rs envC) (FST mp') (SND mp')) /\
          FST mp' = acv))
Proof
  rpt strip_tac
  >> ‘!x. MEM x (CL_Model_bareOf rs) ==> ?r. MEM r rs /\ FST x = FST r’
    by metis_tac [CL_Model_mem_bareOf]
  >> ‘!n. (!x. MEM x (CL_Model_bareOf rs) ==> n <> (FST x).name) ==>
           !r. MEM r rs ==> n <> (FST r).name’ by
    (rw [CL_Model_bareOf_def, MEM_MAP] >> metis_tac [FST])
  >> drule CL_Model_envModelM_consBlockRecsBare
  >> disch_then (qspecl_then [‘q’,‘acv’,‘0’,‘CL_Model_bareOf rs’,‘envC’,‘mpC’] mp_tac)
  >> impl_tac >-
    (simp [CL_Model_bareOf_map_name] >> rpt conj_tac >> rpt strip_tac >> metis_tac [])
  >> disch_then (qx_choose_then ‘mpB’ strip_assume_tac)
  >> qabbrev_tac ‘envB = CL_consBlockRecsBare q 0 (CL_Model_bareOf rs) envC’
  >> qabbrev_tac ‘envR = CL_consBlockRecsR R q 0 rs envC’
  >> ‘CL_SwapShList envB.consts envR.consts’ by
    (unabbrev_all_tac >> simp [CL_Model_swapShList_consBlockRecsR, CL_SwapShList_of_eq])
  >> ‘envR.tables = envB.tables’ by
    (unabbrev_all_tac >> simp [CL_consBlockRecsR_tables, CL_consBlockRecsBare_tables])
  >> ‘CL_Semantics_SwapNResS envB envR’ by
    (rw [CL_Semantics_SwapNResS_def]
     >> Cases_on ‘MEM n CL_reservedBasisNames’ >> simp []
     >> ‘!r. MEM r rs ==> n <> (FST r).name’ by metis_tac []
     >> ‘!x. MEM x (CL_Model_bareOf rs) ==> n <> (FST x).name’ by metis_tac []
     >> ‘CL_Env_findQ envB n = CL_Env_findQ envR n’ by
       (unabbrev_all_tac
        >> qspecl_then [‘R’,‘q’,‘n’,‘0’,‘rs’,‘envC’] mp_tac CL_findQ_consBlockRecsR_of_ne
        >> impl_tac >- first_assum ACCEPT_TAC
        >> qspecl_then [‘q’,‘n’,‘0’,‘CL_Model_bareOf rs’,‘envC’] mp_tac
             CL_Model_findQ_consBlockRecsBare_of_ne
        >> impl_tac >- first_assum ACCEPT_TAC
        >> disch_then (fn eqB => disch_then (fn eqR => ACCEPT_TAC (TRANS eqB (SYM eqR)))))
     >> qpat_x_assum ‘CL_Env_findQ envB n = SOME _’
          (mp_tac o ONCE_REWRITE_RULE [ASSUME “CL_Env_findQ envB n = CL_Env_findQ envR n”])
     >> simp [])
  >> ‘CL_RecCtorsStored envB /\ CL_Verify_BasisPinnedTT envB (FST mpB) /\ CL_ProjOkT envB’ by
    fs [CL_Model_EnvModel_def]
  >> ‘CL_RecCtorsStored envR /\ CL_Verify_BasisPinnedTT envR (FST mpB) /\ CL_ProjOkT envR’ by
    (qspecl_then [‘envB’,‘envR’,‘FST mpB’] mp_tac CL_Model_recSwapFacts3 >> simp []
     >> impl_tac >- (rpt strip_tac >> metis_tac []) >> simp [])
  >> drule CL_Model_EnvModelM_swapP
  >> disch_then (qspecl_then [‘envB’,‘envR’,‘mpB’] mp_tac)
  >> simp []
QED

(* Lean: ConLeche.Model.blockRecStaged_of  Model_Inductives_BlockStageRec.lean:514 *)
Theorem CL_Model_blockRecStaged_of:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(R:num -> CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list)) -> bool # CL_RecRule list) (q:CL_BlockShape) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list) (envC:CL_Env) (acv:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       ALL_DISTINCT
         (MAP (\(x:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))). (FST x).name) rs) ==>
       (!(r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
          MEM r rs ==> CL_Env_findQ envC (FST r).name = NONE) ==>
       (!(r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
          MEM r rs ==> ~MEM (FST r).name CL_reservedBasisNames) ==>
       (!(r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
          MEM r rs ==> ~CL_natOpName (FST r).name) ==>
       (!(r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
          MEM r rs ==>
          ~CL_Expr_hasFvar (FST r).type /\
          CL_Expr_allLevelParamsDefined (FST r).levelParams (FST r).type /\
          CL_Expr_constsResolve envC (FST r).type /\
          CL_Expr_looseBVarsBounded 0 (FST r).type /\
          CL_LitShapeAt (FST r)) ==>
       (!(n:CL_Name).
          (!(r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
             MEM r rs ==> n <> (FST r).name) ==>
          acv n = FST mpC n) ==>
       (!(r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
          MEM r rs ==> (!(psi:CL_Name -> num). CL_Term_Term_Closed (acv (FST r).name psi))) ==>
       (!(r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
          MEM r rs ==>
          (!(psi1:CL_Name -> num) (psi2:CL_Name -> num).
             (!(p:CL_Name). MEM p (FST r).levelParams ==> psi1 p = psi2 p) ==>
             acv (FST r).name psi1 = acv (FST r).name psi2)) ==>
       (!(r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
          MEM r rs ==>
          (!(psi:CL_Name -> num) (rho:num -> 'V). CL_Semantics_WellDenoted L rho (acv (FST r).name psi))) ==>
       (!(r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
          MEM r rs ==>
          (!(psi:CL_Name -> num).
             ?(ta:CL_Term_Term).
               CL_Verify_denote (FST mpC) envC psi 0 (FST r).type = SOME ta /\
               (!(rho:num -> 'V). CL_Model_WellDenotedTy L rho ta) /\
               (!(rho:num -> 'V).
                  L.Mem (CL_Semantics_interp L rho (acv (FST r).name psi)) (CL_Semantics_interp L rho ta)))) ==>
       (!(r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
          MEM r rs ==>
          (!(m':num) (env':CL_Env).
             CL_EnvWF env' ==>
             CL_Expr_constsResolve env' (FST r).type ==>
             CL_EnvWF
               <| consts := (CL_ConstantInfo_recInfo (FST r) (CL_BlockShape_majorIdxAt q m')
                             (CL_BlockShape_rulePrefixAt q m')
                             F
                             [] ::
                             env'.consts) ;
                  tables := env'.tables |>)) ==>
       CL_EnvWF (CL_consBlockRecsR R q 0 rs envC) ==>
       (!(r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
          MEM r rs ==>
          (!(ctor:CL_ConstantVal # num).
             MEM ctor (SND (SND (SND r))) ==>
             (?(cvj:CL_ConstantVal) (cnP:num) (cnF:num) (iT:CL_Name).
                CL_Env_findQ envC (FST ctor).name = SOME (CL_ConstantInfo_ctorInfo cvj cnP cnF iT)))) ==>
       (!(fireOf:num -> CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list)) -> CL_RecRuleFire).
          CL_RecRulesShape R rs fireOf ==>
          (!(m3:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
             CL_Model_EnvModel L (CL_consBlockRecsR R q 0 rs envC) m3 ==>
             m3 = acv ==>
             (!(phi:CL_Name -> num). CL_Model_RecRules L (CL_consBlockRecsR R q 0 rs envC) m3 phi)) ==>
          (!(r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
             MEM r rs ==> ~CL_reservedRecName (FST r).name) ==>
          (?(mp':(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
             (CL_Model_EnvModel L (CL_consBlockRecsR R q 0 rs envC) (FST mp') /\
              CL_Model_EnvModelM L (CL_consBlockRecsR R q 0 rs envC) (FST mp') (SND mp')) /\
             (!(n:CL_Name). IS_SOME (CL_Env_findQ envC n) ==> FST mp' n = FST mpC n) /\
             (!(n:CL_Name) (c:CL_ConstantInfo).
                CL_Env_findQ envC n = SOME c ==> CL_Env_findQ (CL_consBlockRecsR R q 0 rs envC) n = SOME c) /\
             (!(psi:CL_Name -> num) (d:num) (e:CL_Expr).
                CL_Verify_ConstsBound envC e ==>
                CL_Verify_denote (FST mp') (CL_consBlockRecsR R q 0 rs envC) psi d e =
                  CL_Verify_denote (FST mpC) envC psi d e))))
Proof
  rpt strip_tac
  >> ‘!n. IS_SOME (CL_Env_findQ envC n) ==> acv n = FST mpC n’ by
    (rpt strip_tac
     >> qpat_x_assum ‘!n. (!r. MEM r rs ==> n <> (FST r).name) ==> acv n = FST mpC n’
          (qspecl_then [‘n’] match_mp_tac)
     >> rpt strip_tac
     >> qpat_x_assum ‘!r. MEM r rs ==> CL_Env_findQ envC (FST r).name = NONE’
          (qspecl_then [‘r’] mp_tac)
     >> Cases_on ‘CL_Env_findQ envC (FST r).name’ >> fs [])
  >> ‘!n c. CL_Env_findQ envC n = SOME c ==>
             CL_Env_findQ (CL_consBlockRecsR R q 0 rs envC) n = SOME c’ by
    (qspecl_then [‘R’,‘q’,‘rs’,‘envC’] mp_tac CL_Model_findQ_consBlockRecsR_keep >> simp [])
  >> ‘CL_EnvWF envC’ by fs [CL_Model_EnvModel_def]
  >> drule CL_Model_envModelM_consBlockRecsR
  >> disch_then (qspecl_then [‘R’,‘q’,‘rs’,‘envC’,‘acv’,‘mpC’] mp_tac)
  >> simp []
  >> impl_tac >-
    (qspecl_then [‘R’,‘q’,‘rs’,‘envC’,‘fireOf’] mp_tac
       CL_Model_recCtorsHead_consBlockRecsR >> simp []
     >> impl_tac >- first_assum ACCEPT_TAC >> simp [])
  >> disch_then (qx_choose_then ‘mp'’ strip_assume_tac)
  >> qexists_tac ‘mp'’
  >> simp []
  >> rpt strip_tac
  >> ‘CL_Verify_DenotePEnvExtend envC (CL_consBlockRecsR R q 0 rs envC) acv psi’ by
    (irule CL_Verify_denote_envExtend
     >> simp [CL_Verify_FindPreserved_def, CL_Verify_LitGuardsAgree_def,
              CL_Model_findProjQ_consBlockRecsR, CL_natLitSupported_consBlockRecsR,
              CL_strLitSupported_consBlockRecsR])
  >> ‘CL_Verify_denote acv envC psi d e =
      CL_Verify_denote acv (CL_consBlockRecsR R q 0 rs envC) psi d e’ by
    fs [CL_Verify_DenotePEnvExtend_def]
  >> qpat_x_assum ‘CL_Verify_denote acv envC psi d e = CL_Verify_denote acv _ psi d e’
       (fn th => ONCE_REWRITE_TAC [GSYM th])
  >> irule CL_Verify_denote_acval_congr >> simp []
QED
