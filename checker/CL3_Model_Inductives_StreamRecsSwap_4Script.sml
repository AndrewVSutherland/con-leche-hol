Theory CL3_Model_Inductives_StreamRecsSwap_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Env CLT_Term_Syntax CLT_Verify_EnvPreds CLT_Kernel_Expr CLT_Kernel_Name
  CLT_Semantics_Interp CLT3_Kernel_FEnv CLT3_Kernel_Env CLT3_Kernel_Inductives_RecCheck CLT_SetTheory_Core
  CLT_Model_Env_EnvModel CLT_Kernel_Basis_Names CLT_Model_Env_Laws CLT_Verify_Denote_Pinned
  CLT3_Kernel_CoreDefs CLT3_Kernel_Inductives_BlockShape CLT_Verify_EnvWF CLT_Model_Currency CLT_Verify_Denote
  CL3_Verify_Inductives_StreamRecsInv_1 CL3_Verify_Inductives_StreamRecsInv_2 CL3_Verify_Extend_RecsTy_1
  CL3_Verify_Extend_Recs_1 CL3_Model_Inductives_BlockCover_2 CL3_Model_Inductives_BlockCover_3
  CL3_Model_Inductives_BlockCover_4 CL3_Model_Inductives_BlockCover_5 CL3_Kernel_Inductives_StreamRecs_1
  CL3_Verify_Denote_ConstsBound_1 CL3_Verify_Denote_ConstsBound_2 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_Swap_1
  CL3_Model_Swap_2 CL3_Model_Swap_3 CL3_Kernel_Inductives_BlockTail_1 CL3_Kernel_CheckerBase_1
  CL3_Model_Inductives_DeclBlock_1 CL3_Model_Inductives_DeclBlock_2 CL3_Model_Inductives_DeclBlock_3
  CL3_Model_Inductives_DeclBlock_4 CL3_Model_Inductives_DeclBlock_5 CL3_Model_Inductives_StreamRecsSwap_1
  CL3_Model_Inductives_StreamRecsSwap_2 CL3_Model_Inductives_StreamRecsSwap_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.blockRecStagedAt_stored  Model_Inductives_StreamRecsSwap.lean:506 *)
Theorem CL_Model_blockRecStagedAt_stored:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envC:CL_Env) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       (!(q:CL_BlockShape) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (FF:num).
          CL_Model_BlockRecStagedAt L envC (CL_consBlockRecsT q 0 out envC) mpC ==>
          LENGTH out = LENGTH q.recs ==>
          (!(g:CL_ConstantVal # (CL_TargetMajor # CL_Expr list)).
             MEM g out ==> CL_Env_findQ envC (FST g).name = NONE) ==>
          (!(g:CL_ConstantVal # (CL_TargetMajor # CL_Expr list)).
             MEM g out ==> ~CL_reservedRecName (FST g).name) ==>
          (!(g:CL_ConstantVal # (CL_TargetMajor # CL_Expr list)).
             MEM g out ==> ~MEM (FST g).name CL_reservedBasisNames) ==>
          CL_streamRecsCheck_CheckM (CL_fueledOps CL_CheckMode_verified FF)
            (CL_mkFEnv (CL_consBlockRecsT q 0 out envC))
            q.recs
            out =
            CL_Except_ok () ==>
          CL_EnvWF (CL_consBlockRecsT q 0 (CL_streamRecs q.recs out) envC) ==>
          CL_Model_BlockRecStagedAt L envC (CL_consBlockRecsT q 0 (CL_streamRecs q.recs out) envC) mpC))
Proof
  rpt strip_tac >>
  qpat_x_assum `CL_Model_BlockRecStagedAt _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [CL_Model_BlockRecStagedAt_def]) >>
  rename1 `CL_Model_EnvModel L (CL_consBlockRecsT q 0 out envC) (FST mpG)` >>
  qabbrev_tac `eg = CL_consBlockRecsT q 0 out envC` >>
  qabbrev_tac `es = CL_consBlockRecsT q 0 (CL_streamRecs q.recs out) envC` >>
  `CL_SwapTyList eg.consts es.consts` by
    (simp [Abbr`eg`, Abbr`es`] >>
     irule CL_Model_swapTyList_streamRecs >> simp [CL_SwapTyList_of_eq]) >>
  `es.tables = eg.tables` by
    simp [Abbr`eg`, Abbr`es`, CL_Model_consBlockRecsT_tables] >>
  qpat_x_assum `CL_SetTheory L` (fn th =>
    mp_tac (Q.SPECL [`envC`, `q`, `out`, `FF`, `mpG`]
      (MATCH_MP (Q.SPEC `L` CL_Model_storedSwap_sem) th)) >>
    assume_tac th) >>
  simp [Abbr`eg`, Abbr`es`] >> strip_tac >>
  qpat_x_assum `CL_SetTheory L` (fn th =>
    mp_tac (Q.SPECL [`CL_consBlockRecsT q 0 out envC`,
      `CL_consBlockRecsT q 0 (CL_streamRecs q.recs out) envC`, `mpG`]
      (MATCH_MP (Q.SPEC `L` CL_Model_EnvModelM_swapTyP) th))) >>
  simp [] >>
  impl_tac
  >- (rpt strip_tac >>
      qpat_x_assum `!c. MEM c _ ==> ~MEM c _ ==> _ /\ _ /\ _`
        (mp_tac o Q.SPEC `c`) >> simp [] >> strip_tac >>
      qpat_x_assum `!psi ta. _ ==> !rho. CL_Model_WellDenotedTy _ rho ta`
        (qspecl_then [`psi`, `ta`] mp_tac) >> simp []) >>
  disch_then (qx_choose_then `mpS` strip_assume_tac) >>
  `CL_SwapCongr (CL_consBlockRecsT q 0 out envC)
     (CL_consBlockRecsT q 0 (CL_streamRecs q.recs out) envC)` by
    (irule CL_SwapTyList_congrEnv >> simp []) >>
  PURE_REWRITE_TAC [CL_Model_BlockRecStagedAt_def] >>
  qexists_tac `mpS` >> conj_tac >- simp [] >>
  conj_tac >- metis_tac [] >>
  conj_tac
  >- (rpt strip_tac >>
      `CL_Env_findQ (CL_consBlockRecsT q 0 (CL_streamRecs q.recs out) envC) n =
       CL_Env_findQ envC n` suffices_by metis_tac [] >>
      irule CL_Model_findQ_consBlockRecsT_of_not_mem >> rpt strip_tac >>
      drule CL_mem_streamRecs >> strip_tac >> metis_tac [optionTheory.NOT_NONE_SOME])
  >- (rpt strip_tac >>
      qpat_x_assum `FST mpS = FST mpG` (fn hac =>
        qpat_x_assum `CL_SwapCongr _ _` (fn hcg =>
          let
            val (_, envs) = strip_comb (concl hcg)
            val hden = MATCH_MP
              (SPECL (rhs (concl hac) :: envs) CL_Model_denote_swap) hcg
          in
            PURE_REWRITE_TAC [hac, GSYM hden]
          end)) >> simp [])
QED
