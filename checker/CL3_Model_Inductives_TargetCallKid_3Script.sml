Theory CL3_Model_Inductives_TargetCallKid_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CL_Semantics_Sat_1 CL3_Semantics_NoBVar_1 CLT_Kernel_Name CLT_Semantics_Interp CLT_SetTheory_Derive_Graphs
  CLT3_Kernel_Inductives_Positivity CLT_Semantics_Sat CLT_Kernel_Env CLT_SetTheory_Core CLT_Model_Env_EnvModel
  CLT_Verify_Denote_Lemmas CLT_Verify_Denote CL3_Model_Inductives_TargetNodeList_1
  CL3_Model_Inductives_TargetNodeList_2 CL3_Model_Inductives_TargetNodeList_3
  CL3_Model_Inductives_TargetNodeList_4 CL3_Model_Inductives_TargetNodeList_5
  CL3_Model_Inductives_TargetNodeList_6 CL3_Model_Inductives_TargetNodeList_8
  CL3_Model_Inductives_TargetNodeList_9 CL3_Verify_Inductives_PosDeriv_1 CL3_Verify_Inductives_PosDeriv_2
  CL3_Verify_Inductives_PosDeriv_3 CL3_Model_Inductives_BlockRep_1 CL3_Model_Inductives_BlockRep_2
  CL3_Model_Inductives_BlockRep_3 CL3_Model_Inductives_BlockRep_4 CL3_Model_Inductives_BlockRep_5
  CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4
  CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8
  CL3_Verify_Inductives_PosNodes_1 CL3_Model_Inductives_TargetNodeAdm_1 CL3_Model_Inductives_TargetNodeAdm_2
  CL3_Model_Inductives_TargetNodeAdm_3 CL3_Model_Inductives_TargetNodeAdm_4 CL3_Model_Inductives_ContN2_1
  CL3_Model_Inductives_ContN2_2 CL3_Model_Inductives_ContN2_3 CL3_Model_Inductives_ContN2_4
  CL3_Model_Inductives_ContN2_5 CL3_Model_Inductives_ContN2_6 CL3_Model_Inductives_ContN2_7
  CL3_Model_Inductives_ContN2_8 CL3_Model_Inductives_ContN2_9 CL3_Model_Inductives_ContN2_10
  CL3_Model_Inductives_PosDerivNodes_1 CL3_Model_Inductives_PosDerivNodes_2
  CL3_Model_Inductives_PosDerivNodes_3 CL3_Model_Inductives_PosDerivNodes_4
  CL3_Model_Inductives_PosDerivNodes_5 CL3_Semantics_Tower_FixTower_1 CL3_Semantics_Tower_FixTower_2
  CL3_Semantics_Tower_FixTower_3 CL3_Semantics_Tower_FixTower_4 CL3_Semantics_Tower_FixTower_5
  CL3_Semantics_Tower_FixTower_6 CL3_Semantics_Tower_FixTower_7 CL3_Semantics_Tower_FixTower_8
  CL3_Semantics_Tower_FixTower_9 CL3_Semantics_Tower_FixTower_10 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3
  CL3_Model_Env_EnvModelM_4 CL3_Model_Inductives_NestPosMono_1 CL3_Model_Inductives_NestPosMono_2
  CL3_Model_Inductives_NestPosMono_3 CL3_Model_Inductives_TargetNodeRb_1 CL3_Model_Inductives_TargetNodeDynOf_1
  CL3_Model_Inductives_TargetNodeDynOf_2 CL3_Model_Inductives_TargetNodeDynOf_3
  CL3_Model_Inductives_TargetNodeDynOf_4 CL3_Model_Inductives_TargetNodeDynOf_5
  CL3_Model_Inductives_TargetNodeDynOf_6 CL3_Model_Inductives_TargetNodeDynOf_7
  CL3_Model_Inductives_TargetNodeDynOf_8 CL3_Model_Inductives_TargetNodeDynOf_9
  CL3_Model_Inductives_TargetNodeDynOf_10 CL3_Model_Inductives_TargetNodeDynOf_13
  CL3_Model_Inductives_BlockAbsRead_1 CL3_Model_Inductives_TargetCallKid_1 CL3_Model_Inductives_TargetCallKid_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.AdmVal.drop  Model_Inductives_TargetCallKid.lean:302 *)
Theorem CL_Model_AdmVal_drop:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envI:CL_Env) (envC:CL_Env) (mk:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envI (FST mk) /\ CL_Model_EnvModelM L envI (FST mk) (SND mk) ==>
       (!(mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
          CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
          (!(ctx:CL_NestCtx) (d:'V CL_Model_BlockData) (ns:CL_PosTree list) (psi:CL_Name -> num) (rho:num -> 'V) (xs:'V list) (own:num -> num) (G:num -> num -> 'V -> 'V -> bool) (prog:CL_NestHole list) (sigma:num -> 'V).
             CL_Model_AdmVal L envI envC mk mpC ctx d ns psi rho xs own G prog sigma ==>
             (!(own':num -> num).
                CL_Model_AdmVal L envI envC mk mpC ctx d ns psi rho xs own' G []
                  (\(q:num). sigma (q + LENGTH prog))))))
Proof
  rpt strip_tac >>
  ‘?vs. LENGTH vs = LENGTH prog /\
        CL_Model_trueVal L envC mpC ctx psi rho xs prog =
        CL_Semantics_consList vs (CL_Model_trueVal L envC mpC ctx psi rho xs [])’ by
    (mp_tac (Q.SPEC ‘L’ CL_Model_trueVal_append) >>
     impl_tac >- (first_assum ACCEPT_TAC) >>
     disch_then (mp_tac o Q.SPECL [‘envC’, ‘mpC’]) >>
     impl_tac >- simp [] >>
     disch_then (mp_tac o Q.SPECL [‘ctx’, ‘psi’, ‘rho’, ‘xs’, ‘prog’, ‘[]’]) >>
     PURE_REWRITE_TAC [APPEND_NIL] >>
     disch_then (fn th => exists_tac (rand (rator (rhs (concl th)))) >>
                          simp [th, LENGTH_COUNT_LIST])) >>
  ‘!q. CL_Model_trueVal L envC mpC ctx psi rho xs prog (q + LENGTH prog) =
       CL_Model_trueVal L envC mpC ctx psi rho xs [] q’ by
    (gen_tac >>
     qpat_x_assum ‘CL_Model_trueVal _ _ _ _ _ _ _ prog = _’ (simp o single o Once) >>
     qpat_x_assum ‘LENGTH vs = LENGTH prog’ (SUBST1_TAC o SYM) >>
     simp [CL_Semantics_consList_apply_add]) >>
  qpat_x_assum ‘CL_Model_AdmVal L envI envC mk mpC ctx d ns psi rho xs own G prog sigma’
    (strip_assume_tac o REWRITE_RULE [CL_Model_AdmVal_def, CL_Semantics_AgreeOff_def]) >>
  simp [CL_Model_AdmVal_def, CL_Semantics_AgreeOff_def, CL_Model_stackCtx_nil] >>
  rpt conj_tac
  >- (qpat_assum ‘CL_SetTheory L’ (fn st =>
        qpat_assum ‘CL_Semantics_Sat L _ sigma’ (fn sat =>
          mp_tac (MATCH_MP (MATCH_MP CL_Semantics_Sat_drop st) sat))) >>
      disch_then (mp_tac o Q.SPEC ‘LENGTH (prog:CL_NestHole list)’) >>
      simp [CL_Model_stackCtx_drop, CL_Model_stackCtx_nil])
  >- (rpt strip_tac >>
      ‘~CL_Model_holeP (CL_NestCtx_hiAt ctx (LENGTH prog)) ctx.nP
           (CL_NestCtx_hiAt ctx (LENGTH prog)) (q + LENGTH prog)’ by
        (qpat_x_assum ‘~CL_Model_holeP _ _ _ q’ mp_tac >>
         PURE_REWRITE_TAC [CL_Model_holeP_def, CL_NestCtx_hiAt_def] >> numLib.ARITH_TAC) >>
      qpat_x_assum ‘!i:num. ~CL_Model_holeP _ _ _ i ==> _’
        (mp_tac o Q.SPEC ‘q + LENGTH (prog:CL_NestHole list)’) >>
      simp [])
  >- (ntac 6 (FIRST [gen_tac, disch_tac]) >>
      ‘CL_NestCtx_hiAt ctx 0 - 1 - (ctx.nP + t) + LENGTH prog =
       CL_NestCtx_hiAt ctx (LENGTH prog) - 1 - (ctx.nP + t)’ by
        (qpat_assum ‘t < LENGTH ctx.names’ mp_tac >>
         PURE_REWRITE_TAC [CL_NestCtx_hiAt_def] >> numLib.ARITH_TAC) >>
      qpat_x_assum ‘!t:num. t < LENGTH ctx.names ==> _’ (mp_tac o Q.SPEC ‘t’) >>
      impl_tac >- (first_assum ACCEPT_TAC) >>
      disch_then (mp_tac o Q.SPEC ‘is’) >>
      impl_tac >- (first_assum ACCEPT_TAC) >>
      disch_then (mp_tac o Q.SPEC ‘y’) >>
      impl_tac >- fs [] >>
      qpat_x_assum ‘!q. CL_Model_trueVal _ _ _ _ _ _ _ prog (q + LENGTH prog) = _’
        (mp_tac o Q.SPEC ‘CL_NestCtx_hiAt ctx 0 - 1 - (ctx.nP + t)’) >>
      simp [] >> metis_tac [])
  >- simp [oEL_def]
QED
