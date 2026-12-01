Theory CL3_Model_Inductives_BlockPosRun_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Semantics_WellDenoted CLT_Semantics_Tower_TowerKit CLT_Semantics_Sat CLT_SetTheory_Core
  CLT_Model_Currency CLT_Kernel_Name CLT3_Kernel_Inductives_BlockInstall CLT_Kernel_Env CLT_Model_Env_EnvModel
  CLT3_Kernel_Inductives_BlockShape CLT_Kernel_Expr CLT_Kernel_CoreDefs CL_Semantics_Interp_1
  CLT_Semantics_Interp CLT_Term_Subst CL_Semantics_Kit_1 CL_Verify_Shift_1 CL_Verify_Leaves_1
  CLT_Kernel_ExprOps CL_Verify_Denote_ErasedEq_1 CLT_Kernel_Level CL_Model_Env_EnvModel_1 CL_Verify_Subst_1
  CLT_Verify_Shift CLT_Verify_Denote CL3_Semantics_Hoist_1 CL3_Model_Rules_InferSoundKit_1
  CL3_Model_Inductives_FormerInEnv_1 CL3_Model_Inductives_FormerInEnv_2 CL3_Model_Inductives_BlockRep_1
  CL3_Model_Inductives_BlockRep_2 CL3_Model_Inductives_BlockRep_3 CL3_Model_Inductives_BlockRep_4
  CL3_Model_Inductives_BlockRep_5 CL3_Model_Inductives_BlockAbsRead_1 CL3_Model_Inductives_StructFrameKit_1
  CL3_Model_Inductives_StructFrameKit_2 CL3_Model_Inductives_StructFrameKit_3
  CL3_Model_Inductives_StructFrameKit_4 CL3_Model_Inductives_StructFrameKit_5
  CL3_Model_Inductives_StructFrameKit_6 CL3_Model_Inductives_StructFrameKit_7
  CL3_Model_Inductives_StructFrameKit_8 CL3_Model_Inductives_StructFrameKit_9
  CL3_Model_Inductives_StructFrameKit_10 CL3_Semantics_Tower_SumTower_1 CL3_Semantics_Tower_SumTower_2
  CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4 CL3_Semantics_Tower_SumTower_5
  CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7 CL3_Semantics_Tower_SumTower_8
  CL3_Semantics_Tower_SumTower_9 CL3_Semantics_Tower_SumTower_10 CL3_Semantics_Tower_SumTower_11
  CL3_Semantics_Tower_SumTower_12 CL3_Semantics_Tower_SumTower_13 CL3_Semantics_Tower_SumTower_14
  CL3_Semantics_Tower_SumTower_15 CL3_Semantics_Tower_SumTower_16 CL3_Semantics_Tower_SumTower_17
  CL3_Semantics_Tower_SumTower_18 CL3_Semantics_Tower_SumTower_19 CL3_Semantics_Tower_SumTower_20
  CL3_Semantics_Tower_SumTower_21 CL3_Semantics_Tower_SumTower_22 CL3_Semantics_Tower_SumTower_23
  CL3_Semantics_Tower_SumTower_24 CL3_Model_Inductives_BlockStageCtors_1 CL3_Model_Inductives_BlockStageCtors_2
  CL3_Model_Inductives_BlockStageCtors_3 CL3_Model_Inductives_BlockStageCtors_4
  CL3_Model_Inductives_BlockData_1 CL3_Model_Inductives_BlockData_2 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_Kernel_Inductives_Positivity_1 CL3_Model_Env_CanonCrest_1
  CL3_Model_Env_CanonCrest_2 CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3
  CL3_Verify_Denote_ConstsBound_1 CL3_Verify_Denote_ConstsBound_2 CL3_Verify_Inductives_ReplaceApps_1
  CL3_Verify_Inductives_ReplaceApps_2 CL3_Verify_Inductives_ReplaceApps_3 CL3_Verify_Inductives_ReplaceApps_4
  CL3_Model_Inductives_BlockHoleRead_1 CL3_Model_Inductives_BlockHoleRead_2 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Verify_Inductives_NestScope_1 CL3_Verify_Inductives_NestScope_2 CL3_Model_Inductives_BlockCtorReads_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.wellDenoted_mkPisAV_dom  Model_Inductives_BlockPosRun.lean:65 *)
Theorem CL_Model_wellDenoted_mkPisAV_dom:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(ab:CL_Term_Term list) (Deltaa:CL_Term_Term list) (B:CL_Term_Term).
       (!(rho:num -> 'V).
          CL_Semantics_Sat L Deltaa rho ==> CL_Semantics_WellDenoted L rho (CL_Semantics_mkPisAV ab B)) ==>
       (!(i:num) (x:CL_Term_Term).
          oEL i ab = SOME x ==>
          (!(rho:num -> 'V).
             CL_Semantics_Sat L (REVERSE (TAKE i ab) ++ Deltaa) rho ==> CL_Model_WellDenotedTy L rho x)))
Proof
  gen_tac >> strip_tac >> Induct_on `ab`
  >- simp [oEL_def] >>
  rpt gen_tac >> simp [CL_Semantics_mkPisAV_def] >> strip_tac >>
  drule CL_Semantics_WellDenoted_hoist_piTy >>
  disch_then (qspecl_then [`Deltaa`, `h`, `CL_Semantics_mkPisAV ab B`] mp_tac) >>
  simp [] >> strip_tac >> Cases_on `i` >>
  simp [TAKE, REVERSE_DEF, GSYM APPEND_ASSOC, Excl "APPEND_ASSOC", oEL_def] >>
  rpt strip_tac >>
  qpat_x_assum `!GG BB. _ ==> !j y. _`
    (qspecl_then [`h::Deltaa`, `B`] mp_tac) >>
  simp [] >> disch_then irule >> qexists_tac `n` >> simp []
QED

(* Lean: ConLeche.Model.BlockHoleCtxFacts  Model_Inductives_BlockPosRun.lean:84 *)
Definition CL_Model_BlockHoleCtxFacts_def:
  (CL_Model_BlockHoleCtxFacts : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> 'V CL_Model_BlockData -> CL_Name list -> CL_ConstantVal list -> CL_BlockShape -> bool -> bool)
    (L:'V CL_SetTheory_ops)
    (env:CL_Env)
    (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (d:'V CL_Model_BlockData)
    (lps:CL_Name list)
    (formers:CL_ConstantVal list)
    (p1:CL_BlockShape)
    (isRec:bool) <=>
    (!(c:num) (cvTb:CL_ConstantVal).
       oEL c formers = SOME cvTb ==>
       CL_Model_FormerInEnv L env m cvTb (CL_blockCapsAt p1 c isRec) /\
       CL_Model_FormerData L env m cvTb (d.nP + CL_Model_BlockData_nIdxAt d c) d.resSort (d.ppsM c)) /\
    (!(c:num) (j:num) (ctor:CL_ConstantVal # num).
       oEL j (d.ctorsM c) = SOME ctor ==>
       CL_Model_BlockCtorRead L env m d lps c j ctor /\ CL_Model_BlockAbsRead L env m d lps c j ctor) /\
    (!(c:num) (j:num) (ctor:CL_ConstantVal # num).
       oEL j (d.ctorsM c) = SOME ctor ==> (FST ctor).levelParams = lps) /\
    (!(t:num).
       t < d.k ==>
       (!(psi:CL_Name -> num) (rho:num -> 'V).
          CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_params d psi)) rho ==>
          CL_Semantics_Sat L (REVERSE (TAKE d.nP (d.ppsM t psi))) rho))
End

(* Lean: ConLeche.Model.BlockCtorsCore.holeCtx  Model_Inductives_BlockPosRun.lean:103 *)
Theorem CL_Model_BlockCtorsCore_holeCtx:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(d:'V CL_Model_BlockData) (lps:CL_Name list) (formers:CL_ConstantVal list) (p1:CL_BlockShape) (isRec:bool) (A:num -> (CL_Name -> num) -> CL_Term_Term) (nc:num).
          CL_Model_BlockCtorsCore L env m d lps formers p1 isRec A nc ==>
          (!(c:num) (j:num) (ctor:CL_ConstantVal # num).
             oEL j (d.ctorsM c) = SOME ctor ==> (FST ctor).levelParams = lps) ==>
          (!(t:num).
             t < d.k ==>
             (!(psi:CL_Name -> num) (rho:num -> 'V).
                CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_params d psi)) rho ==>
                CL_Semantics_Sat L (REVERSE (TAKE d.nP (d.ppsM t psi))) rho)) ==>
          CL_Model_BlockHoleCtxFacts L env m d lps formers p1 isRec))
Proof
  simp [CL_Model_BlockCtorsCore_def, CL_Model_BlockHoleCtxFacts_def,
        CL_Model_BlockCtorRead_def] >> rpt strip_tac >> res_tac
QED

(* Lean: ConLeche.Model.ctorLps_of  Model_Inductives_BlockPosRun.lean:116 *)
Theorem CL_Model_ctorLps_of:
  !(d:'V CL_Model_BlockData) (lps:CL_Name list).
    (!(c:num) (j:num) (ctor:CL_ConstantVal # num).
       oEL j (d.ctorsM c) = SOME ctor ==> (FST ctor).levelParams = lps) ==>
    (!(p:CL_BlockShape).
       CL_BlockShape_lps p = lps ==>
       (!(memberCtors:(CL_ConstantVal # num) list list).
          LENGTH memberCtors = d.k ==>
          (!(c:num). c < d.k ==> oEL c memberCtors = SOME (d.ctorsM c)) ==>
          (!(c:num) (cs:(CL_ConstantVal # num) list).
             oEL c memberCtors = SOME cs ==>
             (!(ctor:CL_ConstantVal # num). MEM ctor cs ==> (FST ctor).levelParams = CL_BlockShape_lps p))))
Proof
  rpt strip_tac >>
  `c < (d:'V CL_Model_BlockData).k` by fs [oEL_EQ_EL] >>
  `oEL c memberCtors = SOME (d.ctorsM c)` by metis_tac [] >>
  `cs = d.ctorsM c` by fs [] >>
  `?j. oEL j cs = SOME ctor` by metis_tac [oEL_EQ_EL, MEM_EL] >>
  metis_tac []
QED

(* Lean: ConLeche.Model.BlockHoleCtxFacts.ctorLps  Model_Inductives_BlockPosRun.lean:132 *)
Theorem CL_Model_BlockHoleCtxFacts_ctorLps:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(d:'V CL_Model_BlockData) (lps:CL_Name list) (formers:CL_ConstantVal list) (p1:CL_BlockShape) (isRec:bool).
          CL_Model_BlockHoleCtxFacts L env m d lps formers p1 isRec ==>
          (!(p:CL_BlockShape).
             CL_BlockShape_lps p = lps ==>
             (!(memberCtors:(CL_ConstantVal # num) list list).
                LENGTH memberCtors = d.k ==>
                (!(c:num). c < d.k ==> oEL c memberCtors = SOME (d.ctorsM c)) ==>
                (!(c:num) (cs:(CL_ConstantVal # num) list).
                   oEL c memberCtors = SOME cs ==>
                   (!(ctor:CL_ConstantVal # num).
                      MEM ctor cs ==> (FST ctor).levelParams = CL_BlockShape_lps p))))))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  qpat_x_assum `CL_Model_BlockHoleCtxFacts _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [CL_Model_BlockHoleCtxFacts_def]) >>
  metis_tac [CL_Model_ctorLps_of]
QED

(* Lean: ConLeche.Model.wellDenoted_mkPisAV_drop  Model_Inductives_BlockPosRun.lean:141 *)
Theorem CL_Model_wellDenoted_mkPisAV_drop:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(n:num) (ab:CL_Term_Term list) (Deltaa:CL_Term_Term list) (B:CL_Term_Term).
       (!(rho:num -> 'V).
          CL_Semantics_Sat L Deltaa rho ==> CL_Semantics_WellDenoted L rho (CL_Semantics_mkPisAV ab B)) ==>
       (!(rho:num -> 'V).
          CL_Semantics_Sat L (REVERSE (TAKE n ab) ++ Deltaa) rho ==>
          CL_Semantics_WellDenoted L rho (CL_Semantics_mkPisAV (DROP n ab) B)))
Proof
  gen_tac >> strip_tac >> Induct_on `n` >- simp [] >>
  Cases_on `ab` >- simp [TAKE, DROP] >>
  rpt gen_tac >> simp [CL_Semantics_mkPisAV_def, TAKE, DROP, REVERSE_DEF, GSYM APPEND_ASSOC, Excl "APPEND_ASSOC"] >>
  strip_tac >> drule CL_Semantics_WellDenoted_hoist_pi >>
  disch_then (qspecl_then [`Deltaa`, `h`, `CL_Semantics_mkPisAV t B`] mp_tac) >>
  simp [] >> strip_tac >> first_x_assum (qspecl_then [`t`, `h::Deltaa`, `B`] mp_tac) >> simp []
QED

(* Lean: ConLeche.Model.spineFit_range_lift  Model_Inductives_BlockPosRun.lean:154 *)
Theorem CL_Model_spineFit_range_lift:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(TT:num -> CL_Term_Term) (f:num -> 'V) (rho:num -> 'V) (k:num).
       (!(t:num). t < k ==> L.Mem (f t) (CL_Semantics_interp L rho (TT t))) ==>
       CL_Semantics_SpineFit L rho (MAP (\(t:num). CL_Term_Term_liftN t (TT t) 0) (COUNT_LIST k))
         (MAP f (COUNT_LIST k)))
Proof
  gen_tac >> strip_tac >> gen_tac >> gen_tac >> gen_tac >> Induct_on `k`
  >- simp [COUNT_LIST_SNOC, CL_Semantics_SpineFit_def] >>
  strip_tac >>
  `CL_Semantics_SpineFit L rho
      (MAP (\t. CL_Term_Term_liftN t (TT t) 0) (COUNT_LIST k)) (MAP f (COUNT_LIST k))`
      by (first_x_assum irule >> rpt strip_tac >> first_x_assum irule >> decide_tac) >>
  simp [COUNT_LIST_SNOC, SNOC_APPEND, Excl "APPEND_SNOC", MAP_APPEND] >>
  irule CL_Semantics_SpineFit_append >> simp [CL_Semantics_SpineFit_def] >>
  `CL_Semantics_shiftE k 0 (CL_Semantics_consList (MAP f (COUNT_LIST k)) rho) = rho`
      by (mp_tac (Q.SPECL [`MAP f (COUNT_LIST k)`, `rho`] CL_Semantics_shiftE_consList) >> simp [LENGTH_COUNT_LIST]) >>
  simp [CL_Semantics_interp_liftN]
QED

(* Lean: ConLeche.Model.formerHoleTy_at  Model_Inductives_BlockPosRun.lean:168 *)
Theorem CL_Model_formerHoleTy_at:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(cvTb:CL_ConstantVal) (nP:num) (nI:num) (resSort:CL_Level) (pps:(CL_Name -> num) -> CL_Term_Term list).
          CL_Model_FormerData L env m cvTb (nP + nI) resSort pps ==>
          ~CL_Expr_hasFvar cvTb.type ==>
          CL_Expr_looseBVarsBounded 0 cvTb.type ==>
          CL_Expr_constsResolve env cvTb.type ==>
          (!(fvsP:CL_Expr list).
             LENGTH fvsP = nP ==>
             (!(i:num) (x:CL_Expr). oEL i fvsP = SOME x ==> (?(ty:CL_Expr). x = CL_Expr_fvar i ty)) ==>
             (!(x:CL_Expr). MEM x fvsP ==> CL_Expr_WScoped nP x) ==>
             (!(x:CL_Expr). MEM x fvsP ==> CL_Verify_ConstsBound env x) ==>
             (!(ty:CL_Expr).
                CL_instPisWith fvsP cvTb.type = SOME ty ==>
                (!(psi:CL_Name -> num) (D:num).
                   nP <= D ==>
                   CL_Verify_denote m env psi D ty =
                     SOME
                       (CL_Term_Term_liftN (D - nP)
                          (CL_Semantics_mkPisAV (DROP nP (pps psi))
                             (CL_Term_Term_sort (CL_Level_eval psi resSort)))
                          0)) /\
                CL_Expr_WScoped nP ty /\
                CL_Expr_looseBVarsBounded 0 ty /\
                CL_Verify_ConstsBound env ty /\
                (!(l:num # CL_Expr).
                   MEM l (CL_Expr_fvarLeaves ty) ==>
                   (?(a:CL_Expr). MEM a fvsP /\ MEM l (CL_Expr_fvarLeaves a)))))))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  `CL_Model_Expr_ErasedEqL fvsP (CL_Model_canonParams nP)` by
    (irule (Q.SPECL [`fvsP`, `CL_Model_canonParams nP`, `0`] CL_Model_erasedEqL_of_fvarIdx) >>
     simp [CL_Model_canonParams_length] >> metis_tac [CL_Model_canonParams_getElemQ]) >>
  `?r. CL_instPisWith (CL_Model_canonParams nP) cvTb.type = SOME r /\ CL_Expr_ErasedEq ty r` by
    metis_tac [CL_Model_instPisWith_erasedEq, CL_Expr_ErasedEq_rfl] >>
  rpt conj_tac
  >- (rpt strip_tac >>
      `!n psi k. CL_Term_Term_liftN 1 (m n psi) k = m n psi` by
        metis_tac [CL_Model_EnvModel_acval_closed] >>
      qpat_x_assum `CL_Model_FormerData _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [CL_Model_FormerData_def]) >>
      `IS_SOME (CL_Expr_stripPis nP cvTb.type)` by
        (irule CL_stripPis_isSome_of_le >> qexists_tac `nP + nI` >> simp []) >>
      `nP <= LENGTH (pps psi)` by simp [] >>
      `CL_Verify_denote m env psi 0 cvTb.type =
         SOME (CL_Semantics_mkPisAV (pps psi) (CL_Term_Term_sort (CL_Level_eval psi resSort)))` by simp [] >>
      mp_tac (Q.SPECL [`env`, `m`] CL_Model_formerHoleTy_read) >>
      impl_tac >- simp [] >>
      disch_then (qspecl_then [`psi`, `cvTb.type`, `nP`] mp_tac) >>
      simp [] >>
      disch_then (qspecl_then [`pps psi`, `CL_Term_Term_sort (CL_Level_eval psi resSort)`] mp_tac) >>
      simp [] >> strip_tac >> gvs [] >>
      metis_tac [CL_Verify_denote_erasedEq])
  >- metis_tac [CL_wscoped_instPisWith, CL_Expr_WScoped_of_not_hasFvar]
  >- (irule CL_looseBVarsBounded_instPisWith >> qexistsl_tac [`fvsP`,`cvTb.type`] >>
      simp [] >> rpt strip_tac >>
      `?i. oEL i fvsP = SOME a` by metis_tac [oEL_EQ_EL,MEM_EL] >>
      `?t. a = CL_Expr_fvar i t` by metis_tac [] >> simp [CL_Expr_looseBVarsBounded_def])
  >- metis_tac [CL_Model_constsBound_instPisWith, CL_Verify_constsBound_of_constsResolve]
  >- (rpt strip_tac >> `CL_Expr_fvarLeaves cvTb.type = []` by
        metis_tac [CL_Expr_fvarLeaves_eq_nil_of_not_hasFvar] >>
      qpat_x_assum `CL_instPisWith fvsP cvTb.type = SOME ty`
        (mp_tac o MATCH_MP (Q.SPECL [`fvsP`, `cvTb.type`, `ty`] CL_fvarLeaves_instPisWith)) >> simp [])
QED
