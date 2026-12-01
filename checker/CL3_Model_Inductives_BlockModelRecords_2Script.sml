Theory CL3_Model_Inductives_BlockModelRecords_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Inductives_BlockShape CLT_Kernel_Env
  CLT_Kernel_Name CLT_Model_Env_EnvModel CLT_Semantics_Sat CLT_SetModel_TupleTower CLT_SetTheory_Core
  CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_LfpTuple CLT_SetTheory_Derive_Pt CLT_Term_Syntax CL_T3FEnvOk
  CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr CLT_Semantics_Interp
  CLT_Kernel_CoreDefs CLT3_Kernel_Inductives_BlockInstall CLT_SetTheory_Derive_Tg CL3_Model_Env_BlockLfp_1
  CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5
  CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Model_Env_LfpHoleOp_1
  CL3_Model_Env_LfpHoleOp_2 CL3_Model_Env_LfpHoleOp_3 CL3_Model_Env_LfpHoleOp_4 CL3_Model_Inductives_BlockRep_1
  CL3_Model_Inductives_BlockRep_2 CL3_Model_Inductives_BlockRep_3 CL3_Model_Inductives_BlockRep_4
  CL3_Model_Inductives_BlockRep_5 CL3_Model_Inductives_BlockStageCtors_1 CL3_Model_Inductives_BlockStageCtors_2
  CL3_Model_Inductives_BlockStageCtors_3 CL3_Model_Inductives_BlockStageCtors_4 CL3_Semantics_Tower_FixTower_1
  CL3_Semantics_Tower_FixTower_2 CL3_Semantics_Tower_FixTower_3 CL3_Semantics_Tower_FixTower_4
  CL3_Semantics_Tower_FixTower_5 CL3_Semantics_Tower_FixTower_6 CL3_Semantics_Tower_FixTower_7
  CL3_Semantics_Tower_FixTower_8 CL3_Semantics_Tower_FixTower_9 CL3_Semantics_Tower_FixTower_10
  CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3
  CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6
  CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9
  CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12
  CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14 CL3_SetModel_TaggedSum_1
  CL3_SetModel_Access_1 CL3_SetModel_Access_2 CL3_SetModel_Access_3 CL3_SetModel_Access_4 CL3_SetModel_Access_5
  CL3_SetModel_Access_6 CL3_SetModel_Access_7 CL3_SetModel_Access_8 CL3_SetModel_Access_9
  CL3_Model_Inductives_FormerInEnv_1 CL3_Model_Inductives_FormerInEnv_2 CL3_Semantics_Tower_SumTower_1
  CL3_Semantics_Tower_SumTower_2 CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4
  CL3_Semantics_Tower_SumTower_5 CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7
  CL3_Semantics_Tower_SumTower_8 CL3_Semantics_Tower_SumTower_9 CL3_Semantics_Tower_SumTower_10
  CL3_Semantics_Tower_SumTower_11 CL3_Semantics_Tower_SumTower_12 CL3_Semantics_Tower_SumTower_13
  CL3_Semantics_Tower_SumTower_14 CL3_Semantics_Tower_SumTower_15 CL3_Semantics_Tower_SumTower_16
  CL3_Semantics_Tower_SumTower_17 CL3_Semantics_Tower_SumTower_18 CL3_Semantics_Tower_SumTower_19
  CL3_Semantics_Tower_SumTower_20 CL3_Semantics_Tower_SumTower_21 CL3_Semantics_Tower_SumTower_22
  CL3_Semantics_Tower_SumTower_23 CL3_Semantics_Tower_SumTower_24 CL3_Model_Inductives_FixKit_1
  CL3_Model_Inductives_FixKit_2 CL3_Model_Inductives_FixKit_3 CL3_Model_Inductives_FixKit_5
  CL3_Model_Inductives_FixKit_6 CL3_Model_Inductives_FixKit_7 CL3_Model_Inductives_FixKit_8
  CL3_Model_Inductives_FixKit_9 CL3_Model_Inductives_FixKit_10 CL3_Model_Inductives_FixKit_11
  CL3_Model_Inductives_FixKit_12 CL3_Model_Inductives_FixKit_13 CL3_Model_Inductives_FixKit_14
  CL3_Model_Inductives_FixKit_15 CL3_Model_Inductives_FixKit_16 CL3_Model_Inductives_FixKit_17
  CL3_Model_Inductives_FixKit_18 CL3_Semantics_Tower_BlockTower_1 CL3_Semantics_Tower_BlockTower_2
  CL3_Semantics_Tower_BlockTower_3 CL3_Semantics_Tower_BlockTower_4 CL3_Semantics_Tower_BlockTower_5
  CL3_Semantics_Tower_BlockTower_6 CL3_Semantics_Tower_BlockTower_7 CL3_Semantics_Tower_BlockTower_8
  CL3_Semantics_Tower_BlockTower_9 CL3_Semantics_Tower_BlockTower_10 CL3_Semantics_Tower_BlockTower_11
  CL3_Semantics_Tower_BlockTower_12 CL3_Semantics_Tower_BlockTower_13 CL3_Semantics_Tower_BlockTower_14
  CL3_Semantics_Tower_BlockTower_15 CL3_Semantics_Tower_BlockTower_16 CL3_Semantics_Tower_BlockTower_17
  CL3_Model_Inductives_BlockLfpHoles_1 CL3_Model_Inductives_BlockLfpHoles_2 CL3_Kernel_Inductives_FieldTele_1
  CL3_Kernel_Inductives_FieldTele_2 CL3_Kernel_Inductives_FieldTele_3 CL3_Model_Inductives_BlockHoleFold_1
  CL3_Model_Inductives_BlockHoleFold_2 CL3_Model_Inductives_BlockHoleFold_3
  CL3_Model_Inductives_BlockHoleFold_4 CL3_Model_Inductives_BlockHoleFold_5
  CL3_Model_Inductives_BlockHoleFold_6 CL3_Model_Inductives_BlockAbsRead_1 CL3_Model_Inductives_BlockModel_1
  CL3_Model_Inductives_SumKit_1 CL3_Model_Inductives_SumKit_2 CL3_Model_Inductives_SumKit_3
  CL3_Model_Inductives_SumKit_4 CL3_Model_Inductives_SumKit_5 CL3_Model_Inductives_SumKit_6
  CL3_Model_Inductives_SumKit_7 CL3_Model_Inductives_SumKit_8 CL3_Model_Inductives_SumKit_9
  CL3_Model_Inductives_StructFrameKit_1 CL3_Model_Inductives_StructFrameKit_2
  CL3_Model_Inductives_StructFrameKit_3 CL3_Model_Inductives_StructFrameKit_4
  CL3_Model_Inductives_StructFrameKit_5 CL3_Model_Inductives_StructFrameKit_6
  CL3_Model_Inductives_StructFrameKit_7 CL3_Model_Inductives_StructFrameKit_8
  CL3_Model_Inductives_StructFrameKit_9 CL3_Model_Inductives_StructFrameKit_10 CL3_SetTheory_Derive_LfpTuple_1
  CL3_SetTheory_Derive_LfpTuple_2 CL3_Model_Inductives_BlockData_1 CL3_Model_Inductives_BlockData_2
  CL3_Model_Inductives_BlockModelRecords_1 CL3_Model_Inductives_BlockModel_1
  CL3_Model_Inductives_FixKit_3 CL3_Model_Inductives_SumKit_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.blockModelAt_of_records  Model_Inductives_BlockModelRecords.lean:92 *)
Theorem CL_Model_blockModelAt_of_records:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envC:CL_Env) (envI:CL_Env) (mo:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L envC mo ==>
       (!(d:'V CL_Model_BlockData) (lps:CL_Name list) (formers:CL_ConstantVal list) (p1:CL_BlockShape) (isRec:bool) (FF:num) (A:num -> (CL_Name -> num) -> CL_Term_Term).
          CL_Model_BlockNamesOk d formers ==>
          CL_Model_BlockCtorsStage L FF d lps formers p1 isRec A envI ==>
          CL_Model_BlockCtorsCore L envC mo d lps formers p1 isRec A d.k ==>
          d.nInst = 0 ==>
          0 < d.k ==>
          (!(psi:CL_Name -> num) (rhop:num -> 'V).
             d.Phi psi rhop = CL_Model_LfpDatum_holeOp L (CL_Model_BlockData_toLfp d) psi rhop) ==>
          (!(psi:CL_Name -> num) (c:num) (j:num) (fs:'V list).
             d.inj psi c j fs =
               (if CL_Model_BlockData_w d psi = 0 then
                  CL_SetTheory_pt L
                else
                  CL_SetTheory_Tower_inj L j (CL_SetTheory_Tower_mkTower L (fs ++ [CL_SetTheory_pt L])))) ==>
          CL_Model_BlockModelAt L envC mo d.memberNames d))
Proof
  let
    fun start th xs = mp_tac (Q.SPECL xs th)
    fun at xs = DISCH_THEN (fn th => start th xs)
    val feed = impl_tac >- FIRST_ASSUM ACCEPT_TAC
    fun only qs ts =
      case qs of [] => POP_ASSUM_LIST (K (metis_tac ts))
      | q::rest => qpat_x_assum q (fn th => only rest (th::ts))
    val fss = ‘!psi c j ctor. oEL j (d.ctorsM c) = SOME ctor ==> CL_List_getD _ _ _ = _’
    val dslen = ‘!psi c j ctor. oEL j (d.ctorsM c) = SOME ctor ==> LENGTH (d.dsF c j psi) = _’
    val shape = ‘!c psi. c < d.k ==> LENGTH (d.ppsM c psi) = _’
    val params = ‘!psi c rho. c < d.k ==> (CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_params d psi)) rho <=> _)’
    val frm = ‘!m. m < d.k ==> !j ctor. oEL j (d.ctorsM m) = SOME ctor ==> _ /\ _’
    val sat = ‘CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_params d _)) _’
    val kh = ‘(c:num) < d.k’
    val zero = ‘0 < (d:'V CL_Model_BlockData).k’
    val cj = ‘oEL j (d.ctorsM c) = SOME _’
    val cn = ‘oEL n (d.ctorsM c) = SOME _’
    val frameParams = ‘!m. m < d.k ==> !psi rho. CL_Semantics_Sat L (REVERSE (TAKE d.nP (d.ppsM m psi))) rho ==> !c. _’
  in
  rpt (gen_tac ORELSE disch_tac) >>
  ‘CL_Model_BlockData_N d = d.k’ by simp [CL_Model_BlockData_N_def] >>
  (* The stored field lists follow the constructors in list order. *)
  ‘!psi c. LENGTH (CL_Model_BlockData_Fss d c psi) = LENGTH (d.ctorsM c)’
    by simp [CL_Model_BlockData_Fss_def, CL_Model_BlockData_cds_def,
             CL_Model_fssOfR_length, CL_Model_fixCtorDataList_length] >>
  ‘!psi c j ctor. oEL j (d.ctorsM c) = SOME ctor ==>
    CL_List_getD (CL_Model_BlockData_Fss d c psi) j [] = DROP d.nP (d.dsF c j psi)’ by
    (rpt strip_tac >> simp [CL_Model_BlockData_Fss_def, CL_Model_BlockData_cds_def] >>
     irule CL_Model_fssOfR_fixCtorDataList_getD >> metis_tac []) >>
  ‘CL_Model_BlockHoleFacts L envC mo d lps’ by
    (start CL_Model_blockHoleFacts_of_stage [‘L’] >> feed >>
     at [‘FF’,‘envC’,‘envI’,‘mo’] >> feed >>
     at [‘d’,‘lps’,‘formers’,‘p1’,‘isRec’,‘A’,‘(d:'V CL_Model_BlockData).k’] >>
     feed >> feed >> feed >> feed >> simp []) >>
  start CL_Model_BlockCtorsStage_idxOkAt [‘L’] >> feed >>
  at [‘envI’,‘d’,‘lps’,‘formers’,‘p1’,‘isRec’,‘FF’,‘A’] >> feed >> feed >>
  disch_tac >>
  start CL_Model_blockHoleFib_of_records [‘L’] >> feed >>
  at [‘envC’,‘envI’,‘mo’] >> feed >>
  at [‘d’,‘lps’,‘formers’,‘p1’,‘isRec’,‘FF’,‘A’] >>
  feed >> feed >> feed >> feed >> feed >> feed >> disch_tac >>
  qpat_x_assum ‘CL_Model_BlockCtorsCore _ _ _ _ _ _ _ _ _ _’
    (strip_assume_tac o REWRITE_RULE [CL_Model_BlockCtorsCore_def]) >>
  qpat_x_assum ‘CL_Model_BlockCtorsStage _ _ _ _ _ _ _ _ _’
    (strip_assume_tac o REWRITE_RULE [CL_Model_BlockCtorsStage_def]) >>
  qpat_x_assum ‘CL_Model_BlockNamesOk _ _’
    (strip_assume_tac o REWRITE_RULE [CL_Model_BlockNamesOk_def]) >>
  ‘!psi c j ctor. oEL j (d.ctorsM c) = SOME ctor ==>
                LENGTH (d.dsF c j psi) = d.nP + SND ctor’ by
    (rpt strip_tac >>
     qpat_x_assum ‘!c j ctor. oEL j (d.ctorsM c) = SOME ctor ==> CL_Expr_constsResolve _ _ /\ _’
       (fn th => mp_tac (Q.SPECL [‘c’,‘j’,‘ctor’] th)) >> feed >>
     simp [CL_Model_BlockCtorDataI_def, CL_Model_CtorDataI_def]) >>
  ‘!psi c rho. c < d.k ==>
    (CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_params d psi)) rho <=>
     CL_Semantics_Sat L (REVERSE (TAKE d.nP (d.ppsM c psi))) rho)’ by
    (rpt gen_tac >> disch_tac >>
     simp [CL_Model_BlockData_params_def] >> eq_tac >> disch_tac >>
     only [frameParams, kh, zero,
           ‘CL_Semantics_Sat L (REVERSE (TAKE d.nP (d.ppsM _ _))) _’] []) >>
  ‘!c psi. c < d.k ==> mo (CL_Model_BlockData_memberName d c) psi = A c psi’ by
    (rpt strip_tac >>
     ‘oEL c formers = SOME (EL c formers)’ by simp [oEL_THM] >>
     only [‘!c cv. oEL c formers = SOME cv ==> CL_Model_BlockData_memberName d c = cv.name’,
           ‘!c cv. oEL c formers = SOME cv ==> CL_Model_FormerInEnv _ _ _ _ _ /\ _’,
           ‘oEL c formers = SOME _’] []) >>
  (* Identify the datum operator and its least tuple with the hole-chain versions. *)
  ‘!psi rhop. d.Phi psi rhop =
     CL_Semantics_blockPhiG L d.k (CL_Model_BlockData_w d psi) rhop
       (\c. d.uM c psi) (\c. CL_Model_BlockData_IdsM d c psi)
       (CL_Model_LfpDatum_holeChains (CL_Model_BlockData_toLfp d) psi)’ by
    (rpt gen_tac >> qpat_x_assum ‘!psi rhop. d.Phi psi rhop = _’
       (fn th => ONCE_REWRITE_TAC [th]) >>
     simp [CL_Model_LfpDatum_holeOp_def, CL_Model_BlockData_toLfp_def]) >>
  ‘!psi rhop. CL_Model_BlockData_idx L d psi rhop =
     CL_Semantics_blockIdx L (\c. d.uM c psi) rhop (\c. CL_Model_BlockData_IdsM d c psi)’
    by simp [FUN_EQ_THM, CL_Model_BlockData_idx_def, CL_Semantics_blockIdx_def] >>
  ‘!psi rhop. CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_params d psi)) rhop ==>
    !c. c < CL_Model_BlockData_N d ==> !t.
    L.Mem t (CL_Model_BlockData_idx L d psi rhop c) ==> !j fs.
    (CL_Model_LfpDatum_HFits L (CL_Model_BlockData_toLfp d) psi rhop
       (CL_SetTheory_lfpTuple L (CL_Model_BlockData_w d psi) (CL_Model_BlockData_N d)
          (CL_Model_BlockData_idx L d psi rhop) (d.Phi psi rhop)) t c j fs <=>
     CL_Model_BlockData_DeclaredFit L d psi rhop t c j fs)’ by
    (rpt (gen_tac ORELSE disch_tac) >>
     ‘c < d.k’ by fs [] >>
     ‘CL_SetTheory_lfpTuple L (CL_Model_BlockData_w d psi) (CL_Model_BlockData_N d)
          (CL_Model_BlockData_idx L d psi rhop) (d.Phi psi rhop) =
       CL_Semantics_blockFamG L d.k (CL_Model_BlockData_w d psi) rhop
         (\c. d.uM c psi) (\c. CL_Model_BlockData_IdsM d c psi)
         (CL_Model_LfpDatum_holeChains (CL_Model_BlockData_toLfp d) psi)’
       by simp [CL_Semantics_blockFamG_def] >>
     qpat_x_assum ‘CL_SetTheory_lfpTuple _ _ _ _ _ = _’ (fn th => PURE_REWRITE_TAC [th]) >>
     start CL_Model_blockHFits_lfp_iff [‘L’] >> feed >> at [‘envC’,‘mo’] >> feed >>
     at [‘d’,‘lps’] >> feed >> feed >> at [‘A’,‘psi’] >>
     (impl_tac >- simp []) >> at [‘rhop’] >> feed >>
     (impl_tac >- (simp [] >> only [shape] [])) >>
     (impl_tac >- (simp [CL_Semantics_BlockIdxOk_def] >> rpt strip_tac >>
                   only [‘!psi rhop. CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_params d psi)) rhop ==> !c. _ ==> CL_Semantics_IdxOk _ _ _ _’,
                         sat, ‘CL_Model_BlockData_N d = d.k’, ‘m < d.k’] [])) >>
     (impl_tac >- simp []) >> at [‘c’] >> feed >>
     (impl_tac >-
       (start CL_Model_blockOverride [‘L’] >> feed >> at [‘envC’,‘mo’] >> feed >>
        at [‘d’,‘lps’] >> feed >> at [‘A’,‘psi’] >> (impl_tac >- simp []) >>
        at [‘rhop’] >> feed >> at [‘c’] >> feed >> simp [])) >>
     at [‘t’,‘j’,‘fs’] >> simp []) >>
  (* Assemble the component and constructor obligations. *)
  start CL_Model_blockModelAt_of_stages [‘L’] >> feed >>
  at [‘envC’,‘mo’] >> feed >> at [‘(d:'V CL_Model_BlockData).memberNames’,‘d’] >>
  (impl_tac >- simp []) >> feed >> feed >> (impl_tac >- simp []) >>
  (impl_tac >- (simp [] >> only [shape] [])) >> feed >> feed >>
  (impl_tac >- (rpt strip_tac >> simp [] >> irule CL_Semantics_blockPhi_maps_of >> simp [])) >>
  (impl_tac >- (rpt strip_tac >>
    only [‘!psi rhop. CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_params d psi)) rhop ==> CL_SetTheory_AccW _ _ _ _ _ /\ _’, sat] [])) >> feed >>
  at [‘CL_Model_LfpDatum_holeChains (CL_Model_BlockData_toLfp (d:'V CL_Model_BlockData))’] >>
  (impl_tac >- (rpt strip_tac >> simp [])) >>
  (impl_tac >- (rpt (gen_tac ORELSE disch_tac) >> simp [])) >>
  (impl_tac >- (simp [] >> only [params] [])) >>
  (impl_tac >- (simp [] >> only [‘!c. c < d.k ==> !j ctor. oEL j (d.ctorsM c) = SOME ctor ==> CL_Env_findQ _ _ = _ /\ _’] [])) >>
  (impl_tac >- (rpt strip_tac >>
     ‘oEL j (d.ctorsM c) = SOME (EL j (d.ctorsM c))’ by simp [oEL_THM] >>
     only [fss,cj] [])) >>
  (impl_tac >-
    (rpt strip_tac >>
     ‘oEL j (d.ctorsM c) = SOME (EL j (d.ctorsM c))’ by simp [oEL_THM] >>
     ‘CL_List_getD (CL_Model_BlockData_Fss d c psi) j [] = DROP d.nP (d.dsF c j psi)’
       by only [fss,cj] [] >>
     ‘LENGTH (d.dsF c j psi) = d.nP + SND (EL j (d.ctorsM c))’ by only [dslen,cj] [] >> simp [])) >>
  (impl_tac >- (simp [] >> rpt strip_tac >>
     ‘oEL j (d.ctorsM c) = SOME (EL j (d.ctorsM c))’ by simp [oEL_THM] >>
     only [params,frm,cj,kh] [])) >>
  (impl_tac >-
    (rpt strip_tac >> irule CL_Semantics_SumFieldsOkB_uChains >>
     simp [CL_Semantics_SumFieldsOkB_def] >> rpt strip_tac >>
     qpat_x_assum ‘MEM Fs _’ (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
     ‘n < LENGTH (d.ctorsM c)’ by
       (qpat_x_assum ‘n < LENGTH (CL_Model_BlockData_Fss d c psi)’ mp_tac >> simp []) >>
     ‘oEL n (d.ctorsM c) = SOME (EL n (d.ctorsM c))’ by simp [oEL_THM] >>
     ‘CL_List_getD (CL_Model_BlockData_Fss d c psi) n [] = DROP d.nP (d.dsF c n psi)’
       by only [fss,cn] [] >>
     ‘CL_List_getD (CL_Model_BlockData_Fss d c psi) n [] = EL n (CL_Model_BlockData_Fss d c psi)’
       by (qpat_x_assum ‘n < LENGTH (CL_Model_BlockData_Fss d c psi)’ (fn th =>
             SIMP_TAC (srw_ss()) [CL_List_getD_def, CL_Option_getD_def, oEL_THM, th])) >>
     ‘c < d.k’ by fs [] >>
     only [params,frm,cn,kh,sat,
          ‘CL_List_getD (CL_Model_BlockData_Fss d c psi) n [] = DROP _ _’,
          ‘CL_List_getD (CL_Model_BlockData_Fss d c psi) n [] = EL _ _’,
          ‘Fs = EL n _’] [])) >>
  (impl_tac >-
    (rpt strip_tac >>
     ‘oEL j (d.ctorsM c) = SOME (EL j (d.ctorsM c))’ by simp [oEL_THM] >>
     ‘CL_List_getD (CL_Model_BlockData_Fss d c psi) j [] = DROP d.nP (d.dsF c j psi)’
       by only [fss,cj] [] >>
     ‘CL_List_getD (CL_Model_BlockData_Ess d c psi) j [] = d.esF c j psi’ by
       (simp [CL_Model_BlockData_Ess_def, CL_Model_BlockData_cds_def] >>
        irule CL_Model_essOfR_fixCtorDataList_getD >> metis_tac []) >>
     ‘c < d.k’ by fs [] >>
     simp [GSYM CL_Semantics_idxValsAt_def] >>
     only [params,frm,cj,kh,sat,‘CL_Semantics_SpineFit _ _ _ _’,
           ‘CL_List_getD (CL_Model_BlockData_Fss d c psi) j [] = DROP _ _’] [])) >> simp []
  end
QED
