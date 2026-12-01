Theory CL3_Semantics_Tower_BlockTower_9
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_SetModel_TupleTower CLT_Term_Syntax CLT_SetModel_Value CLT_SetTheory_Derive_Graphs CLT_Term_Const
  CLT_SetTheory_Derive_LfpTuple CLT_SetTheory_Core CLT_SetModel_Ops CLT_SetTheory_Derive_LfpFam
  CLT_Semantics_Interp CLT_Semantics_WellDenoted CL_SetModel_Ops_3 CL_Semantics_WellDenoted_1
  CL_Semantics_Interp_1 CLT_SetTheory_Derive_TypeU CLT_Verify_Denote CLT_SetTheory_Derive_Pt CL_SetModel_Ops_2
  CLT_SetTheory_Derive_Univ CL_SetTheory_Derive_Univ_1 CLT_Term_Subst CL_Semantics_BasisOk_1 CL_Semantics_Kit_1
  CLT_Semantics_Tower_TowerKit CL3_SetTheory_Derive_LfpTuple_1 CL3_SetTheory_Derive_LfpTuple_2
  CL3_Semantics_Tower_FixTower_1 CL3_Semantics_Tower_FixTower_2 CL3_Semantics_Tower_FixTower_3
  CL3_Semantics_Tower_FixTower_4 CL3_Semantics_Tower_FixTower_5 CL3_Semantics_Tower_FixTower_6
  CL3_Semantics_Tower_FixTower_7 CL3_Semantics_Tower_FixTower_8 CL3_Semantics_Tower_FixTower_9
  CL3_Semantics_Tower_FixTower_10 CL3_SetModel_Value_1 CL3_SetModel_Value_2 CL3_SetModel_Value_3
  CL3_SetModel_Value_4 CL3_Semantics_BasisOk_1 CL3_Semantics_BasisOk_2 CL3_Semantics_BasisOk_3
  CL3_Semantics_Tower_SumTower_1 CL3_Semantics_Tower_SumTower_2 CL3_Semantics_Tower_SumTower_3
  CL3_Semantics_Tower_SumTower_4 CL3_Semantics_Tower_SumTower_5 CL3_Semantics_Tower_SumTower_6
  CL3_Semantics_Tower_SumTower_7 CL3_Semantics_Tower_SumTower_8 CL3_Semantics_Tower_SumTower_9
  CL3_Semantics_Tower_SumTower_10 CL3_Semantics_Tower_SumTower_11 CL3_Semantics_Tower_SumTower_12
  CL3_Semantics_Tower_SumTower_13 CL3_Semantics_Tower_SumTower_14 CL3_Semantics_Tower_SumTower_15
  CL3_Semantics_Tower_SumTower_16 CL3_Semantics_Tower_SumTower_17 CL3_Semantics_Tower_SumTower_18
  CL3_Semantics_Tower_SumTower_19 CL3_Semantics_Tower_SumTower_20 CL3_Semantics_Tower_SumTower_21
  CL3_Semantics_Tower_SumTower_22 CL3_Semantics_Tower_SumTower_23 CL3_Semantics_Tower_SumTower_24
  CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3
  CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6
  CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9
  CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12
  CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14 CL3_SetTheory_Derive_LfpFam_1
  CL3_SetTheory_Derive_LfpFam_2 CL3_SetTheory_Derive_LfpFam_3 CL3_Semantics_Tower_BlockTower_1
  CL3_Semantics_Tower_BlockTower_2 CL3_Semantics_Tower_BlockTower_3 CL3_Semantics_Tower_BlockTower_4
  CL3_Semantics_Tower_BlockTower_5 CL3_Semantics_Tower_BlockTower_6 CL3_Semantics_Tower_BlockTower_7
  CL3_Semantics_Tower_BlockTower_8
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem blockFunVG_mem_tuple[local]:
  !L k w rhop uf Idss Chs.
  CL_SetTheory L ==> CL_Semantics_BlockChainsOkG L k w rhop uf Idss Chs ==>
  L.Mem (CL_Semantics_blockFunVG L k w rhop uf Idss Chs)
    (CL_SetModel_piV L
      (CL_SetModel_tupleFamsSpace L k (CL_Semantics_blockUs k w uf)
        (CL_Semantics_ndMkTowerSet L (CL_Semantics_blockIdx L uf rhop Idss) 0 k))
      (\x. CL_SetModel_tupleFamsSpace L k (CL_Semantics_blockUs k w uf)
        (CL_Semantics_ndMkTowerSet L (CL_Semantics_blockIdx L uf rhop Idss) 0 k)))
Proof
  simp[CL_Semantics_tupleFamsSpace_eq, CL_Semantics_blockFunVG_mem]
QED

(* Lean: ConLeche.Semantics.blockBodyG_app  Semantics_Tower_BlockTower.lean:626 *)
Theorem CL_Semantics_blockBodyG_app:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(k:num) (w:num) (rhop:num -> 'V) (uf:num -> num) (Idss:num -> CL_Term_Term list) (Chs:num -> CL_Term_Term list list).
       CL_Semantics_BlockIdxOk L k uf rhop Idss ==>
       CL_Semantics_BlockChainsOkG L k w rhop uf Idss Chs ==>
       CL_SetTheory_app L
         (CL_SetTheory_app L (CL_SetModel_lfpTupleV L k (CL_Semantics_blockUs k w uf))
            (CL_Semantics_ndMkTowerSet L (CL_Semantics_blockIdx L uf rhop Idss) 0 k))
         (CL_Semantics_blockFunVG L k w rhop uf Idss Chs) =
         CL_Semantics_ndMkTowerSet L (CL_Semantics_blockFamG L k w rhop uf Idss Chs) 0 k)
Proof
  rpt strip_tac >>
  ‘L.Mem (CL_Semantics_ndMkTowerSet L (CL_Semantics_blockIdx L uf rhop Idss) 0 k)
    (CL_SetModel_tupleSortsSpace L k (CL_Semantics_blockUs k w uf))’ by
      simp[CL_Semantics_idxTup_mem] >>
  ‘L.Mem (CL_Semantics_blockFunVG L k w rhop uf Idss Chs)
    (CL_SetModel_piV L
      (CL_SetModel_tupleFamsSpace L k (CL_Semantics_blockUs k w uf)
        (CL_Semantics_ndMkTowerSet L (CL_Semantics_blockIdx L uf rhop Idss) 0 k))
      (\x. CL_SetModel_tupleFamsSpace L k (CL_Semantics_blockUs k w uf)
        (CL_Semantics_ndMkTowerSet L (CL_Semantics_blockIdx L uf rhop Idss) 0 k)))’ by
        simp[blockFunVG_mem_tuple] >>
  simp[CL_SetModel_lfpTupleV_app, CL_Semantics_blockUs_top] >>
  CONV_TAC (RAND_CONV (REWR_CONV (MATCH_MP CL_Semantics_ndMkTowerSet_zero
    (ASSUME “CL_SetTheory (L : 'V CL_SetTheory_ops)”)))) >>
  simp[CL_Semantics_blockFamG_def] >>
  AP_TERM_TAC >> simp[MAP_EQ_f, MEM_COUNT_LIST] >> rpt strip_tac >>
  irule CL_SetTheory_lfpTuple_congr >>
  simp[CL_Semantics_projS_idxTup, GSYM CL_Semantics_blockIdx_def] >>
  rpt strip_tac >> irule CL_Semantics_tupleOpV_blockFunVG >>
  simp[CL_SetTheory_InTupleSpace_def] >> rpt strip_tac >>
  fs[CL_SetTheory_InTupleSpace_def] >>
  metis_tac[CL_Semantics_projS_idxTup, CL_Semantics_blockIdx_def]
QED

(* Lean: ConLeche.Semantics.blockBodyG_interp  Semantics_Tower_BlockTower.lean:651 *)
Theorem CL_Semantics_blockBodyG_interp:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(k:num) (w:num) (rhop:num -> 'V) (uf:num -> num) (Idss:num -> CL_Term_Term list) (Chs:num -> CL_Term_Term list list).
       CL_Semantics_BlockIdxOk L k uf rhop Idss ==>
       CL_Semantics_BlockChainsOkG L k w rhop uf Idss Chs ==>
       CL_Semantics_interp L rhop (CL_Semantics_blockBodyG k w uf Idss Chs) =
         CL_Semantics_ndMkTowerSet L (CL_Semantics_blockFamG L k w rhop uf Idss Chs) 0 k)
Proof
  rpt strip_tac >>
  drule_all CL_Semantics_blockFunG_facts >> strip_tac >>
  simp[CL_Semantics_blockBodyG_def, CL_Term_Term_mkAppN_def,
    CL_Semantics_interp_app, CL_Semantics_interp_def, CL_SetModel_bval_def] >>
  ‘CL_Semantics_interp L rhop (CL_Semantics_idxTupAV k w uf Idss) =
    CL_Semantics_ndMkTowerSet L (CL_Semantics_blockIdx L uf rhop Idss) 0 k’ by
      metis_tac[CL_Semantics_idxTupAV_facts] >>
  simp[CL_Semantics_blockBodyG_app]
QED

Theorem blockFamG_mem[local]:
  CL_SetTheory L ==> m < k ==>
  L.Mem (CL_Semantics_blockFamG L k w rhop uf Idss Chs m)
    (CL_SetTheory_famSpace L w (CL_Semantics_idxSet L (uf m) rhop (Idss m)))
Proof
  rpt strip_tac >> simp[CL_Semantics_blockFamG_def, GSYM CL_Semantics_blockIdx_def] >>
  metis_tac[CL_SetTheory_lfpTuple_mem, CL_SetTheory_InTupleSpace_def]
QED

(* Lean: ConLeche.Semantics.blockFamG_tuple_mem  Semantics_Tower_BlockTower.lean:665 *)
Theorem CL_Semantics_blockFamG_tuple_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(k:num) (w:num) (rhop:num -> 'V) (uf:num -> num) (Idss:num -> CL_Term_Term list) (Chs:num -> CL_Term_Term list list).
       L.Mem (CL_Semantics_ndMkTowerSet L (CL_Semantics_blockFamG L k w rhop uf Idss Chs) 0 k)
         (CL_Semantics_famsSpaceB L k w rhop uf Idss))
Proof
  rpt strip_tac >> simp[CL_Semantics_famsSpaceB_def] >>
  irule CL_Semantics_ndMkTowerSet_mem >>
  simp[CL_Semantics_blockR_ne_zero] >>
  metis_tac[blockFamG_mem, CL_SetModel_famSpace_subset_lfpFamSpace, CL_SetTheory_Subset_def]
QED

(* Lean: ConLeche.Semantics.blockBodyG_wellDenoted  Semantics_Tower_BlockTower.lean:675 *)
Theorem CL_Semantics_blockBodyG_wellDenoted:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(k:num) (w:num) (rhop:num -> 'V) (uf:num -> num) (Idss:num -> CL_Term_Term list) (Chs:num -> CL_Term_Term list list).
       CL_Semantics_BlockIdxOk L k uf rhop Idss ==>
       CL_Semantics_BlockChainsOkG L k w rhop uf Idss Chs ==>
       CL_Semantics_WellDenoted L rhop (CL_Semantics_blockBodyG k w uf Idss Chs))
Proof
  rpt strip_tac >>
  drule_all CL_Semantics_blockFunG_facts >> strip_tac >>
  ‘CL_Semantics_interp L rhop (CL_Semantics_idxTupAV k w uf Idss) =
    CL_Semantics_ndMkTowerSet L (CL_Semantics_blockIdx L uf rhop Idss) 0 k /\
    CL_Semantics_WellDenoted L rhop (CL_Semantics_idxTupAV k w uf Idss)’ by
      metis_tac[CL_Semantics_idxTupAV_facts] >>
  ‘L.Mem (CL_Semantics_ndMkTowerSet L (CL_Semantics_blockIdx L uf rhop Idss) 0 k)
    (CL_SetModel_tupleSortsSpace L k (CL_Semantics_blockUs k w uf))’ by
      simp[CL_Semantics_idxTup_mem] >>
  simp[CL_Semantics_blockBodyG_def, CL_Term_Term_mkAppN_def,
    CL_Semantics_WellDenoted_app, CL_Semantics_WellDenoted_const,
    CL_Semantics_interp_def, CL_SetModel_bval_def] >>
  let
    val A = “CL_SetModel_tupleSortsSpace (L:'V CL_SetTheory_ops) k (CL_Semantics_blockUs k w uf)”
    val FF = “CL_SetModel_lfpTupleV (L:'V CL_SetTheory_ops) k (CL_Semantics_blockUs k w uf)”
    val Is = “CL_Semantics_ndMkTowerSet (L:'V CL_SetTheory_ops) (CL_Semantics_blockIdx L uf rhop Idss) 0 k”
    val C = “CL_SetModel_tupleFamsSpace (L:'V CL_SetTheory_ops) k (CL_Semantics_blockUs k w uf)”
    val B = ‘\Is. CL_SetModel_piV L (CL_SetModel_piV L (^C Is) (\x. ^C Is)) (\x. ^C Is)’
  in
    conj_tac
    >- (qspecl_then [‘L’, ‘^A’, ‘^FF’, ‘^Is’, B] mp_tac CL_SetModel_appliesTo_of_mem_piV >>
        simp[CL_SetModel_lfpTupleV_mem, CL_Semantics_IsTy_tupleSortsSpace]) >>
    qspecl_then [‘L’, ‘CL_SetModel_piV L (^C ^Is) (\x. ^C ^Is)’,
      ‘CL_SetTheory_app L ^FF ^Is’, ‘CL_Semantics_blockFunVG L k w rhop uf Idss Chs’,
      ‘\x. ^C ^Is’] mp_tac CL_SetModel_appliesTo_of_mem_piV >>
    simp[CL_SetModel_IsTy_piV, blockFunVG_mem_tuple] >>
    qspecl_then [‘L’, ‘^A’, ‘^FF’, ‘^Is’, B] mp_tac CL_SetModel_app_mem_piV >>
    simp[CL_SetModel_lfpTupleV_mem]
  end
QED

(* Lean: ConLeche.Semantics.BlockBaseG  Semantics_Tower_BlockTower.lean:712 *)
Definition CL_Semantics_BlockBaseG_def:
  (CL_Semantics_BlockBaseG : 'V CL_SetTheory_ops -> num -> num -> (num -> 'V) -> (num -> num) -> (num -> CL_Term_Term list) -> (num -> CL_Term_Term list list) -> num -> bool)
    (L:'V CL_SetTheory_ops)
    (k:num)
    (w:num)
    (rho:num -> 'V)
    (uf:num -> num)
    (Idss:num -> CL_Term_Term list)
    (Chs:num -> CL_Term_Term list list)
    (m:num) <=>
    CL_Semantics_BlockIdxOk L k uf (CL_Semantics_shiftE (LENGTH (Idss m)) 0 rho) Idss /\
    CL_Semantics_BlockChainsOkG L k w (CL_Semantics_shiftE (LENGTH (Idss m)) 0 rho) uf Idss Chs /\
    CL_Semantics_SpineFit L (CL_Semantics_shiftE (LENGTH (Idss m)) 0 rho) (Idss m)
      (CL_Semantics_frameIdx (LENGTH (Idss m)) rho)
End

(* Lean: ConLeche.Semantics.ParamsOkG  Semantics_Tower_BlockTower.lean:723 *)
Definition CL_Semantics_ParamsOkG_def:
  ((CL_Semantics_ParamsOkG : 'V CL_SetTheory_ops -> num -> num -> (num -> 'V) -> (num -> num) -> (num -> CL_Term_Term list) -> (num -> CL_Term_Term list list) -> num -> CL_Term_Term list -> bool)
     (L:'V CL_SetTheory_ops)
     (k:num)
     (w:num)
     (rho:num -> 'V)
     (uf:num -> num)
     (Idss:num -> CL_Term_Term list)
     (Chs:num -> CL_Term_Term list list)
     (m:num)
     [] <=>
     CL_Semantics_BlockBaseG L k w rho uf Idss Chs m) /\
  ((CL_Semantics_ParamsOkG : 'V CL_SetTheory_ops -> num -> num -> (num -> 'V) -> (num -> num) -> (num -> CL_Term_Term list) -> (num -> CL_Term_Term list list) -> num -> CL_Term_Term list -> bool)
     (L:'V CL_SetTheory_ops)
     (k:num)
     (w:num)
     (rho:num -> 'V)
     (uf:num -> num)
     (Idss:num -> CL_Term_Term list)
     (Chs:num -> CL_Term_Term list list)
     (m:num)
     ((d:CL_Term_Term) :: (pps:CL_Term_Term list)) <=>
     CL_Semantics_WellDenoted L rho d /\
     CL_SetTheory_IsTy L (CL_Semantics_interp L rho d) /\
     (!(a:'V).
        L.Mem a (CL_Semantics_interp L rho d) ==>
        CL_Semantics_ParamsOkG L k w (CL_Semantics_cons a rho) uf Idss Chs m pps))
End

Theorem idxSet_mem_univ[local]:
  CL_SetTheory L ==> CL_Semantics_IdxOk L u rho Ids ==>
  L.Mem (CL_Semantics_idxSet L u rho Ids) (CL_SetTheory_univ L u)
Proof
  metis_tac[CL_Semantics_idxTyAV_facts]
QED

Theorem projNV_wellDenoted_famsSpaceB[local]:
  !(L:'V CL_SetTheory_ops) k w uf Idss rhop m e rho. CL_SetTheory L ==>
  CL_Semantics_BlockIdxOk L k uf rhop Idss ==> m < k ==>
  CL_Semantics_WellDenoted L rho e ==>
  L.Mem (CL_Semantics_interp L rho e) (CL_Semantics_famsSpaceB L k w rhop uf Idss) ==>
  CL_Semantics_WellDenoted L rho (CL_Verify_projNV m e)
Proof
  rpt strip_tac >>
  qspec_then ‘CL_Semantics_blockR k w uf’ mp_tac
    (MATCH_MP CL_Semantics_projNV_wellDenoted_ndTower (ASSUME “CL_SetTheory (L:'V CL_SetTheory_ops)”)) >>
  simp[CL_Semantics_blockR_ne_zero] >>
  disch_then (qspecl_then [‘\c. CL_SetModel_lfpFamSpace L w (CL_Semantics_idxSet L (uf c) rhop (Idss c))’,
    ‘m’, ‘k’, ‘0’, ‘e’, ‘rho’] mp_tac) >>
  fs[CL_Semantics_famsSpaceB_def, CL_Semantics_BlockIdxOk_def] >>
  metis_tac[CL_Semantics_famSpace_mem_blockR, idxSet_mem_univ]
QED

(* Lean: ConLeche.Semantics.blockLeafBodyG_facts  Semantics_Tower_BlockTower.lean:738 *)
Theorem CL_Semantics_blockLeafBodyG_facts:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(k:num) (w:num) (uf:num -> num) (Idss:num -> CL_Term_Term list) (Chs:num -> CL_Term_Term list list) (rho:num -> 'V) (m:num).
       m < k ==>
       CL_Semantics_BlockBaseG L k w rho uf Idss Chs m ==>
       CL_Semantics_interp L rho
         (CL_Term_Term_app
            (CL_Verify_projNV m
               (CL_Term_Term_liftN (LENGTH (Idss m)) (CL_Semantics_blockBodyG k w uf Idss Chs) 0))
            (CL_Semantics_mkTowerGo (uf m) (Idss m))) =
         CL_SetTheory_app L
           (CL_Semantics_blockFamG L k w (CL_Semantics_shiftE (LENGTH (Idss m)) 0 rho) uf Idss Chs m)
           (CL_Semantics_tupW L (uf m) (CL_Semantics_frameIdx (LENGTH (Idss m)) rho)) /\
       L.Mem
         (CL_Semantics_interp L rho
            (CL_Term_Term_app
               (CL_Verify_projNV m
                  (CL_Term_Term_liftN (LENGTH (Idss m)) (CL_Semantics_blockBodyG k w uf Idss Chs) 0))
               (CL_Semantics_mkTowerGo (uf m) (Idss m))))
         (CL_SetTheory_univ L w) /\
       CL_Semantics_WellDenoted L rho
         (CL_Term_Term_app
            (CL_Verify_projNV m
               (CL_Term_Term_liftN (LENGTH (Idss m)) (CL_Semantics_blockBodyG k w uf Idss Chs) 0))
            (CL_Semantics_mkTowerGo (uf m) (Idss m))))
Proof
  rpt gen_tac >> disch_tac >> rpt gen_tac >> disch_tac >>
  rewrite_tac[CL_Semantics_BlockBaseG_def] >> strip_tac >>
  qabbrev_tac ‘rhop = CL_Semantics_shiftE (LENGTH (Idss m)) 0 rho’ >>
  qabbrev_tac ‘bs = CL_Semantics_frameIdx (LENGTH (Idss m)) rho’ >>
  qabbrev_tac ‘e = CL_Term_Term_liftN (LENGTH (Idss m)) (CL_Semantics_blockBodyG k w uf Idss Chs) 0’ >>
  ‘CL_Semantics_consList bs rhop = rho’ by
    simp[Abbr‘bs’, Abbr‘rhop’, CL_Semantics_consList_frameIdx] >>
  ‘CL_Semantics_interp L rho e = CL_Semantics_ndMkTowerSet L (CL_Semantics_blockFamG L k w rhop uf Idss Chs) 0 k’ by
    (simp[Abbr‘e’, CL_Semantics_interp_liftN] >>
     metis_tac[CL_Semantics_blockBodyG_interp]) >>
  ‘CL_Semantics_WellDenoted L rho e’ by
    (simp[Abbr‘e’, CL_Semantics_WellDenoted_liftN] >>
     metis_tac[CL_Semantics_blockBodyG_wellDenoted]) >>
  ‘CL_Semantics_WellDenoted L rho (CL_Verify_projNV m e)’ by
    metis_tac[projNV_wellDenoted_famsSpaceB, CL_Semantics_blockFamG_tuple_mem] >>
  ‘CL_Semantics_IdxOk L (uf m) rhop (Idss m)’ by
    fs[CL_Semantics_BlockIdxOk_def] >>
  ‘CL_Semantics_interp L rho (CL_Semantics_mkTowerGo (uf m) (Idss m)) = CL_Semantics_tupW L (uf m) bs’ by
    (qspecl_then [‘uf m’, ‘Idss m’, ‘rhop’, ‘bs’] mp_tac
       (MATCH_MP CL_Semantics_mkTowerGo_interp (ASSUME “CL_SetTheory (L:'V CL_SetTheory_ops)”)) >>
     fs[CL_Semantics_IdxOk_def, CL_Semantics_tupW_def]) >>
  ‘CL_Semantics_WellDenoted L rho (CL_Semantics_mkTowerGo (uf m) (Idss m))’ by
    (qspecl_then [‘uf m’, ‘Idss m’, ‘rhop’, ‘bs’] mp_tac
       (MATCH_MP CL_Semantics_mkTowerGo_wellDenoted (ASSUME “CL_SetTheory (L:'V CL_SetTheory_ops)”)) >>
     fs[CL_Semantics_IdxOk_def]) >>
  ‘L.Mem (CL_Semantics_tupW L (uf m) bs) (CL_Semantics_idxSet L (uf m) rhop (Idss m))’ by
    metis_tac[CL_Semantics_tupW_mem] >>
  ‘L.Mem (CL_Semantics_blockFamG L k w rhop uf Idss Chs m)
    (CL_SetTheory_famSpace L w (CL_Semantics_idxSet L (uf m) rhop (Idss m)))’ by
    metis_tac[blockFamG_mem] >>
  simp[CL_Semantics_interp_app, CL_Semantics_WellDenoted_app, CL_Semantics_projNV_interp,
    CL_Semantics_projS_ndMkTowerSet] >>
  conj_tac >- metis_tac[CL_SetTheory_famSpace_app_univ] >>
  qspecl_then [‘L’, ‘w + 1’, ‘CL_Semantics_idxSet L (uf m) rhop (Idss m)’,
    ‘CL_Semantics_blockFamG L k w rhop uf Idss Chs m’,
    ‘CL_Semantics_tupW L (uf m) bs’, ‘\x. CL_SetTheory_univ L w’] mp_tac
    CL_SetModel_appliesTo_of_mem_piR >>
  simp[] >>
  metis_tac[idxSet_mem_univ, CL_SetTheory_IsTy_of_mem_univ, CL_SetModel_lfpFamSpace_eq_pos,
    CL_SetModel_famSpace_subset_lfpFamSpace, CL_SetTheory_Subset_def]
QED

(* Lean: ConLeche.Semantics.blockTyG_mem  Semantics_Tower_BlockTower.lean:801 *)
Theorem CL_Semantics_blockTyG_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(k:num) (w:num) (uf:num -> num) (Idss:num -> CL_Term_Term list) (Chs:num -> CL_Term_Term list list) (m:num).
       m < k ==>
       (!(pps:CL_Term_Term list) (rho:num -> 'V).
          CL_Semantics_ParamsOkG L k w rho uf Idss Chs m pps ==>
          L.Mem (CL_Semantics_interp L rho (CL_Semantics_blockTyG k w uf Idss Chs pps m))
            (CL_Semantics_interp L rho (CL_Semantics_mkPisAV pps (CL_Term_Term_sort w)))))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  Induct_on ‘pps’ >>
  fs[CL_Semantics_ParamsOkG_def, CL_Semantics_blockTyG_def,
    CL_Semantics_mkLamsAV_def, CL_Semantics_mkPisAV_def,
    CL_Semantics_interp_sort, CL_Semantics_interp_pi, CL_Semantics_interp_lam]
  >- metis_tac[CL_Semantics_blockLeafBodyG_facts] >>
  rpt strip_tac >> irule CL_SetModel_lamV_mem >>
  simp[CL_Semantics_IsTy_mkPisAV_sort] >> metis_tac[]
QED

(* Lean: ConLeche.Semantics.blockTyG_wellDenoted  Semantics_Tower_BlockTower.lean:816 *)
Theorem CL_Semantics_blockTyG_wellDenoted:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(k:num) (w:num) (uf:num -> num) (Idss:num -> CL_Term_Term list) (Chs:num -> CL_Term_Term list list) (m:num).
       m < k ==>
       (!(pps:CL_Term_Term list) (rho:num -> 'V).
          CL_Semantics_ParamsOkG L k w rho uf Idss Chs m pps ==>
          CL_Semantics_WellDenoted L rho (CL_Semantics_blockTyG k w uf Idss Chs pps m)))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  Induct_on ‘pps’ >>
  fs[CL_Semantics_ParamsOkG_def, CL_Semantics_blockTyG_def,
    CL_Semantics_mkLamsAV_def, CL_Semantics_WellDenoted_lam] >>
  metis_tac[CL_Semantics_blockLeafBodyG_facts]
QED

(* Lean: ConLeche.Semantics.blockTyG_fold  Semantics_Tower_BlockTower.lean:827 *)
Theorem CL_Semantics_blockTyG_fold:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(k:num) (w:num) (uf:num -> num) (Idss:num -> CL_Term_Term list) (Chs:num -> CL_Term_Term list list) (m:num).
       m < k ==>
       (!(pps:CL_Term_Term list) (rho:num -> 'V) (ass:'V list).
          CL_Semantics_SpineFit L rho pps ass ==>
          CL_Semantics_BlockBaseG L k w (CL_Semantics_consList ass rho) uf Idss Chs m ==>
          FOLDL (CL_SetTheory_app L)
            (CL_Semantics_interp L rho (CL_Semantics_blockTyG k w uf Idss Chs pps m))
            ass =
            CL_SetTheory_app L
              (CL_Semantics_blockFamG L k w
                 (CL_Semantics_shiftE (LENGTH (Idss m)) 0 (CL_Semantics_consList ass rho))
                 uf
                 Idss
                 Chs
                 m)
              (CL_Semantics_tupW L (uf m)
                 (CL_Semantics_frameIdx (LENGTH (Idss m)) (CL_Semantics_consList ass rho)))))
Proof
  rpt strip_tac >>
  simp[CL_Semantics_blockTyG_def, CL_Semantics_mkLamsAV_fold] >>
  metis_tac[CL_Semantics_blockLeafBodyG_facts]
QED

(* Lean: ConLeche.Semantics.projS_mem_famsSpaceB  Semantics_Tower_BlockTower.lean:860 *)
Theorem CL_Semantics_projS_mem_famsSpaceB:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(k:num) (w:num) (rhop:num -> 'V) (uf:num -> num) (Idss:num -> CL_Term_Term list) (c:num).
       c < k ==>
       (!(Y:'V).
          L.Mem Y (CL_Semantics_famsSpaceB L k w rhop uf Idss) ==>
          L.Mem (CL_SetTheory_Tower_projS L c Y)
            (CL_SetModel_lfpFamSpace L w (CL_Semantics_idxSet L (uf c) rhop (Idss c)))))
Proof
  rpt strip_tac >> fs[CL_Semantics_famsSpaceB_def] >>
  drule_then (qspec_then ‘CL_Semantics_blockR k w uf’ mp_tac)
    CL_SetModel_projS_mem_ndTowerSet >>
  simp[CL_Semantics_blockR_ne_zero] >>
  disch_then (qspecl_then [‘\m. CL_SetModel_lfpFamSpace L w (CL_Semantics_idxSet L (uf m) rhop (Idss m))’,
    ‘k’, ‘0’, ‘Y’] mp_tac) >> simp[]
QED

(* Lean: ConLeche.Semantics.ndMkTowerSet_mem_famsSpaceB  Semantics_Tower_BlockTower.lean:879 *)
Theorem CL_Semantics_ndMkTowerSet_mem_famsSpaceB:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(k:num) (w:num) (rhop:num -> 'V) (uf:num -> num) (Idss:num -> CL_Term_Term list) (Xs:num -> 'V).
       CL_SetTheory_InTupleSpace L w k (CL_Semantics_blockIdx L uf rhop Idss) Xs ==>
       L.Mem (CL_Semantics_ndMkTowerSet L Xs 0 k) (CL_Semantics_famsSpaceB L k w rhop uf Idss))
Proof
  rpt strip_tac >> simp[CL_Semantics_famsSpaceB_def] >>
  irule CL_Semantics_ndMkTowerSet_mem >>
  simp[CL_Semantics_blockR_ne_zero] >>
  fs[CL_SetTheory_InTupleSpace_def, CL_Semantics_blockIdx_def] >>
  metis_tac[CL_SetModel_famSpace_subset_lfpFamSpace, CL_SetTheory_Subset_def]
QED
