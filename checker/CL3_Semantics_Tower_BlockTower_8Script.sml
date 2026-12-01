Theory CL3_Semantics_Tower_BlockTower_8
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Semantics_Interp CLT_SetTheory_Derive_Univ CLT_Semantics_WellDenoted CLT_SetTheory_Core
  CLT_SetModel_Value CL_Semantics_Interp_1 CL_SetTheory_Derive_Univ_1 CLT_SetTheory_Derive_TypeU
  CLT_SetModel_TupleTower CLT_SetModel_Ops CLT_SetTheory_Derive_LfpFam CL_Semantics_WellDenoted_1
  CLT_Term_Subst CL_Semantics_Kit_1 CL_SetTheory_Derive_TypeU_1 CL_SetModel_Ops_2 CLT_SetTheory_Derive_Empty
  CLT_Term_Const CLT_SetTheory_Derive_Pt CL_SetTheory_Derive_Pt_2 CLT_SetTheory_Derive_Graphs
  CLT_SetTheory_Derive_LfpTuple CL_SetModel_Ops_1 CL3_Semantics_Tower_FixTower_1 CL3_Semantics_Tower_FixTower_2
  CL3_Semantics_Tower_FixTower_3 CL3_Semantics_Tower_FixTower_4 CL3_Semantics_Tower_FixTower_5
  CL3_Semantics_Tower_FixTower_6 CL3_Semantics_Tower_FixTower_7 CL3_Semantics_Tower_FixTower_8
  CL3_Semantics_Tower_FixTower_9 CL3_Semantics_Tower_FixTower_10 CL3_Semantics_BasisOk_1
  CL3_Semantics_BasisOk_2 CL3_Semantics_BasisOk_3 CL3_SetModel_Value_1 CL3_SetModel_Value_2
  CL3_SetModel_Value_3 CL3_SetModel_Value_4 CL3_Semantics_Tower_SumTower_1 CL3_Semantics_Tower_SumTower_2
  CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4 CL3_Semantics_Tower_SumTower_5
  CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7 CL3_Semantics_Tower_SumTower_8
  CL3_Semantics_Tower_SumTower_9 CL3_Semantics_Tower_SumTower_10 CL3_Semantics_Tower_SumTower_11
  CL3_Semantics_Tower_SumTower_12 CL3_Semantics_Tower_SumTower_13 CL3_Semantics_Tower_SumTower_14
  CL3_Semantics_Tower_SumTower_15 CL3_Semantics_Tower_SumTower_16 CL3_Semantics_Tower_SumTower_17
  CL3_Semantics_Tower_SumTower_18 CL3_Semantics_Tower_SumTower_19 CL3_Semantics_Tower_SumTower_20
  CL3_Semantics_Tower_SumTower_21 CL3_Semantics_Tower_SumTower_22 CL3_Semantics_Tower_SumTower_23
  CL3_Semantics_Tower_SumTower_24 CL3_SetModel_TaggedSum_1 CL3_SetModel_Ops_1 CL3_SetModel_Ops_2
  CL3_SetTheory_Derive_Univ_1 CL3_Semantics_Tower_BlockTower_1 CL3_Semantics_Tower_BlockTower_2
  CL3_Semantics_Tower_BlockTower_3 CL3_Semantics_Tower_BlockTower_4 CL3_Semantics_Tower_BlockTower_5
  CL3_Semantics_Tower_BlockTower_6 CL3_Semantics_Tower_BlockTower_7
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

fun set_thm th f =
  first_assum (fn h => f (MATCH_MP (Q.SPEC `L` th) h));

(* Lean: ConLeche.Semantics.idxTupAV_facts  Semantics_Tower_BlockTower.lean:415 *)
Theorem CL_Semantics_idxTupAV_facts:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(k:num) (w:num) (rhop:num -> 'V) (uf:num -> num) (Idss:num -> CL_Term_Term list).
       CL_Semantics_BlockIdxOk L k uf rhop Idss ==>
       CL_Semantics_interp L rhop (CL_Semantics_idxTupAV k w uf Idss) =
         CL_Semantics_ndMkTowerSet L (CL_Semantics_blockIdx L uf rhop Idss) 0 k /\
       CL_Semantics_WellDenoted L rhop (CL_Semantics_idxTupAV k w uf Idss))
Proof
  rpt gen_tac >> DISCH_TAC >> rpt gen_tac >>
  simp [CL_Semantics_idxTupAV_def, CL_Semantics_BlockIdxOk_def] >> strip_tac >>
  set_thm CL_Semantics_ndMkTowerAV_facts (qspec_then `CL_Semantics_blockS k w uf` mp_tac) >>
  simp [CL_Semantics_blockS_ne_zero] >>
  disch_then (qspecl_then [`\m. CL_Term_Term_sort (uf m)`,
    `\m. CL_Semantics_idxTyAV (uf m) (Idss m)`, `\m. CL_SetTheory_univ L (uf m)`,
    `CL_Semantics_blockIdx L uf rhop Idss`, `rhop`, `k`, `0`] mp_tac) >>
  simp [CL_Semantics_interp_sort, CL_Semantics_WellDenoted_sort,
        CL_Semantics_blockIdx_def, CL_Semantics_univ_uf_mem_blockS] >>
  rpt (impl_tac >- (rpt strip_tac >> metis_tac [CL_Semantics_idxTyAV_facts])) >> simp []
QED

(* Lean: ConLeche.Semantics.famsTyBAV_facts  Semantics_Tower_BlockTower.lean:426 *)
Theorem CL_Semantics_famsTyBAV_facts:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(k:num) (w:num) (rhop:num -> 'V) (uf:num -> num) (Idss:num -> CL_Term_Term list).
       CL_Semantics_BlockIdxOk L k uf rhop Idss ==>
       CL_Semantics_interp L rhop (CL_Semantics_famsTyBAV k w uf Idss) =
         CL_Semantics_famsSpaceB L k w rhop uf Idss /\
       CL_Semantics_WellDenoted L rhop (CL_Semantics_famsTyBAV k w uf Idss))
Proof
  rpt gen_tac >> DISCH_TAC >> rpt gen_tac >>
  simp [CL_Semantics_famsTyBAV_def, CL_Semantics_famsSpaceB_def,
        CL_Semantics_BlockIdxOk_def] >> strip_tac >>
  `!m. m < k ==> L.Mem (CL_SetModel_lfpFamSpace L w (CL_Semantics_idxSet L (uf m) rhop (Idss m))) (CL_SetTheory_univ L (CL_Semantics_blockR k w uf))` by
    metis_tac [CL_Semantics_famSpace_mem_blockR, CL_Semantics_idxTyAV_facts] >>
  conj_tac
  >- (set_thm CL_Semantics_ndTowerAV_interp (qspecl_then
    [`CL_Semantics_blockR k w uf`, `\m. CL_SetModel_lfpFamSpace L w (CL_Semantics_idxSet L (uf m) rhop (Idss m))`,
     `\m. CL_Semantics_famTyAV (uf m) w (Idss m)`, `rhop`, `k`, `0`, `0`, `rhop`] mp_tac) >>
     simp [CL_Semantics_shiftE_zero_zero] >> rpt (impl_tac >- (rpt strip_tac >> metis_tac [CL_Semantics_famTyAV_facts])) >> simp [])
  >- (set_thm CL_Semantics_ndTowerAV_wellDenoted (qspecl_then
    [`CL_Semantics_blockR k w uf`, `\m. CL_SetModel_lfpFamSpace L w (CL_Semantics_idxSet L (uf m) rhop (Idss m))`,
     `\m. CL_Semantics_famTyAV (uf m) w (Idss m)`, `rhop`, `k`, `0`, `0`, `rhop`] mp_tac) >>
     simp [CL_Semantics_shiftE_zero_zero] >> rpt (impl_tac >- (rpt strip_tac >> metis_tac [CL_Semantics_famTyAV_facts])) >> simp [])
QED

(* Lean: ConLeche.Semantics.IsTy_famsSpaceB  Semantics_Tower_BlockTower.lean:438 *)
Theorem CL_Semantics_IsTy_famsSpaceB:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(k:num) (w:num) (rhop:num -> 'V) (uf:num -> num) (Idss:num -> CL_Term_Term list).
       CL_Semantics_BlockIdxOk L k uf rhop Idss ==>
       CL_SetTheory_IsTy L (CL_Semantics_famsSpaceB L k w rhop uf Idss))
Proof
  rpt strip_tac >>
  `!m. m < k ==> L.Mem (CL_SetModel_lfpFamSpace L w (CL_Semantics_idxSet L (uf m) rhop (Idss m))) (CL_SetTheory_univ L (CL_Semantics_blockR k w uf))` by
    metis_tac [CL_Semantics_BlockIdxOk_def, CL_Semantics_idxTyAV_facts, CL_Semantics_famSpace_mem_blockR] >>
  `L.Mem (CL_Semantics_famsSpaceB L k w rhop uf Idss) (CL_SetTheory_univ L (CL_Semantics_blockR k w uf))` by
    (simp [CL_Semantics_famsSpaceB_def] >> irule CL_SetModel_ndTowerSet_mem_univ >> simp []) >>
  metis_tac [CL_SetTheory_IsTy_of_mem_univ]
QED

(* Lean: ConLeche.Semantics.projS_idxTup  Semantics_Tower_BlockTower.lean:444 *)
Theorem CL_Semantics_projS_idxTup:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(k:num) (rhop:num -> 'V) (uf:num -> num) (Idss:num -> CL_Term_Term list) (m:num).
       m < k ==>
       CL_SetTheory_Tower_projS L m (CL_Semantics_ndMkTowerSet L (CL_Semantics_blockIdx L uf rhop Idss) 0 k) =
         CL_Semantics_idxSet L (uf m) rhop (Idss m))
Proof
  rpt strip_tac >>
  drule CL_Semantics_projS_ndMkTowerSet >>
  disch_then (qspecl_then [`CL_Semantics_blockIdx L uf rhop Idss`, `k`, `0`, `m`] mp_tac) >>
  simp [CL_Semantics_blockIdx_def]
QED

(* Lean: ConLeche.Semantics.blockFunVG  Semantics_Tower_BlockTower.lean:454 *)
Definition CL_Semantics_blockFunVG_def:
  (CL_Semantics_blockFunVG : 'V CL_SetTheory_ops -> num -> num -> (num -> 'V) -> (num -> num) -> (num -> CL_Term_Term list) -> (num -> CL_Term_Term list list) -> 'V)
    (L:'V CL_SetTheory_ops)
    (k:num)
    (w:num)
    (rhop:num -> 'V)
    (uf:num -> num)
    (Idss:num -> CL_Term_Term list)
    (Chs:num -> CL_Term_Term list list) =
    CL_SetModel_lamR L (CL_Semantics_blockR k w uf) (CL_Semantics_famsSpaceB L k w rhop uf Idss)
      (\(Y:'V).
         CL_Semantics_ndMkTowerSet L
           (\(m:num).
              CL_SetTheory_famOf L (CL_Semantics_blockStepG L w rhop Chs m Y)
                (CL_Semantics_idxSet L (uf m) rhop (Idss m)))
           0
           k)
End

(* Lean: ConLeche.Semantics.blockStepG_univ  Semantics_Tower_BlockTower.lean:467 *)
Theorem CL_Semantics_blockStepG_univ:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(k:num) (w:num) (rhop:num -> 'V) (uf:num -> num) (Idss:num -> CL_Term_Term list) (Chs:num -> CL_Term_Term list list).
       CL_Semantics_BlockChainsOkG L k w rhop uf Idss Chs ==>
       (!(Y:'V).
          L.Mem Y (CL_Semantics_famsSpaceB L k w rhop uf Idss) ==>
          (!(m:num).
             m < k ==>
             (!(t:'V).
                L.Mem t (CL_Semantics_idxSet L (uf m) rhop (Idss m)) ==>
                L.Mem (CL_Semantics_blockStepG L w rhop Chs m Y t) (CL_SetTheory_univ L w)))))
Proof
  rw [CL_Semantics_BlockChainsOkG_def, CL_Semantics_blockStepG_def] >>
  irule CL_Semantics_sumSet_univ_of_okB >> simp [] >> first_x_assum irule >> simp []
QED

(* Lean: ConLeche.Semantics.blockStepG_strictU  Semantics_Tower_BlockTower.lean:473 *)
Theorem CL_Semantics_blockStepG_strictU:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(k:num) (w:num) (rhop:num -> 'V) (uf:num -> num) (Idss:num -> CL_Term_Term list) (Chs:num -> CL_Term_Term list list).
       CL_Semantics_BlockChainsOkG L k w rhop uf Idss Chs ==>
       (!(Y:'V).
          L.Mem Y (CL_Semantics_famsSpaceB L k w rhop uf Idss) ==>
          (!(m:num).
             m < k ==>
             (!(t:'V).
                L.Mem t (CL_Semantics_idxSet L (uf m) rhop (Idss m)) ==>
                L.Mem (CL_Semantics_blockStepG L w rhop Chs m Y t) (CL_SetTheory_strictU L w)))))
Proof
  rw [CL_Semantics_BlockChainsOkG_def, CL_Semantics_blockStepG_def] >>
  irule CL_Semantics_sumSet_strictU_of_okB >> simp [] >> first_x_assum irule >> simp []
QED

(* Lean: ConLeche.Semantics.blockArmG_mem  Semantics_Tower_BlockTower.lean:480 *)
Theorem CL_Semantics_blockArmG_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(k:num) (w:num) (rhop:num -> 'V) (uf:num -> num) (Idss:num -> CL_Term_Term list) (Chs:num -> CL_Term_Term list list).
       CL_Semantics_BlockChainsOkG L k w rhop uf Idss Chs ==>
       (!(Y:'V).
          L.Mem Y (CL_Semantics_famsSpaceB L k w rhop uf Idss) ==>
          (!(m:num).
             m < k ==>
             L.Mem
               (CL_SetTheory_famOf L (CL_Semantics_blockStepG L w rhop Chs m Y)
                  (CL_Semantics_idxSet L (uf m) rhop (Idss m)))
               (CL_SetModel_lfpFamSpace L w (CL_Semantics_idxSet L (uf m) rhop (Idss m))))))
Proof
  rpt strip_tac >> irule CL_SetModel_famOf_mem_lfpFamSpace >>
  simp [] >> rpt strip_tac >> metis_tac [CL_Semantics_blockStepG_univ]
QED

Theorem block8_shift_one:
  !Y (rhop:num -> 'V).
    CL_Semantics_shiftE 1 0 (CL_Semantics_cons Y rhop) = rhop
Proof
  rpt gen_tac >>
  qspecl_then [`Y`, `0`, `rhop`] mp_tac CL_Semantics_shiftE_succ_cons >>
  simp [CL_Semantics_shiftE_zero_zero]
QED

(* Lean: ConLeche.Semantics.idxTyAV_lift1B  Semantics_Tower_BlockTower.lean:487 *)
Theorem CL_Semantics_idxTyAV_lift1B:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(rhop:num -> 'V) (uf:num -> num) (Idss:num -> CL_Term_Term list) (m:num).
       CL_Semantics_IdxOk L (uf m) rhop (Idss m) ==>
       (!(Y:'V).
          CL_Semantics_interp L (CL_Semantics_cons Y rhop)
            (CL_Term_Term_liftN 1 (CL_Semantics_idxTyAV (uf m) (Idss m)) 0) =
            CL_Semantics_idxSet L (uf m) rhop (Idss m) /\
          CL_Semantics_WellDenoted L (CL_Semantics_cons Y rhop)
            (CL_Term_Term_liftN 1 (CL_Semantics_idxTyAV (uf m) (Idss m)) 0)))
Proof
  rpt strip_tac >>
  simp [CL_Semantics_interp_liftN, CL_Semantics_WellDenoted_liftN,
        block8_shift_one] >>
  metis_tac [CL_Semantics_idxTyAV_facts]
QED

(* Lean: ConLeche.Semantics.blockArmG_facts  Semantics_Tower_BlockTower.lean:494 *)
Theorem CL_Semantics_blockArmG_facts:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(k:num) (w:num) (rhop:num -> 'V) (uf:num -> num) (Idss:num -> CL_Term_Term list) (Chs:num -> CL_Term_Term list list).
       CL_Semantics_BlockIdxOk L k uf rhop Idss ==>
       CL_Semantics_BlockChainsOkG L k w rhop uf Idss Chs ==>
       (!(Y:'V).
          L.Mem Y (CL_Semantics_famsSpaceB L k w rhop uf Idss) ==>
          (!(m:num).
             m < k ==>
             CL_Semantics_interp L (CL_Semantics_cons Y rhop) (CL_Semantics_blockArmG w uf Idss Chs m) =
               CL_SetTheory_famOf L (CL_Semantics_blockStepG L w rhop Chs m Y)
                 (CL_Semantics_idxSet L (uf m) rhop (Idss m)) /\
             CL_Semantics_WellDenoted L (CL_Semantics_cons Y rhop) (CL_Semantics_blockArmG w uf Idss Chs m))))
Proof
  rpt gen_tac >> DISCH_TAC >> rpt gen_tac >>
  simp [CL_Semantics_BlockIdxOk_def, CL_Semantics_BlockChainsOkG_def] >>
  rpt (gen_tac ORELSE DISCH_TAC) >>
  `CL_Semantics_IdxOk L (uf m) rhop (Idss m)` by metis_tac [] >>
  set_thm CL_Semantics_idxTyAV_lift1B (qspecl_then [`rhop`, `uf`, `Idss`, `m`] mp_tac) >>
  simp [] >> disch_then (qspec_then `Y` strip_assume_tac) >>
  `CL_SetTheory_IsTy L (CL_Semantics_idxSet L (uf m) rhop (Idss m))` by
    metis_tac [CL_Semantics_idxTyAV_facts, CL_SetTheory_IsTy_of_mem_univ] >>
  `!t. L.Mem t (CL_Semantics_idxSet L (uf m) rhop (Idss m)) ==>
    CL_Semantics_SumFieldsOkB L w (CL_Semantics_cons t (CL_Semantics_cons Y rhop)) (Chs m)` by metis_tac [] >>
  simp [CL_Semantics_blockArmG_def, CL_Semantics_interp_lam,
    CL_Semantics_WellDenoted_lam, CL_Semantics_sumBodyAV_wellDenoted] >>
  irule EQ_TRANS >>
  qexists_tac `CL_SetModel_lamV L (CL_Semantics_idxSet L (uf m) rhop (Idss m)) (CL_Semantics_blockStepG L w rhop Chs m Y)` >>
  conj_tac
  >- (irule CL_SetModel_lamV_congr >> simp [CL_Semantics_blockStepG_def] >>
      metis_tac [CL_Semantics_sumBodyAV_interp])
  >- (irule CL_SetModel_lamV_eq_famOf >> simp [] >> gen_tac >> DISCH_TAC >>
      irule CL_SetTheory_IsTy_ne_pt >> simp [] >>
      set_thm CL_Semantics_blockStepG_univ (qspecl_then [`k`, `w`, `rhop`, `uf`, `Idss`, `Chs`] mp_tac) >>
      simp [CL_Semantics_BlockChainsOkG_def] >>
      metis_tac [CL_SetTheory_IsTy_of_mem_univ])
QED

Theorem block8_fams_inhabited:
  !L k w rhop uf Idss.
    CL_SetTheory L ==>
    ?Y. L.Mem Y (CL_Semantics_famsSpaceB L k w rhop uf Idss)
Proof
  rpt strip_tac >>
  qexists_tac `CL_Semantics_ndMkTowerSet L
    (\m. CL_SetTheory_famOf L (\x. CL_SetTheory_empty L) (CL_Semantics_idxSet L (uf m) rhop (Idss m))) 0 k` >>
  simp [CL_Semantics_famsSpaceB_def] >>
  irule CL_Semantics_ndMkTowerSet_mem >>
  simp [CL_Semantics_blockR_ne_zero, CL_SetModel_famOf_mem_lfpFamSpace, CL_SetTheory_empty_mem_univ]
QED

Theorem block8_fams_strict:
  !L k w rhop uf Idss.
    CL_SetTheory L ==> CL_SetTheory_Strict L (CL_Semantics_famsSpaceB L k w rhop uf Idss)
Proof
  rpt strip_tac >>
  set_thm CL_SetModel_Fib_ndTowerSet (qspecl_then [`CL_Semantics_blockR k w uf`,
    `\m. CL_SetModel_lfpFamSpace L w (CL_Semantics_idxSet L (uf m) rhop (Idss m))`, `0`, `k`] mp_tac) >>
  simp [CL_Semantics_blockR_ne_zero, CL_SetTheory_Fib_false, CL_Semantics_famsSpaceB_def]
QED

Theorem block8_body_mem:
  !L k w rhop uf Idss Chs Y.
    CL_SetTheory L ==> CL_Semantics_BlockChainsOkG L k w rhop uf Idss Chs ==>
    L.Mem Y (CL_Semantics_famsSpaceB L k w rhop uf Idss) ==>
    L.Mem (CL_Semantics_ndMkTowerSet L
      (\m. CL_SetTheory_famOf L (CL_Semantics_blockStepG L w rhop Chs m Y)
        (CL_Semantics_idxSet L (uf m) rhop (Idss m))) 0 k)
      (CL_Semantics_famsSpaceB L k w rhop uf Idss)
Proof
  rpt strip_tac >> simp [CL_Semantics_famsSpaceB_def] >>
  irule CL_Semantics_ndMkTowerSet_mem >> simp [CL_Semantics_blockR_ne_zero] >>
  rpt strip_tac >> metis_tac [CL_Semantics_blockArmG_mem]
QED

Theorem block8_body_facts:
  !L k w rhop uf Idss Chs Y.
    CL_SetTheory L ==> CL_Semantics_BlockIdxOk L k uf rhop Idss ==>
    CL_Semantics_BlockChainsOkG L k w rhop uf Idss Chs ==>
    L.Mem Y (CL_Semantics_famsSpaceB L k w rhop uf Idss) ==>
    CL_Semantics_interp L (CL_Semantics_cons Y rhop)
      (CL_Semantics_ndMkTowerAV (CL_Semantics_blockR k w uf)
        (\m. CL_Term_Term_liftN 1 (CL_Semantics_famTyAV (uf m) w (Idss m)) 0)
        (\m. CL_Semantics_blockArmG w uf Idss Chs m) 0 k) =
      CL_Semantics_ndMkTowerSet L
        (\m. CL_SetTheory_famOf L (CL_Semantics_blockStepG L w rhop Chs m Y)
          (CL_Semantics_idxSet L (uf m) rhop (Idss m))) 0 k /\
    CL_Semantics_WellDenoted L (CL_Semantics_cons Y rhop)
      (CL_Semantics_ndMkTowerAV (CL_Semantics_blockR k w uf)
        (\m. CL_Term_Term_liftN 1 (CL_Semantics_famTyAV (uf m) w (Idss m)) 0)
        (\m. CL_Semantics_blockArmG w uf Idss Chs m) 0 k)
Proof
  rpt (gen_tac ORELSE DISCH_TAC) >>
  `!m. m < k ==> CL_Semantics_IdxOk L (uf m) rhop (Idss m)` by
    fs [CL_Semantics_BlockIdxOk_def] >>
  `!m. m < k ==> L.Mem (CL_SetModel_lfpFamSpace L w (CL_Semantics_idxSet L (uf m) rhop (Idss m))) (CL_SetTheory_univ L (CL_Semantics_blockR k w uf))` by
    metis_tac [CL_Semantics_famSpace_mem_blockR, CL_Semantics_idxTyAV_facts] >>
  set_thm CL_Semantics_blockArmG_facts (qspecl_then [`k`, `w`, `rhop`, `uf`, `Idss`, `Chs`] mp_tac) >>
  set_thm CL_Semantics_blockArmG_mem (qspecl_then [`k`, `w`, `rhop`, `uf`, `Idss`, `Chs`] mp_tac) >>
  simp [] >> strip_tac >> strip_tac >>
  set_thm CL_Semantics_ndMkTowerAV_facts (qspec_then `CL_Semantics_blockR k w uf` mp_tac) >>
  simp [CL_Semantics_blockR_ne_zero] >>
  disch_then (qspecl_then [
    `\m. CL_Term_Term_liftN 1 (CL_Semantics_famTyAV (uf m) w (Idss m)) 0`,
    `\m. CL_Semantics_blockArmG w uf Idss Chs m`,
    `\m. CL_SetModel_lfpFamSpace L w (CL_Semantics_idxSet L (uf m) rhop (Idss m))`,
    `\m. CL_SetTheory_famOf L (CL_Semantics_blockStepG L w rhop Chs m Y)
          (CL_Semantics_idxSet L (uf m) rhop (Idss m))`,
    `CL_Semantics_cons Y rhop`, `k`, `0`] mp_tac) >>
  simp [CL_Semantics_interp_liftN, CL_Semantics_WellDenoted_liftN, block8_shift_one] >>
  rpt (impl_tac >- (rpt strip_tac >>
    simp [CL_Semantics_famTyAV_facts, CL_Semantics_famSpace_mem_blockR,
          CL_Semantics_idxTyAV_facts, CL_Semantics_blockArmG_facts,
          CL_Semantics_blockArmG_mem])) >> simp []
QED

(* Lean: ConLeche.Semantics.blockFunG_facts  Semantics_Tower_BlockTower.lean:514 *)
Theorem CL_Semantics_blockFunG_facts:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(k:num) (w:num) (rhop:num -> 'V) (uf:num -> num) (Idss:num -> CL_Term_Term list) (Chs:num -> CL_Term_Term list list).
       CL_Semantics_BlockIdxOk L k uf rhop Idss ==>
       CL_Semantics_BlockChainsOkG L k w rhop uf Idss Chs ==>
       CL_Semantics_interp L rhop (CL_Semantics_blockFunG k w uf Idss Chs) =
         CL_Semantics_blockFunVG L k w rhop uf Idss Chs /\
       CL_Semantics_WellDenoted L rhop (CL_Semantics_blockFunG k w uf Idss Chs))
Proof
  rpt (gen_tac ORELSE DISCH_TAC) >>
  set_thm CL_Semantics_famsTyBAV_facts (qspecl_then [`k`, `w`, `rhop`, `uf`, `Idss`] mp_tac) >>
  simp [] >> strip_tac >>
  simp [CL_Semantics_blockFunG_def, CL_Semantics_interp_lam,
    CL_Semantics_WellDenoted_lam, CL_Semantics_IsTy_famsSpaceB, block8_body_facts] >>
  simp [CL_Semantics_blockFunVG_def] >>
  irule EQ_TRANS >>
  qexists_tac `CL_SetModel_lamV L (CL_Semantics_famsSpaceB L k w rhop uf Idss)
    (\Y. CL_Semantics_ndMkTowerSet L
      (\m. CL_SetTheory_famOf L (CL_Semantics_blockStepG L w rhop Chs m Y)
        (CL_Semantics_idxSet L (uf m) rhop (Idss m))) 0 k)` >>
  conj_tac
  >- (irule CL_SetModel_lamV_congr >> simp [block8_body_facts])
  >- (`?Y. L.Mem Y (CL_Semantics_famsSpaceB L k w rhop uf Idss)` by simp [block8_fams_inhabited] >>
      `CL_SetTheory_Strict L (CL_Semantics_famsSpaceB L k w rhop uf Idss)` by simp [block8_fams_strict] >>
      set_thm CL_SetModel_lamV_eq_pos (qspec_then `CL_Semantics_blockR k w uf` mp_tac) >>
      simp [CL_Semantics_blockR_ne_zero] >>
      disch_then (qspecl_then [`CL_Semantics_famsSpaceB L k w rhop uf Idss`,
        `\x. CL_Semantics_ndMkTowerSet L
          (\m. CL_SetTheory_famOf L (CL_Semantics_blockStepG L w rhop Chs m x)
            (CL_Semantics_idxSet L (uf m) rhop (Idss m))) 0 k`, `Y`] mp_tac) >>
      simp [] >> impl_tac >-
        (irule CL_SetTheory_ne_pt_of_mem_strict >>
         simp [] >> qexists_tac `CL_Semantics_famsSpaceB L k w rhop uf Idss` >> simp [block8_body_mem]) >>
      simp [])
QED

(* Lean: ConLeche.Semantics.idxTup_mem  Semantics_Tower_BlockTower.lean:572 *)
Theorem CL_Semantics_idxTup_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(k:num) (w:num) (rhop:num -> 'V) (uf:num -> num) (Idss:num -> CL_Term_Term list).
       CL_Semantics_BlockIdxOk L k uf rhop Idss ==>
       L.Mem (CL_Semantics_ndMkTowerSet L (CL_Semantics_blockIdx L uf rhop Idss) 0 k)
         (CL_SetModel_tupleSortsSpace L k (CL_Semantics_blockUs k w uf)))
Proof
  rpt strip_tac >>
  simp [CL_SetModel_tupleSortsSpace_def, GSYM CL_Semantics_blockS_def] >>
  irule CL_Semantics_ndMkTowerSet_mem >>
  simp [CL_Semantics_blockS_ne_zero, CL_Semantics_BlockIdxOk_def,
    CL_Semantics_blockUs_lt, CL_Semantics_blockIdx_def, CL_Semantics_idxTyAV_facts] >>
  fs [CL_Semantics_BlockIdxOk_def] >>
  simp [CL_Semantics_blockUs_lt, CL_Semantics_idxTyAV_facts]
QED

(* Lean: ConLeche.Semantics.tupleFamsSpace_eq  Semantics_Tower_BlockTower.lean:581 *)
Theorem CL_Semantics_tupleFamsSpace_eq:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(k:num) (w:num) (rhop:num -> 'V) (uf:num -> num) (Idss:num -> CL_Term_Term list).
       CL_SetModel_tupleFamsSpace L k (CL_Semantics_blockUs k w uf)
         (CL_Semantics_ndMkTowerSet L (CL_Semantics_blockIdx L uf rhop Idss) 0 k) =
         CL_Semantics_famsSpaceB L k w rhop uf Idss)
Proof
  rpt strip_tac >>
  simp [CL_SetModel_tupleFamsSpace_def, CL_Semantics_famsSpaceB_def,
        GSYM CL_Semantics_blockR_def, CL_Semantics_blockUs_top] >>
  irule CL_SetModel_ndTowerSet_congr >> simp [CL_Semantics_projS_idxTup]
QED

(* Lean: ConLeche.Semantics.blockFunVG_mem  Semantics_Tower_BlockTower.lean:592 *)
Theorem CL_Semantics_blockFunVG_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(k:num) (w:num) (rhop:num -> 'V) (uf:num -> num) (Idss:num -> CL_Term_Term list) (Chs:num -> CL_Term_Term list list).
       CL_Semantics_BlockChainsOkG L k w rhop uf Idss Chs ==>
       L.Mem (CL_Semantics_blockFunVG L k w rhop uf Idss Chs)
         (CL_SetModel_piV L (CL_Semantics_famsSpaceB L k w rhop uf Idss)
            (\(x:'V). CL_Semantics_famsSpaceB L k w rhop uf Idss)))
Proof
  rpt strip_tac >>
  `?Y. L.Mem Y (CL_Semantics_famsSpaceB L k w rhop uf Idss)` by
    simp [block8_fams_inhabited] >>
  `~L.Mem (CL_Semantics_famsSpaceB L k w rhop uf Idss) (CL_SetTheory_univZero L)` by
    (strip_tac >>
     `CL_SetTheory_Strict L (CL_Semantics_famsSpaceB L k w rhop uf Idss)` by simp [block8_fams_strict] >>
     metis_tac [CL_SetTheory_ne_pt_of_mem_strict, CL_SetTheory_eq_pt_of_mem_univZero]) >>
  set_thm CL_SetModel_piV_eq_pos (qspec_then `CL_Semantics_blockR k w uf` mp_tac) >>
  simp [CL_Semantics_blockR_ne_zero] >>
  disch_then (qspecl_then [`CL_Semantics_famsSpaceB L k w rhop uf Idss`,
    `\x. CL_Semantics_famsSpaceB L k w rhop uf Idss`, `Y`] mp_tac) >>
  simp [] >> disch_then SUBST1_TAC >>
  simp [CL_Semantics_blockFunVG_def] >>
  irule CL_SetModel_lamR_mem >> simp [block8_body_mem]
QED

(* Lean: ConLeche.Semantics.tupleOpV_blockFunVG  Semantics_Tower_BlockTower.lean:609 *)
Theorem CL_Semantics_tupleOpV_blockFunVG:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(k:num) (w:num) (rhop:num -> 'V) (uf:num -> num) (Idss:num -> CL_Term_Term list) (Chs:num -> CL_Term_Term list list) (Xs:num -> 'V).
       CL_SetTheory_InTupleSpace L w k (CL_Semantics_blockIdx L uf rhop Idss) Xs ==>
       (!(m:num).
          m < k ==>
          CL_SetModel_tupleOpV L k (CL_Semantics_blockFunVG L k w rhop uf Idss Chs) Xs m =
            CL_Semantics_blockPhiG L k w rhop uf Idss Chs Xs m))
Proof
  rw [CL_SetTheory_InTupleSpace_def] >>
  `L.Mem (CL_Semantics_ndMkTowerSet L Xs 0 k) (CL_Semantics_famsSpaceB L k w rhop uf Idss)` by
    (simp [CL_Semantics_famsSpaceB_def] >> irule CL_Semantics_ndMkTowerSet_mem >>
     simp [CL_Semantics_blockR_ne_zero] >> rpt strip_tac >> rename1 `L.Mem (Xs c) _` >>
     `L.Mem (Xs c) (CL_SetTheory_famSpace L w (CL_Semantics_idxSet L (uf c) rhop (Idss c)))` by
       fs [CL_Semantics_blockIdx_def] >>
     set_thm CL_SetModel_famSpace_subset_lfpFamSpace (qspecl_then [`w`, `CL_Semantics_idxSet L (uf c) rhop (Idss c)`] mp_tac) >>
     simp [CL_SetTheory_Subset_def]) >>
  simp [CL_SetModel_tupleOpV_def, GSYM CL_Semantics_ndMkTowerSet_zero,
        CL_Semantics_blockFunVG_def, CL_SetModel_app_lamR_pos,
        CL_Semantics_blockR_ne_zero, CL_Semantics_projS_ndMkTowerSet,
        CL_Semantics_blockPhiG_def]
QED
