Theory CL3_SetModel_Value_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_SetModel_Value CLT_SetTheory_Core CL_SetTheory_Derive_TypeU_1 CLT_SetTheory_Derive_TypeU
  CLT_SetTheory_Derive_Sigma CLT_SetTheory_Derive_Empty CLT_SetModel_TupleTower CLT_SetTheory_Derive_Pt
  CLT_Term_Const CLT_SetTheory_Derive_Univ CL_SetTheory_Derive_Univ_1 CLT_SetTheory_Derive_LfpTuple
  CLT_SetTheory_Derive_Graphs CL_SetModel_Ops_3 CLT_SetModel_Ops CL3_SetTheory_Derive_Sigma_1
  CL3_SetTheory_Derive_Sigma_2 CL3_Term_Const_1 CL3_SetTheory_Derive_LfpTuple_1 CL3_SetTheory_Derive_LfpTuple_2
  CL3_SetModel_Value_1 CL3_SetModel_Value_2 CL3_SetModel_Value_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SetModel.Fib_ndTowerSet  SetModel_Value.lean:483 *)
Theorem CL_SetModel_Fib_ndTowerSet:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(r:num) (FF:num -> 'V) (s:num) (n:num).
       CL_SetTheory_Fib L (r = 0) (CL_SetModel_ndTowerSet L r FF s n))
Proof
  rpt strip_tac >> Cases_on `n` >>
  simp [CL_SetModel_ndTowerSet_def, CL_SetTheory_Fib_unitSetAt, CL_SetTheory_Fib_sigmaSet]
QED

(* Lean: ConLeche.SetModel.IsTy_ndTowerSet  SetModel_Value.lean:490 *)
Theorem CL_SetModel_IsTy_ndTowerSet:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(r:num) (FF:num -> 'V) (s:num) (n:num). CL_SetTheory_IsTy L (CL_SetModel_ndTowerSet L r FF s n))
Proof
  metis_tac [CL_SetModel_Fib_ndTowerSet, CL_SetTheory_IsTy_of_Fib]
QED

(* Lean: ConLeche.SetModel.mkTower_mem_ndTowerSet  SetModel_Value.lean:493 *)
Theorem CL_SetModel_mkTower_mem_ndTowerSet:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(r:num).
       r <> 0 ==>
       (!(FF:num -> 'V) (n:num) (ass:'V list) (s:num).
          LENGTH ass = n ==>
          (!(i:num). i < LENGTH ass ==> L.Mem (EL i ass) (FF (s + i))) ==>
          L.Mem (CL_SetTheory_Tower_mkTower L ass) (CL_SetModel_ndTowerSet L r FF s n)))
Proof
  ntac 2 (gen_tac >> disch_tac) >> gen_tac >>
  Induct_on `n` >> Cases_on `ass` >>
  simp [CL_SetTheory_Tower_mkTower_def, CL_SetModel_ndTowerSet_def]
  >- metis_tac [CL_SetTheory_unitAt_pos, CL_SetTheory_unitAt_mem_unitSetAt] >>
  rpt strip_tac >>
  irule (MATCH_MP CL_SetTheory_spair_mem (ASSUME ``CL_SetTheory (L:'V CL_SetTheory_ops)``)) >>
  simp [] >>
  conj_tac
  >- (first_x_assum (qspec_then `0` mp_tac) >> simp []) >>
  first_x_assum (qspecl_then [`t`, `s + 1`] irule) >>
  rpt strip_tac >>
  first_x_assum (qspec_then `SUC i` mp_tac) >>
  simp [EL, ADD_CLAUSES, GSYM ADD1]
QED

(* Lean: ConLeche.SetModel.mkTower_map_mem_ndTowerSet  SetModel_Value.lean:515 *)
Theorem CL_SetModel_mkTower_map_mem_ndTowerSet:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(r:num).
       r <> 0 ==>
       (!(FF:num -> 'V) (G:num -> 'V) (n:num) (s:num).
          (!(i:num). i < n ==> L.Mem (G i) (FF (s + i))) ==>
          L.Mem (CL_SetTheory_Tower_mkTower L (MAP G (COUNT_LIST n))) (CL_SetModel_ndTowerSet L r FF s n)))
Proof
  rpt strip_tac >> irule (MATCH_MP CL_SetModel_mkTower_mem_ndTowerSet
    (ASSUME ``CL_SetTheory (L:'V CL_SetTheory_ops)``)) >>
  simp [LENGTH_COUNT_LIST, EL_MAP, EL_COUNT_LIST] >> metis_tac [ADD_COMM]
QED

(* Lean: ConLeche.SetModel.ndTowerSet_congr  SetModel_Value.lean:524 *)
Theorem CL_SetModel_ndTowerSet_congr:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(r:num) (FF:num -> 'V) (F':num -> 'V) (n:num) (s:num).
       (!(m:num). m < s + n ==> FF m = F' m) ==>
       CL_SetModel_ndTowerSet L r FF s n = CL_SetModel_ndTowerSet L r F' s n)
Proof
  rpt gen_tac >> disch_tac >> ntac 3 gen_tac >>
  Induct_on `n` >> simp [CL_SetModel_ndTowerSet_def] >> rpt strip_tac >>
  `FF s = F' s` by (first_x_assum irule >> decide_tac) >>
  `CL_SetModel_ndTowerSet L r FF (s + 1) n =
   CL_SetModel_ndTowerSet L r F' (s + 1) n` by
    (first_x_assum irule >> rpt strip_tac >> first_x_assum irule >> decide_tac) >>
  fs []
QED

(* Lean: ConLeche.SetModel.projS_mem_ndTowerSet  SetModel_Value.lean:533 *)
Theorem CL_SetModel_projS_mem_ndTowerSet:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(r:num).
       r <> 0 ==>
       (!(FF:num -> 'V) (n:num) (s:num) (x:'V).
          L.Mem x (CL_SetModel_ndTowerSet L r FF s n) ==>
          (!(i:num). i < n ==> L.Mem (CL_SetTheory_Tower_projS L i x) (FF (s + i)))))
Proof
  ntac 2 (gen_tac >> disch_tac) >> gen_tac >>
  Induct_on `n` >> simp [CL_SetModel_ndTowerSet_def] >> rpt strip_tac >>
  drule_all_then strip_assume_tac CL_SetTheory_mem_sigma_elim >> gvs [] >>
  Cases_on `i` >>
  simp [CL_SetTheory_Tower_projS_def, CL_SetTheory_sfst_spair,
        CL_SetTheory_ssnd_spair, ADD_CLAUSES, GSYM ADD1] >>
  first_x_assum (qspecl_then [`s + 1`, `b`] mp_tac) >> simp [] >>
  disch_then (qspec_then `n'` mp_tac) >> fs [ADD_CLAUSES, GSYM ADD1]
QED

(* Lean: ConLeche.SetModel.tupleFamSort_ne_zero  SetModel_Value.lean:572 *)
Theorem CL_SetModel_tupleFamSort_ne_zero:
  !(k:num) (us:num list). CL_Term_tupleFamSort k us <> 0
Proof
  simp [CL_Term_tupleFamSort_def, CL_SetModel_max_succ_ne_zero]
QED

(* Lean: ConLeche.SetModel.tupleIdxSort_ne_zero  SetModel_Value.lean:576 *)
Theorem CL_SetModel_tupleIdxSort_ne_zero:
  !(us:num list). CL_Term_tupleIdxSort us <> 0
Proof
  simp [CL_Term_tupleIdxSort_def]
QED

(* Lean: ConLeche.SetModel.univ_lv_mem_tupleIdxSort  SetModel_Value.lean:579 *)
Theorem CL_SetModel_univ_lv_mem_tupleIdxSort:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(us:num list) (m:num).
       L.Mem (CL_SetTheory_univ L (CL_Term_lv us m)) (CL_SetTheory_univ L (CL_Term_tupleIdxSort us)))
Proof
  rpt strip_tac >>
  `CL_SetTheory_Subset L (CL_SetTheory_univ L (CL_Term_lv us m + 1))
      (CL_SetTheory_univ L (CL_Term_tupleIdxSort us))` by
    (irule CL_SetTheory_univ_mono >>
     simp [CL_Term_tupleIdxSort_def, CL_Term_lv_le_levMax]) >>
  fs [CL_SetTheory_Subset_def] >> metis_tac [CL_SetTheory_univ_mem_univ]
QED

(* Lean: ConLeche.SetModel.lfpTuple_mkTower_mem  SetModel_Value.lean:586 *)
Theorem CL_SetModel_lfpTuple_mkTower_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(k:num) (us:num list) (Is:'V) (Phi:'V).
       L.Mem
         (CL_SetTheory_Tower_mkTower L
            (MAP
               (\(m:num).
                  CL_SetTheory_lfpTuple L (CL_Term_lv us k) k (\(c:num). CL_SetTheory_Tower_projS L c Is)
                    (CL_SetModel_tupleOpV L k Phi)
                    m)
               (COUNT_LIST k)))
         (CL_SetModel_tupleFamsSpace L k us Is))
Proof
  rpt strip_tac >> PURE_REWRITE_TAC [CL_SetModel_tupleFamsSpace_def] >>
  irule (MATCH_MP CL_SetModel_mkTower_map_mem_ndTowerSet
    (ASSUME ``CL_SetTheory (L:'V CL_SetTheory_ops)``)) >>
  simp [CL_SetModel_tupleFamSort_ne_zero] >> rpt strip_tac >>
  drule_then (qspecl_then [`CL_Term_lv us k`, `CL_SetTheory_Tower_projS L i Is`] mp_tac)
    CL_SetModel_famSpace_subset_lfpFamSpace >>
  simp [CL_SetTheory_Subset_def] >> disch_then irule >>
  drule_then (qspecl_then [`CL_Term_lv us k`, `k`, `\c. CL_SetTheory_Tower_projS L c Is`,
    `CL_SetModel_tupleOpV L k Phi`] mp_tac) CL_SetTheory_lfpTuple_mem >>
  simp [CL_SetTheory_InTupleSpace_def]
QED

(* Lean: ConLeche.SetModel.lfpTupleV_app  SetModel_Value.lean:600 *)
Theorem CL_SetModel_lfpTupleV_app:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(k:num) (us:num list) (Is:'V) (FF:'V).
       L.Mem Is (CL_SetModel_tupleSortsSpace L k us) ==>
       L.Mem FF
         (CL_SetModel_piV L (CL_SetModel_tupleFamsSpace L k us Is)
            (\(x:'V). CL_SetModel_tupleFamsSpace L k us Is)) ==>
       CL_SetTheory_app L (CL_SetTheory_app L (CL_SetModel_lfpTupleV L k us) Is) FF =
         CL_SetTheory_Tower_mkTower L
           (MAP
              (\(m:num).
                 CL_SetTheory_lfpTuple L (CL_Term_lv us k) k (\(c:num). CL_SetTheory_Tower_projS L c Is)
                   (CL_SetModel_tupleOpV L k FF)
                   m)
              (COUNT_LIST k)))
Proof
  rw [CL_SetModel_lfpTupleV_def, CL_SetModel_app_lamV]
QED

(* Lean: ConLeche.SetModel.lfpTupleV_mem  SetModel_Value.lean:608 *)
Theorem CL_SetModel_lfpTupleV_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(k:num) (us:num list).
       L.Mem (CL_SetModel_lfpTupleV L k us)
         (CL_SetModel_piV L (CL_SetModel_tupleSortsSpace L k us)
            (\(Is:'V).
               CL_SetModel_piV L
                 (CL_SetModel_piV L (CL_SetModel_tupleFamsSpace L k us Is)
                    (\(x:'V). CL_SetModel_tupleFamsSpace L k us Is))
                 (\(x:'V). CL_SetModel_tupleFamsSpace L k us Is))))
Proof
  rw [CL_SetModel_lfpTupleV_def] >>
  irule (MATCH_MP CL_SetModel_lamV_mem (ASSUME ``CL_SetTheory (L:'V CL_SetTheory_ops)``)) >>
  simp [CL_SetModel_IsTy_piV] >> rpt strip_tac >>
  irule (MATCH_MP CL_SetModel_lamV_mem (ASSUME ``CL_SetTheory (L:'V CL_SetTheory_ops)``)) >>
  conj_tac >> rpt strip_tac >>
  simp [CL_SetModel_tupleFamsSpace_def, CL_SetModel_IsTy_ndTowerSet,
        REWRITE_RULE [CL_SetModel_tupleFamsSpace_def] CL_SetModel_lfpTuple_mkTower_mem]
QED
