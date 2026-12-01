Theory CL3_Model_Inductives_ClassRecKit_5
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_Semantics_Interp CLT_Semantics_Tower_TowerKit
  CLT_SetTheory_Core CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_Pt CLT_SetTheory_Derive_Univ
  CLT_Term_Subst CLT_Term_Syntax CLT_Verify_Denote_VClosed CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM
  CL_T3TeleS CL_T3Triple CL_Semantics_Kit_1 CL3_Model_Inductives_BlockRecGraph_1
  CL3_Model_Inductives_BlockRecPreRun_1 CL3_Model_Inductives_BlockRecPreRun_2
  CL3_Model_Inductives_BlockRecPreRun_3 CL3_Model_Inductives_BlockRecPreRun_4
  CL3_Model_Inductives_BlockRecPreRun_5 CL3_Model_Inductives_BlockRecPreRun_6
  CL3_Model_Inductives_BlockRecPreRun_7 CL3_Model_Inductives_BlockRecPreRun_8
  CL3_Model_Inductives_BlockRecPreRun_9 CL3_Model_Inductives_BlockRecPreRun_10
  CL3_Model_Inductives_BlockRecPreRun_11 CL3_Model_Inductives_BlockRecPreRun_12
  CL3_Model_Inductives_BlockRecPreRun_13 CL3_Model_Inductives_BlockRecPreRun_14
  CL3_Model_Inductives_BlockRecPreRun_15 CL3_Model_Inductives_BlockRecPreRun_16
  CL3_Model_Inductives_BlockRecPreRun_17 CL3_Semantics_Tower_BlockRecTower_1
  CL3_Semantics_Tower_BlockRecTower_2 CL3_Semantics_Tower_BlockRecTower_3 CL3_Semantics_Tower_BlockRecTower_4
  CL3_Semantics_Tower_BlockRecTower_5 CL3_Semantics_Tower_BlockRecTower_6 CL3_Semantics_Tower_FixTower_1
  CL3_Semantics_Tower_FixTower_2 CL3_Semantics_Tower_FixTower_3 CL3_Semantics_Tower_FixTower_4
  CL3_Semantics_Tower_FixTower_5 CL3_Semantics_Tower_FixTower_6 CL3_Semantics_Tower_FixTower_7
  CL3_Semantics_Tower_FixTower_8 CL3_Semantics_Tower_FixTower_9 CL3_Semantics_Tower_FixTower_10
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
  CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14 CL3_SetModel_UnionRec_1
  CL3_SetModel_GraphRec_1 CL3_SetModel_GraphRec_2 CL3_Model_Inductives_ClassRecKit_1
  CL3_Model_Inductives_ClassRecKit_2 CL3_Model_Inductives_ClassRecKit_3 CL3_Model_Inductives_ClassRecKit_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.genIhAV  Model_Inductives_ClassRecKit.lean:324 *)
Definition CL_Model_genIhAV_def:
  (CL_Model_genIhAV : num -> num -> num -> num # (CL_Term_Term list # (CL_Term_Term list # CL_Term_Term)) -> CL_Term_Term)
    (KK:num)
    (rP:num)
    (D:num)
    (q:num # (CL_Term_Term list # (CL_Term_Term list # CL_Term_Term))) =
    CL_Semantics_mkLamsAV (FST (SND q))
      (CL_Term_Term_mkAppN (CL_Term_Term_bvar (D + LENGTH (FST (SND q)) + (KK - 1 - FST q)))
         (CL_Semantics_prefVarsAV rP (D - rP + LENGTH (FST (SND q))) ++
            (FST (SND (SND q)) ++ [SND (SND (SND q))])))
End

(* Lean: ConLeche.Model.genIhCallAt  Model_Inductives_ClassRecKit.lean:331 *)
Definition CL_Model_genIhCallAt_def:
  (CL_Model_genIhCallAt : 'V CL_SetTheory_ops -> (num -> 'V) -> (num -> num -> (num # (CL_Term_Term list # (CL_Term_Term list # CL_Term_Term))) list) -> 'V list -> num -> num -> 'V list -> num -> 'V list -> 'V -> bool)
    (L:'V CL_SetTheory_ops)
    (rho:num -> 'V)
    (ihd:num -> num -> (num # (CL_Term_Term list # (CL_Term_Term list # CL_Term_Term))) list)
    (xs:'V list)
    (c:num)
    (j:num)
    (fs:'V list)
    (t:num)
    (is:'V list)
    (x:'V) <=>
    ?(q:num # (CL_Term_Term list # (CL_Term_Term list # CL_Term_Term))).
      MEM q (ihd c j) /\
      FST q = t /\
      (?(bs:'V list).
         CL_Semantics_SpineFit L (CL_Semantics_consList (xs ++ fs) rho) (FST (SND q)) bs /\
         is =
           MAP (CL_Semantics_interp L (CL_Semantics_consList bs (CL_Semantics_consList (xs ++ fs) rho)))
             (FST (SND (SND q))) /\
         x =
           CL_Semantics_interp L (CL_Semantics_consList bs (CL_Semantics_consList (xs ++ fs) rho))
             (SND (SND (SND q))))
End

(* Lean: ConLeche.Model.IhDatumBelow  Model_Inductives_ClassRecKit.lean:341 *)
Definition CL_Model_IhDatumBelow_def:
  (CL_Model_IhDatumBelow : num -> num # (CL_Term_Term list # (CL_Term_Term list # CL_Term_Term)) -> bool)
    (D:num)
    (q:num # (CL_Term_Term list # (CL_Term_Term list # CL_Term_Term))) <=>
    CL_Semantics_DomsBelow D (FST (SND q)) /\
    (!(e:CL_Term_Term).
       MEM e (FST (SND (SND q)) ++ [SND (SND (SND q))]) ==>
       CL_Term_Term_bvarsBelow (D + LENGTH (FST (SND q))) e)
End

Theorem genIhs_consList_agree[local]:
  CL_SetTheory (L:'V CL_SetTheory_ops) /\ i < LENGTH (xs:'V list) ==>
  CL_Semantics_consList xs r i = CL_Semantics_consList xs r' i
Proof
  strip_tac >>
  drule CL_Semantics_consList_getD_of_lt >>
  disch_then (qspecl_then [‘xs’, ‘r’, ‘i’] mp_tac) >>
  drule CL_Semantics_consList_getD_of_lt >>
  disch_then (qspecl_then [‘xs’, ‘r'’, ‘i’] mp_tac) >> simp []
QED

Theorem genIhs_pref_below[local]:
  rP <= D /\ MEM e (CL_Semantics_prefVarsAV rP (D - rP + m)) ==>
  CL_Term_Term_bvarsBelow (D + m) e
Proof
  simp [CL_Semantics_prefVarsAV_def, MEM_MAP, MEM_COUNT_LIST] >>
  rpt strip_tac >> gvs [CL_Term_Term_bvarsBelow_def] >>
  rpt (pop_assum mp_tac) >> intLib.ARITH_TAC
QED

Theorem genIhs_frame_head[local]:
  CL_SetTheory (L:'V CL_SetTheory_ops) /\ t < KK ==>
  CL_Semantics_consList (xs:'V list) (CL_Semantics_chainFrame KK a rho)
    (LENGTH xs + (KK - 1 - t)) = a t
Proof
  strip_tac >> ONCE_REWRITE_TAC [ADD_COMM] >>
  PURE_REWRITE_TAC [CL_Semantics_consList_apply_add] >>
  drule CL_Semantics_chainFrame_apply >>
  disch_then (qspecl_then [‘KK’, ‘t’] mp_tac) >>
  simp []
QED

(* Lean: ConLeche.Model.genIhs_hihRead  Model_Inductives_ClassRecKit.lean:347 *)
Theorem CL_Model_genIhs_hihRead:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(KK:num) (rho:num -> 'V) (nCt:num -> num) (pre:num -> CL_Term_Term list) (fdoms:num -> num -> CL_Term_Term list) (ihd:num -> num -> (num # (CL_Term_Term list # (CL_Term_Term list # CL_Term_Term))) list).
       (!(c:num).
          c < KK ==>
          (!(j:num).
             j < nCt c ==>
             (!(q:num # (CL_Term_Term list # (CL_Term_Term list # CL_Term_Term))).
                MEM q (ihd c j) ==> FST q < KK))) ==>
       (!(c:num).
          c < KK ==>
          (!(j:num).
             j < nCt c ==>
             (!(q:num # (CL_Term_Term list # (CL_Term_Term list # CL_Term_Term))).
                MEM q (ihd c j) ==> CL_Model_IhDatumBelow (LENGTH (pre c) + LENGTH (fdoms c j)) q))) ==>
       (!(c:num).
          c < KK ==>
          (!(j:num).
             j < nCt c ==>
             (!(xs:'V list) (fs:'V list) (a:num -> 'V) (a':num -> 'V).
                LENGTH xs = LENGTH (pre c) ==>
                CL_Semantics_SpineFit L (CL_Semantics_chainFrame KK a rho) (pre c ++ fdoms c j) (xs ++ fs) ==>
                (!(t:num) (is:'V list) (x:'V).
                   CL_Model_genIhCallAt L rho ihd xs c j fs t is x ==>
                   FOLDL (CL_SetTheory_app L) (a t) (xs ++ (is ++ [x])) =
                     FOLDL (CL_SetTheory_app L) (a' t) (xs ++ (is ++ [x]))) ==>
                MAP
                  (CL_Semantics_interp L
                     (CL_Semantics_consList (xs ++ fs) (CL_Semantics_chainFrame KK a rho)))
                  (MAP (CL_Model_genIhAV KK (LENGTH (pre c)) (LENGTH (pre c) + LENGTH (fdoms c j))) (ihd c j)) =
                  MAP
                    (CL_Semantics_interp L
                       (CL_Semantics_consList (xs ++ fs) (CL_Semantics_chainFrame KK a' rho)))
                    (MAP (CL_Model_genIhAV KK (LENGTH (pre c)) (LENGTH (pre c) + LENGTH (fdoms c j)))
                       (ihd c j))))))
Proof
  rpt strip_tac
  >> ‘LENGTH (pre c) + LENGTH (fdoms c j) = LENGTH (xs ++ fs)’ by
       metis_tac [CL_Semantics_SpineFit_length_eq, LENGTH_APPEND]
  >> PURE_REWRITE_TAC [MAP_MAP_o, o_DEF]
  >> PURE_REWRITE_TAC [MAP_EQ_f]
  >> qx_gen_tac ‘q’ >> strip_tac
  >> ‘FST q < KK’ by metis_tac []
  >> ‘CL_Model_IhDatumBelow (LENGTH (xs ++ fs)) q’ by metis_tac []
  >> qpat_x_assum ‘CL_Model_IhDatumBelow _ _’
       (strip_assume_tac o REWRITE_RULE [CL_Model_IhDatumBelow_def])
  >> qpat_x_assum ‘LENGTH (pre c) + _ = _’ (fn th => REWRITE_TAC [CL_Model_genIhAV_def, th])
  >> BETA_TAC >> irule CL_Model_interp_ihShape_congr
  >> asm_rewrite_tac []
  >> conj_tac >-
    (‘LENGTH (pre c) <= LENGTH xs + LENGTH fs’ by simp [] >>
     rewrite_tac [MEM_APPEND] >> rpt strip_tac >>
     metis_tac [genIhs_pref_below, LENGTH_APPEND, MEM_APPEND])
  >> conj_tac >| [ALL_TAC, rpt strip_tac >> metis_tac [genIhs_consList_agree]]
  >> rpt strip_tac
  >> ‘!b. CL_Semantics_consList (xs ++ fs) (CL_Semantics_chainFrame KK b rho)
          (LENGTH (xs ++ fs) + (KK - 1 - FST q)) = b (FST q)’ by
       metis_tac [genIhs_frame_head]
  >> asm_rewrite_tac []
  >> ‘CL_Semantics_SpineFit L (CL_Semantics_consList (xs ++ fs) rho) (FST (SND q)) bs’ by
    (irule CL_Model_spineFit_congr_domsBelow >> asm_rewrite_tac [] >>
     qexists_tac ‘LENGTH (xs ++ fs)’ >>
     qexists_tac ‘CL_Semantics_consList (xs ++ fs) (CL_Semantics_chainFrame KK a rho)’ >>
     asm_rewrite_tac [] >> rpt strip_tac >> metis_tac [genIhs_consList_agree])
  >> ‘LENGTH bs = LENGTH (FST (SND q))’ by metis_tac [CL_Semantics_SpineFit_length_eq]
  >> ‘!e. MEM e (FST (SND (SND q)) ++ [SND (SND (SND q))]) ==>
       CL_Semantics_interp L (CL_Semantics_consList bs
          (CL_Semantics_consList (xs ++ fs) (CL_Semantics_chainFrame KK a rho))) e =
       CL_Semantics_interp L (CL_Semantics_consList bs (CL_Semantics_consList (xs ++ fs) rho)) e’ by
    (rpt strip_tac >> irule CL_Semantics_interp_congr_below >> asm_rewrite_tac [] >>
     qexists_tac ‘LENGTH ((xs ++ fs) ++ bs)’ >>
     PURE_REWRITE_TAC [GSYM CL_Semantics_consList_append] >>
     conj_tac >- (rpt strip_tac >> metis_tac [genIhs_consList_agree]) >>
     metis_tac [LENGTH_APPEND])
  >> ‘MAP (CL_Semantics_interp L (CL_Semantics_consList bs
            (CL_Semantics_consList (xs ++ fs) (CL_Semantics_chainFrame KK a rho))))
          (CL_Semantics_prefVarsAV (LENGTH (pre c))
            (LENGTH (xs ++ fs) - LENGTH (pre c) + LENGTH (FST (SND q)))) = xs’ by
    (‘LENGTH (xs ++ fs) - LENGTH (pre c) + LENGTH (FST (SND q)) = LENGTH (fs ++ bs)’ by
       (qpat_x_assum ‘LENGTH xs = _’ (fn th => PURE_REWRITE_TAC [GSYM th]) >>
        qpat_x_assum ‘LENGTH bs = _’ (fn th => PURE_REWRITE_TAC [GSYM th]) >>
        PURE_REWRITE_TAC [LENGTH_APPEND] >> intLib.ARITH_TAC) >>
     asm_rewrite_tac [] >>
     PURE_REWRITE_TAC [GSYM CL_Semantics_consList_append, GSYM APPEND_ASSOC] >>
     drule CL_Semantics_interp_prefVarsAV >>
     disch_then (qspecl_then [‘LENGTH (pre c)’, ‘xs’, ‘fs ++ bs’,
         ‘CL_Semantics_chainFrame KK a rho’] mp_tac) >>
     asm_rewrite_tac [])
  >> ‘MAP (CL_Semantics_interp L (CL_Semantics_consList bs
            (CL_Semantics_consList (xs ++ fs) (CL_Semantics_chainFrame KK a rho))))
          (FST (SND (SND q)) ++ [SND (SND (SND q))]) =
      MAP (CL_Semantics_interp L (CL_Semantics_consList bs (CL_Semantics_consList (xs ++ fs) rho)))
          (FST (SND (SND q)) ++ [SND (SND (SND q))])’ by simp [MAP_EQ_f]
  >> asm_rewrite_tac [MAP_APPEND, MAP]
  >> qpat_x_assum ‘!t is x. CL_Model_genIhCallAt _ _ _ _ _ _ _ _ _ _ ==> _’ irule
  >> simp [CL_Model_genIhCallAt_def]
  >> qexists_tac ‘q’ >> simp [] >> qexists_tac ‘bs’ >> simp []
QED
