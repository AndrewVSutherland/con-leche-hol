Theory CL3_Model_Inductives_FixKit_13
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Prelude CLT_SetModel_TupleTower CLT_Term_Syntax CL_SetModel_TupleTower_1 CLT_Verify_Denote CLT_SetTheory_Derive_Pt
  CLT_Kernel_Name CLT_Semantics_Interp CLT_SetTheory_Derive_Univ CLT_SetTheory_Derive_Graphs
  CL_SetTheory_Derive_Univ_1 CL_Semantics_Sat_1 CLT_Semantics_WellDenoted CLT_Kernel_Expr
  CLT_Semantics_Tower_TowerKit CLT_Term_Subst CLT_Kernel_Level CLT_Semantics_Sat CL_Semantics_BasisOk_1
  CL_SetTheory_Basic_1 CLT_Model_Env_Laws CLT_SetTheory_Core CLT_Model_Currency CLT_SetTheory_Derive_TypeU
  CL3_Semantics_Tower_SumTower_1 CL3_Semantics_Tower_SumTower_2 CL3_Semantics_Tower_SumTower_3
  CL3_Semantics_Tower_SumTower_4 CL3_Semantics_Tower_SumTower_5 CL3_Semantics_Tower_SumTower_6
  CL3_Semantics_Tower_SumTower_7 CL3_Semantics_Tower_SumTower_8 CL3_Semantics_Tower_SumTower_9
  CL3_Semantics_Tower_SumTower_10 CL3_Semantics_Tower_SumTower_11 CL3_Semantics_Tower_SumTower_12
  CL3_Semantics_Tower_SumTower_13 CL3_Semantics_Tower_SumTower_14 CL3_Semantics_Tower_SumTower_15
  CL3_Semantics_Tower_SumTower_16 CL3_Semantics_Tower_SumTower_17 CL3_Semantics_Tower_SumTower_18
  CL3_Semantics_Tower_SumTower_19 CL3_Semantics_Tower_SumTower_20 CL3_Semantics_Tower_SumTower_21
  CL3_Semantics_Tower_SumTower_22 CL3_Semantics_Tower_SumTower_23 CL3_Semantics_Tower_SumTower_24
  CL3_Model_Inductives_StructEntryKit_1 CL3_Model_Inductives_StructEntryKit_2
  CL3_Model_Inductives_StructEntryKit_3 CL3_Model_Inductives_StructEntryKit_4
  CL3_Model_Inductives_StructEntryKit_5 CL3_Model_Inductives_StructEntryKit_6
  CL3_Model_Inductives_StructEntryKit_7 CL3_Model_Inductives_StructEntryKit_8
  CL3_Model_Inductives_StructEntryKit_9 CL3_Model_IndDomGrade_1 CL3_Verify_Denote_TeleOpen_1
  CL3_Model_Inductives_StructRecKit_1 CL3_Model_Inductives_StructRecKit_2 CL3_SetModel_TaggedSum_1
  CL3_SetModel_TupleTower_1 CL3_SetModel_TupleTower_2 CL3_SetModel_TupleTower_3 CL3_SetModel_TupleTower_4
  CL3_SetModel_TupleTower_5 CL3_SetModel_TupleTower_6 CL3_SetModel_TupleTower_7 CL3_SetModel_TupleTower_8
  CL3_SetModel_TupleTower_9 CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
  CL3_Model_IndPinGrade_1 CL3_Model_IndTele_1 CL3_Model_IndFrame_1 CL3_Model_IndFrame_2
  CL3_Model_Inductives_StructFrameKit_1 CL3_Model_Inductives_StructFrameKit_2
  CL3_Model_Inductives_StructFrameKit_3 CL3_Model_Inductives_StructFrameKit_4
  CL3_Model_Inductives_StructFrameKit_5 CL3_Model_Inductives_StructFrameKit_6
  CL3_Model_Inductives_StructFrameKit_7 CL3_Model_Inductives_StructFrameKit_8
  CL3_Model_Inductives_StructFrameKit_9 CL3_Model_Inductives_StructFrameKit_10 CL3_Model_Inductives_FixKit_1
  CL3_Model_Inductives_FixKit_2 CL3_Model_Inductives_FixKit_3 CL3_Model_Inductives_FixKit_5
  CL3_Model_Inductives_FixKit_6 CL3_Model_Inductives_FixKit_7 CL3_Model_Inductives_FixKit_8
  CL3_Model_Inductives_FixKit_9 CL3_Model_Inductives_FixKit_10 CL3_Model_Inductives_FixKit_11
  CL3_Model_Inductives_FixKit_12 CL3_Model_Inductives_BlockRecRule_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.fixEntryTypingCore  Model_Inductives_FixKit.lean:829 *)
Theorem CL_Model_fixEntryTypingCore:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (nP:num) (nF:num) (i:num) (pps:CL_Term_Term list) (ds:CL_Term_Term list) (eds:CL_Term_Term list) (L1:CL_Term_Term) (R:CL_Term_Term) (sorts:CL_Level list) (psi:CL_Name -> num).
       LENGTH ds = nP + nF ==>
       LENGTH pps = nP ==>
       LENGTH eds = nP + 1 ==>
       (!(rho:num -> 'V).
          CL_Semantics_Sat L (REVERSE pps) rho <=> CL_Semantics_Sat L (REVERSE (TAKE nP ds)) rho) ==>
       (!(rho:num -> 'V).
          CL_Semantics_Sat L (REVERSE (TAKE nP ds)) rho ==> CL_Semantics_FieldsOkB L w rho (DROP nP ds)) ==>
       (!(rho:num -> 'V).
          CL_Semantics_Sat L (REVERSE (TAKE nP ds)) rho ==>
          (!(j:num).
             j < nF ==>
             (!(ass:'V list).
                CL_Semantics_SpineFit L rho (TAKE j (DROP nP ds)) ass ==>
                L.Mem
                  (CL_Semantics_interp L (CL_Semantics_consList ass rho)
                     (CL_List_getD (DROP nP ds) j CL_Term_instInhabitedTerm))
                  (CL_SetTheory_univ L (CL_Level_eval psi (CL_List_getD sorts j CL_Level_zero)))))) ==>
       (!(used:num -> bool).
          (w = 0 ==>
           CL_Level_eval psi (CL_List_getD sorts i CL_Level_zero) = 0 /\
           (!(j:num). j < i ==> used j ==> CL_Level_eval psi (CL_List_getD sorts j CL_Level_zero) = 0)) ==>
          (!(j:num).
             j < i ==>
             ~used j ==>
             (?(X:CL_Term_Term).
                CL_List_getD (DROP nP ds) i CL_Term_instInhabitedTerm = CL_Term_Term_liftN 1 X (i - 1 - j))) ==>
          i < nF ==>
          (?(B:CL_Term_Term). L1 = CL_Semantics_mkLamsAV pps B) ==>
          (!(rho:num -> 'V) (ts:'V list).
             CL_Semantics_SpineFit L rho pps ts ==>
             FOLDL (CL_SetTheory_app L) (CL_Semantics_interp L rho L1) ts =
               CL_SetTheory_Tower_sumSet L w
                 (CL_Semantics_sumFibre L w (CL_Semantics_consList ts rho)
                    [DROP nP ds ++ [CL_Semantics_idxEqAV []]])) ==>
          (!(rho:num -> 'V).
             L.Mem (rho 0)
               (CL_SetTheory_Tower_sumSet L w
                  (CL_Semantics_sumFibre L w (\(j:num). rho (j + 1))
                     [DROP nP ds ++ [CL_Semantics_idxEqAV []]])) ==>
             CL_Semantics_Sat L (REVERSE (TAKE nP ds)) (\(j:num). rho (j + 1)) ==>
             CL_Semantics_interp L rho R =
               CL_Semantics_interp L
                 (CL_Semantics_consList
                    (CL_SetTheory_Tower_projList L i (CL_SetTheory_Tower_dropS L 1 (rho 0)))
                    (\(j:num). rho (j + 1)))
                 (CL_List_getD (DROP nP ds) i CL_Term_instInhabitedTerm)) ==>
          (!(rho:num -> 'V).
             L.Mem (rho 0)
               (CL_SetTheory_Tower_sumSet L w
                  (CL_Semantics_sumFibre L w (\(j:num). rho (j + 1))
                     [DROP nP ds ++ [CL_Semantics_idxEqAV []]])) ==>
             CL_Semantics_Sat L (REVERSE (TAKE nP ds)) (\(j:num). rho (j + 1)) ==>
             CL_Semantics_WellDenoted L rho R) ==>
          (!(rho:num -> 'V) (vs:CL_Term_Term list) (x:CL_Term_Term) (rest:CL_Term_Term).
             LENGTH vs = nP ==>
             CL_Semantics_WellDenoted L rho (CL_Term_Term_mkAppN L1 vs) ==>
             CL_Semantics_interp L rho (CL_Term_Term_mkAppN L1 vs) <> CL_SetTheory_pt L ==>
             CL_Semantics_WellDenoted L rho x ==>
             L.Mem (CL_Semantics_interp L rho x) (CL_Semantics_interp L rho (CL_Term_Term_mkAppN L1 vs)) ==>
             CL_Term_Term_peelPis (CL_Semantics_mkPisAV eds R) (vs ++ [x]) = SOME rest ==>
             CL_Semantics_WellDenoted L rho (CL_Verify_projNV (i + 1) x) /\
             CL_Model_WellDenotedTy L rho rest /\
             L.Mem (CL_Semantics_interp L rho (CL_Verify_projNV (i + 1) x)) (CL_Semantics_interp L rho rest))))
Proof
  rpt (gen_tac ORELSE disch_then strip_assume_tac) >>
  `LENGTH (DROP nP ds) = nF` by simp [] >>
  `LENGTH (TAKE nP ds) = nP` by simp [MIN_DEF] >>
  qabbrev_tac `ts = MAP (CL_Semantics_interp L rho) vs` >>
  qabbrev_tac `rhop = CL_Semantics_consList ts rho` >>
  `LENGTH ts = nP` by simp [Abbr`ts`] >>
  `CL_Semantics_SpineFit L rho pps ts` by
    (qpat_assum `CL_SetTheory L` (fn th =>
       mp_tac (Q.SPECL [`pps`,`B`,`L1`,`vs`,`rho`,`rho`]
                 (MATCH_MP CL_Model_spineFit_of_wellDenoted_mkAppN_lam th))) >>
     simp [Abbr`ts`]) >>
  `L.Mem (CL_Semantics_interp L rho x)
     (CL_SetTheory_Tower_sumSet L w
       (CL_Semantics_sumFibre L w rhop [DROP nP ds ++ [CL_Semantics_idxEqAV []]]))` by
    (qpat_x_assum `!rr tt. CL_Semantics_SpineFit L rr pps tt ==> _`
        (qspecl_then [`rho`,`ts`] mp_tac) >>
     qpat_x_assum `L.Mem (CL_Semantics_interp L rho x) (CL_Semantics_interp L rho _)` mp_tac >>
     fs [CL_Model_interp_mkAppN_foldl, Abbr`ts`, Abbr`rhop`] >> metis_tac []) >>
  `CL_Semantics_SpineFit L rho (TAKE nP ds) ts` by
    (qpat_assum `CL_SetTheory L` (fn th =>
      mp_tac (Q.SPECL [`pps`,`TAKE nP ds`] (MATCH_MP CL_Model_spineFit_iff_of_sat_iff th))) >>
     simp [] >> disch_then (qspecl_then [`rho`,`ts`] mp_tac) >> simp []) >>
  `CL_Semantics_Sat L (REVERSE (TAKE nP ds)) rhop` by
    (qpat_assum `CL_SetTheory L` (fn th =>
      mp_tac (Q.SPECL [`TAKE nP ds`,`ts`,`[]`,`rho`] (MATCH_MP CL_Model_sat_of_spineFit th))) >>
     `CL_Semantics_Sat L [] rho` by simp [CL_Semantics_Sat_def, oEL_THM] >>
     simp [Abbr`rhop`]) >>
  `CL_Model_chain L rho (vs ++ [x]) = CL_Semantics_cons (CL_Semantics_interp L rho x) rhop` by
    simp [CL_Model_chain_eq_consList, MAP_APPEND, CL_Semantics_consList_append,
          CL_Semantics_consList_def, Abbr`rhop`, Abbr`ts`] >>
  `rest = CL_Term_Term_instSeq (vs ++ [x]) (LENGTH (vs ++ [x]) - 1) R` by
    (mp_tac (MATCH_MP CL_Model_peelPis_of_piTeleAV (Q.SPECL [`eds`,`R`] CL_Model_piTeleAV_mkPisAV)) >>
     disch_then (qspec_then `vs ++ [x]` mp_tac) >> simp []) >>
  qabbrev_tac `rhox = CL_Semantics_cons (CL_Semantics_interp L rho x) rhop` >>
  `(rhox:num -> 'V) 0 = CL_Semantics_interp L rho x /\
    (\j. rhox (j + 1)) = rhop` by simp [Abbr`rhox`, FUN_EQ_THM, GSYM ADD1, CL_Semantics_cons_def] >>
  `CL_Semantics_interp L rhox R = CL_Semantics_interp L
       (CL_Semantics_consList (CL_SetTheory_Tower_projList L i
          (CL_SetTheory_Tower_dropS L 1 (CL_Semantics_interp L rho x))) rhop)
       (CL_List_getD (DROP nP ds) i CL_Term_instInhabitedTerm)` by
    (qpat_x_assum `!rr. _ ==> _ ==> CL_Semantics_interp L rr R = _`
       (qspec_then `rhox` mp_tac) >> simp []) >>
  `CL_Semantics_interp L rho rest = CL_Semantics_interp L rhox R` by
    (qpat_assum `CL_SetTheory L` (fn th => mp_tac
       (Q.SPECL [`vs ++ [x]`,`R`,`rho`] (MATCH_MP CL_Model_interp_instSeq th))) >> simp []) >>
  `CL_Semantics_WellDenoted L rhox R` by
    (qpat_x_assum `!rr. _ ==> _ ==> CL_Semantics_WellDenoted L rr R`
       (qspec_then `rhox` mp_tac) >> simp []) >>
  `CL_Semantics_WellDenoted L rho rest` by
    (qpat_assum `CL_SetTheory L` (fn th => mp_tac
       (Q.SPECL [`rho`,`vs ++ [x]`,`R`] (MATCH_MP CL_Model_wellDenoted_instSeq th))) >>
     `!a. MEM a vs ==> CL_Semantics_WellDenoted L rho a` by
       (qpat_assum `CL_SetTheory L` (fn th => mp_tac (Q.SPECL [`rho`,`vs`,`L1`]
          (MATCH_MP CL_Model_WellDenoted_mkAppN_args th))) >> simp []) >>
     simp [MEM_APPEND] >> metis_tac []) >>
  `CL_Semantics_WellDenoted L rho (CL_Verify_projNV (i + 1) x)` by
    (qpat_assum `CL_SetTheory L` (fn th => mp_tac
       (Q.SPECL [`w`,`i`,`rhop`,`rho`,`DROP nP ds`,`x`]
         (MATCH_MP CL_Model_wellDenoted_projNV_succ_fibre th))) >> simp []) >>
  qpat_x_assum `rest = CL_Term_Term_instSeq _ _ _` kall_tac >>
  qabbrev_tac `Fs = DROP nP ds` >>
  qabbrev_tac `e = CL_List_getD Fs i CL_Term_instInhabitedTerm` >>
  `!j ass. j < nF /\ CL_Semantics_SpineFit L rhop (TAKE j Fs) ass ==>
      L.Mem (CL_Semantics_interp L (CL_Semantics_consList ass rhop)
                        (CL_List_getD Fs j CL_Term_instInhabitedTerm))
         (CL_SetTheory_univ L (CL_Level_eval psi (CL_List_getD sorts j CL_Level_zero)))` by
    metis_tac [] >>
  simp [CL_Model_WellDenotedTy_def, CL_Semantics_projNV_interp] >>
  Cases_on `w = 0` >-
    (`CL_Semantics_interp L rho x = CL_SetTheory_pt L /\
      ?fs. CL_Semantics_SpineFit L rhop Fs fs` by metis_tac [CL_Model_fixFibre_zero_elim] >>
     `CL_Semantics_SpineFit L rhop (TAKE i Fs) (TAKE i fs) /\
      L.Mem (CL_List_getD fs i (CL_SetTheory_pt L))
            (CL_Semantics_interp L (CL_Semantics_consList (TAKE i fs) rhop) e)` by
        (simp [Abbr`e`] >> metis_tac [CL_Model_spineFit_prefix_next]) >>
     `LENGTH (TAKE i fs) = i` by metis_tac [CL_Model_spineFit_take_length, LESS_IMP_LESS_OR_EQ] >>
     `CL_Level_eval psi (CL_List_getD sorts i CL_Level_zero) = 0` by metis_tac [] >>
     `CL_Semantics_interp L (CL_Semantics_consList (REPLICATE i (CL_SetTheory_pt L)) rhop) e =
      CL_Semantics_interp L (CL_Semantics_consList (TAKE i fs) rhop) e` by
       (qpat_assum `CL_SetTheory L` (fn th => irule (Q.SPECL
          [`i`,`e`,`CL_Semantics_consList (REPLICATE i (CL_SetTheory_pt L)) rhop`,
           `CL_Semantics_consList (TAKE i fs) rhop`]
          (MATCH_MP CL_Model_interp_congr_lifts th))) >>
        conj_tac >-
          (qpat_assum `CL_SetTheory L` (fn th => mp_tac (Q.SPECL
             [`nP`,`nF`,`i`,`ds`,`sorts`,`psi`,`rhop`,`used`]
             (MATCH_MP CL_Model_free_of_diff th))) >>
           fs [Abbr`e`,Abbr`Fs`] >>
           disch_then (qspec_then `fs` mp_tac) >> simp []) >>
        metis_tac [CL_Model_consList_prefix_agree]) >>
     `L.Mem (CL_Semantics_interp L (CL_Semantics_consList (TAKE i fs) rhop) e)
         (CL_SetTheory_univ L 0)` by (fs [Abbr`e`] >> metis_tac []) >>
     `CL_List_getD fs i (CL_SetTheory_pt L) = CL_SetTheory_pt L` by
        metis_tac [CL_SetTheory_mem_univ_zero] >>
     simp [CL_SetTheory_Tower_dropS_pt, CL_SetTheory_Tower_projList_pt, CL_SetTheory_Tower_projS_pt] >>
     metis_tac [CL_SetTheory_IsTy_of_mem_univ]) >>
  `?fs. CL_Semantics_interp L rho x =
          CL_SetTheory_Tower_inj L 0 (CL_SetTheory_Tower_mkTower L (fs ++ [CL_SetTheory_pt L])) /\
        CL_Semantics_SpineFit L rhop Fs fs /\
        L.Mem (CL_SetTheory_Tower_mkTower L (fs ++ [CL_SetTheory_pt L]))
          (CL_SetTheory_Tower_towerSet L w (LENGTH (Fs ++ [CL_Semantics_idxEqAV []]))
             (CL_Semantics_teleOfFields L rhop (Fs ++ [CL_Semantics_idxEqAV []])))` by
    metis_tac [CL_Model_fixFibre_elim] >>
  `LENGTH fs = nF` by metis_tac [CL_Semantics_SpineFit_length_eq] >>
  `CL_Semantics_SpineFit L rhop (TAKE i Fs) (TAKE i fs)` by
     metis_tac [CL_Model_spineFit_prefix_next] >>
  `CL_SetTheory_IsTy L (CL_Semantics_interp L (CL_Semantics_consList (TAKE i fs) rhop) e)` by
     (simp [Abbr`e`] >> metis_tac [CL_SetTheory_IsTy_of_mem_univ]) >>
  `i < LENGTH (Fs ++ [CL_Semantics_idxEqAV []])` by simp [] >>
  `i <= LENGTH fs` by simp [] >>
  simp [CL_Model_projS_succ_inj, CL_Model_dropS_one_inj, CL_SetTheory_Tower_projList_mkTower_take] >>
  qpat_assum `CL_SetTheory L` (fn th => mp_tac (Q.SPECL
     [`w`,`Fs ++ [CL_Semantics_idxEqAV []]`,`rhop`,
      `CL_SetTheory_Tower_mkTower L (fs ++ [CL_SetTheory_pt L])`]
     (MATCH_MP CL_Semantics_projS_mem_teleOfFields th))) >>
  simp [] >> disch_then (qspec_then `i` mp_tac) >>
  simp [CL_SetTheory_Tower_projList_mkTower_take, Abbr`e`, CL_List_getD_def,
        CL_Option_getD_def, oEL_THM, EL_APPEND1]
QED
