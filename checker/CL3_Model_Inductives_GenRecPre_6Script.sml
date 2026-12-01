Theory CL3_Model_Inductives_GenRecPre_6
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_SetTheory_Derive_Pt CL_Semantics_Kit_1 CL_Semantics_Interp_1 CLT_Verify_Denote_VClosed CLT_Semantics_Interp
  CLT_SetTheory_Derive_Graphs CLT_SetTheory_Core CLT_SetTheory_Derive_TypeU
  CL3_Model_Inductives_BlockRecPreRun_1 CL3_Model_Inductives_BlockRecPreRun_2
  CL3_Model_Inductives_BlockRecPreRun_3 CL3_Model_Inductives_BlockRecPreRun_4
  CL3_Model_Inductives_BlockRecPreRun_5 CL3_Model_Inductives_BlockRecPreRun_6
  CL3_Model_Inductives_BlockRecPreRun_7 CL3_Model_Inductives_BlockRecPreRun_8
  CL3_Model_Inductives_BlockRecPreRun_9 CL3_Model_Inductives_BlockRecPreRun_10
  CL3_Model_Inductives_BlockRecPreRun_11 CL3_Model_Inductives_BlockRecPreRun_12
  CL3_Model_Inductives_BlockRecPreRun_13 CL3_Model_Inductives_BlockRecPreRun_14
  CL3_Model_Inductives_BlockRecPreRun_15 CL3_Model_Inductives_BlockRecPreRun_16
  CL3_Model_Inductives_BlockRecPreRun_17 CL3_Model_Inductives_ClassRecKit_1 CL3_Model_Inductives_ClassRecKit_2
  CL3_Model_Inductives_ClassRecKit_3 CL3_Model_Inductives_ClassRecKit_4 CL3_Model_Inductives_ClassRecKit_5
  CL3_Model_Inductives_ClassGenStep_1 CL3_Semantics_Tower_BlockRecTower_1 CL3_Semantics_Tower_BlockRecTower_2
  CL3_Semantics_Tower_BlockRecTower_3 CL3_Semantics_Tower_BlockRecTower_4 CL3_Semantics_Tower_BlockRecTower_5
  CL3_Semantics_Tower_BlockRecTower_6 CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
  CL3_Semantics_Tower_SumTower_1 CL3_Semantics_Tower_SumTower_2 CL3_Semantics_Tower_SumTower_3
  CL3_Semantics_Tower_SumTower_4 CL3_Semantics_Tower_SumTower_5 CL3_Semantics_Tower_SumTower_6
  CL3_Semantics_Tower_SumTower_7 CL3_Semantics_Tower_SumTower_8 CL3_Semantics_Tower_SumTower_9
  CL3_Semantics_Tower_SumTower_10 CL3_Semantics_Tower_SumTower_11 CL3_Semantics_Tower_SumTower_12
  CL3_Semantics_Tower_SumTower_13 CL3_Semantics_Tower_SumTower_14 CL3_Semantics_Tower_SumTower_15
  CL3_Semantics_Tower_SumTower_16 CL3_Semantics_Tower_SumTower_17 CL3_Semantics_Tower_SumTower_18
  CL3_Semantics_Tower_SumTower_19 CL3_Semantics_Tower_SumTower_20 CL3_Semantics_Tower_SumTower_21
  CL3_Semantics_Tower_SumTower_22 CL3_Semantics_Tower_SumTower_23 CL3_Semantics_Tower_SumTower_24
  CL3_Model_Inductives_GenRecAssembly_1 CL3_Model_Inductives_BlockRecGraph_1 CL3_SetModel_UnionRec_1
  CL3_Semantics_Tower_FixTower_1 CL3_Semantics_Tower_FixTower_2 CL3_Semantics_Tower_FixTower_3
  CL3_Semantics_Tower_FixTower_4 CL3_Semantics_Tower_FixTower_5 CL3_Semantics_Tower_FixTower_6
  CL3_Semantics_Tower_FixTower_7 CL3_Semantics_Tower_FixTower_8 CL3_Semantics_Tower_FixTower_9
  CL3_Semantics_Tower_FixTower_10 CL3_Model_Inductives_GenRecPre_1 CL3_Model_Inductives_GenRecPre_2
  CL3_Model_Inductives_GenRecPre_3 CL3_Model_Inductives_GenRecPre_4 CL3_Model_Inductives_GenRecPre_5
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.genHstepG  Model_Inductives_GenRecPre.lean:404 *)
Theorem CL_Model_genHstepG:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(KK:num) (rho:num -> 'V) (rP:num -> num) (nCt:num -> num) (rds:num -> CL_Term_Term list) (Is:'V list -> num -> 'V) (Cr:'V list -> num -> 'V) (tup:num -> 'V list -> 'V) (pdoms:num -> CL_Term_Term list) (fdoms:num -> num -> CL_Term_Term list) (ihd:num -> num -> (num # (CL_Term_Term list # (CL_Term_Term list # CL_Term_Term))) list) (uX:num -> num) (nIdxX:num -> num) (concl:num -> CL_Term_Term) (fit:'V list -> num -> 'V -> num -> 'V list -> bool) (injX:num -> num -> 'V list -> 'V) (es:num -> num -> CL_Term_Term list) (mk:num -> num -> CL_Term_Term) (motPos:num -> num) (minPos:num -> num -> num).
       (!(c:num). c < KK ==> LENGTH (pdoms c) = rP c) ==>
       (!(c:num). c < KK ==> LENGTH (rds c) = rP c + nIdxX c + 1) ==>
       (!(c:num). c < KK ==> motPos c < rP c) ==>
       (!(c:num). c < KK ==> (!(j:num). j < nCt c ==> minPos c j < rP c)) ==>
       (!(xs:'V list) (c:num) (i:'V).
          c < KK ==> L.Mem i (Is xs c) ==> CL_Semantics_SpineFit L rho (pdoms c) xs) ==>
       (!(c:num).
          c < KK ==>
          (!(xs:'V list) (is:'V list) (x:'V).
             LENGTH xs = rP c ==>
             CL_Semantics_SpineFit L rho (rds c) (xs ++ (is ++ [x])) ==>
             L.Mem (tup c is) (Is xs c) /\
             L.Mem x (CL_SetTheory_app L (Cr xs c) (tup c is)) /\
             CL_Semantics_isOfW L (uX c) (nIdxX c) (tup c is) = is)) ==>
       (!(c:num).
          c < KK ==>
          (!(j:num).
             j < nCt c ==>
             (!(xs:'V list) (i:'V) (fs:'V list).
                L.Mem i (Is xs c) ==>
                fit xs c i j fs ==>
                CL_Semantics_SpineFit L (CL_Semantics_consList xs rho) (fdoms c j) fs /\
                CL_Semantics_isOfW L (uX c) (nIdxX c) i =
                  MAP (CL_Semantics_interp L (CL_Semantics_consList (xs ++ fs) rho)) (es c j) /\
                LENGTH (MAP (CL_Semantics_interp L (CL_Semantics_consList (xs ++ fs) rho)) (es c j)) =
                  nIdxX c /\
                CL_Semantics_interp L (CL_Semantics_consList (xs ++ fs) rho) (mk c j) = injX c j fs))) ==>
       (!(c:num).
          c < KK ==>
          (!(j:num).
             j < nCt c ==>
             (!(xs:'V list) (fs:'V list).
                LENGTH xs = LENGTH (pdoms c) ==>
                CL_Semantics_SpineFit L rho (pdoms c ++ fdoms c j) (xs ++ fs) ==>
                (!(q:num # (CL_Term_Term list # (CL_Term_Term list # CL_Term_Term))).
                   MEM q (ihd c j) ==>
                   (!(bs:'V list).
                      CL_Semantics_SpineFit L (CL_Semantics_consList (xs ++ fs) rho) (FST (SND q)) bs ==>
                      FST q < KK /\
                      LENGTH xs = rP (FST q) /\
                      CL_Semantics_SpineFit L rho (rds (FST q))
                        (xs ++
                           (MAP
                              (CL_Semantics_interp L
                                 (CL_Semantics_consList bs (CL_Semantics_consList (xs ++ fs) rho)))
                              (FST (SND (SND q))) ++
                              [CL_Semantics_interp L
                                 (CL_Semantics_consList bs (CL_Semantics_consList (xs ++ fs) rho))
                                 (SND (SND (SND q)))]))))))) ==>
       (!(c:num).
          c < KK ==>
          (!(j:num).
             j < nCt c ==>
             (!(q:num # (CL_Term_Term list # (CL_Term_Term list # CL_Term_Term))).
                MEM q (ihd c j) ==> CL_Model_IhDatumBelow (LENGTH (pdoms c) + LENGTH (fdoms c j)) q))) ==>
       (!(c:num).
          c < KK ==>
          (!(xs:'V list) (zs:'V list) (x:'V).
             LENGTH xs = rP c ==>
             LENGTH zs = nIdxX c ==>
             CL_Semantics_interp L (CL_Semantics_consList (xs ++ (zs ++ [x])) rho) (concl c) =
               FOLDL (CL_SetTheory_app L) (CL_List_getD xs (motPos c) (CL_SetTheory_pt L)) (zs ++ [x]))) ==>
       (!(c:num).
          c < KK ==>
          (!(xs:'V list) (zs:'V list) (x:'V).
             CL_Semantics_SpineFit L rho (rds c) (xs ++ (zs ++ [x])) ==>
             CL_SetTheory_IsTy L
               (CL_Semantics_interp L (CL_Semantics_consList (xs ++ (zs ++ [x])) rho) (concl c)))) ==>
       (!(c:num).
          c < KK ==>
          (!(j:num).
             j < nCt c ==>
             (!(xs:'V list).
                CL_Semantics_SpineFit L rho (pdoms c) xs ==>
                (!(fs:'V list).
                   CL_Semantics_SpineFit L (CL_Semantics_consList xs rho) (fdoms c j) fs ==>
                   (!(hs:'V list).
                      LENGTH hs = LENGTH (ihd c j) ==>
                      (!(l:num) (q:num # (CL_Term_Term list # (CL_Term_Term list # CL_Term_Term))) (h:'V).
                         oEL l (ihd c j) = SOME q ==>
                         oEL l hs = SOME h ==>
                         L.Mem h
                           (CL_Semantics_interp L (CL_Semantics_consList (xs ++ fs) rho)
                              (CL_Model_genIhDomAV (LENGTH (pdoms c) + LENGTH (fdoms c j)) (motPos (FST q)) q))) ==>
                      L.Mem
                        (FOLDL (CL_SetTheory_app L) (CL_List_getD xs (minPos c j) (CL_SetTheory_pt L))
                           (fs ++ hs))
                        (FOLDL (CL_SetTheory_app L) (CL_List_getD xs (motPos c) (CL_SetTheory_pt L))
                           (MAP (CL_Semantics_interp L (CL_Semantics_consList (xs ++ fs) rho)) (es c j) ++
                              [CL_Semantics_interp L (CL_Semantics_consList (xs ++ fs) rho) (mk c j)]))))))) ==>
       (!(xs:'V list) (c:num).
          c < KK ==>
          (!(j:num).
             j < nCt c ==>
             (!(i:'V) (fs:'V list).
                L.Mem i (Is xs c) ==>
                fit xs c i j fs ==>
                (!(g:'V).
                   (!(v:'V).
                      L.Mem v
                        (CL_Model_graphPredG L Is Cr KK (CL_Model_genCallT L tup rho ihd) xs (c, (j, fs))) ==>
                      L.Mem (CL_SetTheory_app L g v) (CL_Model_blockRecMot L KK concl uX nIdxX rho xs v)) ==>
                   L.Mem
                     (CL_Semantics_interp L
                        (CL_Semantics_consList
                           (CL_Model_genIhvT L KK rho rP rds tup
                              (\(c1:num) (j1:num).
                                 MAP
                                   (CL_Model_genIhAV KK (LENGTH (pdoms c1))
                                      (LENGTH (pdoms c1) + LENGTH (fdoms c1 j1)))
                                   (ihd c1 j1))
                              xs
                              c
                              j
                              fs
                              g)
                           (CL_Semantics_consList (xs ++ fs) rho))
                        (CL_Model_genRb0 (LENGTH (pdoms c)) (minPos c j) (LENGTH (fdoms c j))
                           (LENGTH (ihd c j))))
                     (CL_Model_blockRecMot L KK concl uX nIdxX rho xs
                        (CL_SetTheory_tagged L c i (injX c j fs))))))))
Proof
  rpt strip_tac >>
  `CL_Semantics_SpineFit L rho (pdoms c) xs` by metis_tac [] >>
  `CL_Semantics_SpineFit L (CL_Semantics_consList xs rho) (fdoms c j) fs /\
   CL_Semantics_isOfW L (uX c) (nIdxX c) i =
     MAP (CL_Semantics_interp L (CL_Semantics_consList (xs ++ fs) rho)) (es c j) /\
   LENGTH (MAP (CL_Semantics_interp L (CL_Semantics_consList (xs ++ fs) rho)) (es c j)) = nIdxX c /\
   CL_Semantics_interp L (CL_Semantics_consList (xs ++ fs) rho) (mk c j) = injX c j fs` by
    (qpat_x_assum `!c. _ ==> !j. _ ==> !xs i fs. L.Mem _ _ ==> fit _ _ _ _ _ ==> _`
       (mp_tac o Q.SPEC `c`) >> simp [] >>
     disch_then (mp_tac o Q.SPEC `j`) >> simp [] >>
     disch_then (mp_tac o Q.SPECL [`xs`,`i`,`fs`]) >> simp []) >>
  `LENGTH xs = LENGTH (pdoms c)` by metis_tac [CL_Semantics_SpineFit_length_eq] >>
  `LENGTH fs = LENGTH (fdoms c j)` by metis_tac [CL_Semantics_SpineFit_length_eq] >>
  `CL_Semantics_SpineFit L rho (pdoms c ++ fdoms c j) (xs ++ fs)` by
    (irule CL_Semantics_SpineFit_append >> simp []) >>
  qabbrev_tac `D = LENGTH (pdoms c) + LENGTH (fdoms c j)` >>
  qabbrev_tac `frame = CL_Semantics_chainFrame KK (CL_Model_genFT L rho rP rds tup g) rho` >>
  qabbrev_tac `sig0 = CL_Semantics_consList (xs ++ fs) rho` >>
  qabbrev_tac `sig1 = CL_Semantics_consList (xs ++ fs) frame` >>
  `LENGTH (xs ++ fs) = D` by simp [Abbr `D`] >>
  `!k. k < D ==> sig1 k = sig0 k` by
    (rpt strip_tac >> qunabbrev_tac `sig1` >> qunabbrev_tac `sig0` >>
     metis_tac [CL_Semantics_consList_getD_of_lt]) >>
  `!q. MEM q (ihd c j) ==>
     L.Mem (CL_Semantics_interp L sig1 (CL_Model_genIhAV KK (LENGTH (pdoms c)) D q))
       (CL_Semantics_interp L sig0 (CL_Model_genIhDomAV D (motPos (FST q)) q))` by
    (rpt strip_tac >>
     `CL_Model_IhDatumBelow D q` by
       (simp [Abbr `D`] >> metis_tac []) >>
     pop_assum (strip_assume_tac o REWRITE_RULE [CL_Model_IhDatumBelow_def]) >>
     (* Fix the data and the two environments at an arbitrary call spine. *)
     qabbrev_tac `t = FST q` >>
     qabbrev_tac `tl = FST (SND q)` >>
     qabbrev_tac `args = FST (SND (SND q))` >>
     qabbrev_tac `major = SND (SND (SND q))` >>
     PURE_REWRITE_TAC [CL_Model_genIhAV_def, CL_Model_genIhDomAV_def] >> markerLib.REABBREV_TAC >>
     irule CL_Model_lamTower_mem_piTower >>
     ASM_REWRITE_TAC [] >>
     `!bs. CL_Semantics_SpineFit L sig0 tl bs ==>
         t < KK /\ LENGTH xs = rP t /\
         CL_Semantics_SpineFit L rho (rds t)
           (xs ++ (MAP (CL_Semantics_interp L (CL_Semantics_consList bs sig0)) args ++
                   [CL_Semantics_interp L (CL_Semantics_consList bs sig0) major]))` by
       (simp [Abbr `sig0`, Abbr `t`, Abbr `tl`, Abbr `args`, Abbr `major`] >> rpt strip_tac >>
        qpat_x_assum `!c. _ ==> !j. _ ==> !xs fs. LENGTH _ = _ ==> _`
          (mp_tac o Q.SPEC `c`) >> simp [] >>
        disch_then (mp_tac o Q.SPEC `j`) >> simp [] >>
        disch_then (mp_tac o Q.SPECL [`xs`,`fs`]) >> simp [] >>
        disch_then (mp_tac o Q.SPEC `q`) >> simp [] >>
        disch_then (mp_tac o Q.SPEC `bs`) >> simp []) >>
     `!bs. CL_Semantics_SpineFit L sig0 tl bs ==> LENGTH bs = LENGTH tl` by
       metis_tac [CL_Semantics_SpineFit_length_eq] >>
     `!bs. CL_Semantics_SpineFit L sig0 tl bs ==>
         CL_Semantics_interp L (CL_Semantics_consList bs sig0)
           (CL_Term_Term_bvar (D + LENGTH tl - 1 - motPos t)) =
         CL_List_getD xs (motPos t) (CL_SetTheory_pt L)` by
       (rpt strip_tac >>
        `LENGTH bs = LENGTH tl /\ t < KK /\ LENGTH xs = rP t` by metis_tac [] >>
        `motPos t < LENGTH xs` by metis_tac [] >>
        `D + LENGTH tl - 1 - motPos t = LENGTH (fs ++ bs) + LENGTH xs - 1 - motPos t` by
          (qpat_x_assum `LENGTH (xs ++ fs) = D` (SUBST1_TAC o SYM) >>
           qpat_x_assum `LENGTH bs = LENGTH tl` (SUBST1_TAC o SYM) >>
           SIMP_TAC bool_ss [LENGTH_APPEND] >> DECIDE_TAC) >>
        pop_assum SUBST1_TAC >> qunabbrev_tac `sig0` >>
        qpat_x_assum `CL_SetTheory L` (fn h =>
          PURE_REWRITE_TAC [MATCH_MP CL_Semantics_interp_bvar h,
                            GSYM CL_Semantics_consList_append, GSYM APPEND_ASSOC] >> ASSUME_TAC h) >>
        irule CL_Model_consList_prefix_getD >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
     `!bs. CL_Semantics_SpineFit L sig0 tl bs ==>
         CL_Semantics_interp L (CL_Semantics_consList bs sig0)
           (CL_Term_Term_mkAppN (CL_Term_Term_bvar (D + LENGTH tl - 1 - motPos t)) (args ++ [major])) =
         CL_Semantics_interp L
           (CL_Semantics_consList (xs ++ (MAP (CL_Semantics_interp L (CL_Semantics_consList bs sig0)) args ++
                                         [CL_Semantics_interp L (CL_Semantics_consList bs sig0) major])) rho)
           (concl t)` by
       (rpt strip_tac >>
        qpat_x_assum `!bs. _ ==> t < KK /\ _` (mp_tac o Q.SPEC `bs`) >> ASM_SIMP_TAC bool_ss [] >> strip_tac >>
        `LENGTH args = nIdxX t` by
          (drule_all CL_Semantics_SpineFit_length_eq >>
           `LENGTH (rds t) = rP t + nIdxX t + 1` by metis_tac [] >>
           simp [LENGTH_APPEND] >> decide_tac) >>
        ASM_SIMP_TAC bool_ss [CL_Semantics_interp_mkAppN, GSYM FOLDL_MAP, MAP_APPEND, MAP, LENGTH_MAP] >> CONV_TAC (DEPTH_CONV ETA_CONV) >> REFL_TAC) >>
     rpt conj_tac
     >- (rpt strip_tac >> metis_tac [])
     >- (rpt strip_tac >>
         qpat_x_assum `!bs. _ ==> t < KK /\ _` (mp_tac o Q.SPEC `bs`) >>
         ASM_SIMP_TAC bool_ss [] >> strip_tac >>
         qabbrev_tac `env0 = CL_Semantics_consList bs sig0` >>
         qabbrev_tac `env1 = CL_Semantics_consList bs sig1` >>
         qabbrev_tac `zs = MAP (CL_Semantics_interp L env0) args` >>
         qabbrev_tac `x = CL_Semantics_interp L env0 major` >>
         `LENGTH bs = LENGTH tl` by metis_tac [] >>
         `!k. k < D + LENGTH tl ==> env1 k = env0 k` by
           (qunabbrev_tac `env0` >> qunabbrev_tac `env1` >>
            qpat_x_assum `LENGTH bs = LENGTH tl` (fn h => PURE_REWRITE_TAC [GSYM h]) >>
            rpt strip_tac >> irule CL_Model_consList_congr_below >> qexists_tac `D` >> simp []) >>
         `!e. MEM e (args ++ [major]) ==>
               CL_Semantics_interp L env1 e = CL_Semantics_interp L env0 e` by
           (rpt strip_tac >>
            irule CL_Semantics_interp_congr_below >> simp [] >>
            qexists_tac `D + LENGTH tl` >> metis_tac []) >>
         `MAP (CL_Semantics_interp L env1) (args ++ [major]) = zs ++ [x]` by
           (`MAP (CL_Semantics_interp L env1) (args ++ [major]) =
             MAP (CL_Semantics_interp L env0) (args ++ [major])` by
               (irule MAP_CONG >> simp []) >>
            pop_assum SUBST1_TAC >> simp [Abbr `zs`, Abbr `x`, MAP_APPEND]) >>
         `env1 (D + LENGTH tl + (KK - 1 - t)) = CL_Model_genFT L rho rP rds tup g t` by
           (`D + LENGTH tl + (KK - 1 - t) = (KK - 1 - t) + LENGTH ((xs ++ fs) ++ bs)` by
              (SIMP_TAC bool_ss [LENGTH_APPEND] >>
               qpat_x_assum `LENGTH (xs ++ fs) = D` (ASSUME_TAC o SIMP_RULE bool_ss [LENGTH_APPEND]) >>
               DECIDE_TAC) >>
            pop_assum SUBST1_TAC >>
            qunabbrev_tac `env1` >> qunabbrev_tac `sig1` >> qunabbrev_tac `frame` >>
            qpat_x_assum `CL_SetTheory L` (fn h =>
              ASM_SIMP_TAC bool_ss [GSYM CL_Semantics_consList_append,
                    CL_Semantics_consList_apply_add, MATCH_MP CL_Semantics_chainFrame_apply h])) >>
         `MAP (CL_Semantics_interp L env1)
            (CL_Semantics_prefVarsAV (LENGTH (pdoms c)) (D - LENGTH (pdoms c) + LENGTH tl)) = xs` by
           (`D - LENGTH (pdoms c) + LENGTH tl = LENGTH (fs ++ bs)` by
              (simp [LENGTH_APPEND, Abbr `D`] >> decide_tac) >>
            pop_assum SUBST1_TAC >> qunabbrev_tac `env1` >> qunabbrev_tac `sig1` >>
            ASM_SIMP_TAC bool_ss [GSYM CL_Semantics_consList_append, GSYM APPEND_ASSOC,
                  CL_Semantics_interp_prefVarsAV]) >>
         `FOLDL (CL_SetTheory_app L) (CL_Model_genFT L rho rP rds tup g t) (xs ++ (zs ++ [x])) =
            CL_SetTheory_app L g (CL_SetTheory_tagged L t (tup t zs) x)` by
           (ASM_SIMP_TAC bool_ss [CL_Model_genFT_def, CL_Semantics_lamTowerA_fold, CL_Semantics_idxOf_split,
                  CL_Semantics_majOf_split, APPEND]) >>
         `CL_Model_genIhCallAt L rho ihd xs c j fs t zs x` by
           (simp [CL_Model_genIhCallAt_def] >> qexists_tac `q` >>
            simp [Abbr `t`, Abbr `zs`, Abbr `x`, Abbr `env0`, Abbr `sig0`,
                  Abbr `args`, Abbr `major`, Abbr `tl`] >> qexists_tac `bs` >> simp []) >>
         `L.Mem (tup t zs) (Is xs t) /\
          L.Mem x (CL_SetTheory_app L (Cr xs t) (tup t zs)) /\
          CL_Semantics_isOfW L (uX t) (nIdxX t) (tup t zs) = zs` by
           (qpat_x_assum `!c. _ ==> !xs is x. _ ==> _ ==> L.Mem _ _ /\ _`
              (mp_tac o Q.SPEC `t`) >> ASM_SIMP_TAC bool_ss [] >> disch_then (mp_tac o Q.SPECL [`xs`,`zs`,`x`]) >> ASM_SIMP_TAC bool_ss []) >>
         `L.Mem (CL_SetTheory_tagged L t (tup t zs) x)
            (CL_Model_graphPredG L Is Cr KK (CL_Model_genCallT L tup rho ihd) xs (c,(j,fs)))` by
           (simp [CL_Model_mem_graphPredG, CL_SetTheory_tagged_mem_unionSet, CL_Model_genCallT_iff] >>
            metis_tac []) >>
         `CL_Semantics_interp L env1
           (CL_Term_Term_mkAppN (CL_Term_Term_bvar (D + LENGTH tl + (KK - 1 - t)))
             (CL_Semantics_prefVarsAV (LENGTH (pdoms c)) (D - LENGTH (pdoms c) + LENGTH tl) ++
               (args ++ [major]))) = CL_SetTheory_app L g (CL_SetTheory_tagged L t (tup t zs) x)` by
           (qpat_x_assum `CL_SetTheory L` (fn h =>
              SIMP_TAC bool_ss [MATCH_MP CL_Semantics_interp_mkAppN h, GSYM FOLDL_MAP,
                                MATCH_MP CL_Semantics_interp_bvar h]) >>
            CONV_TAC (DEPTH_CONV ETA_CONV) >> ONCE_REWRITE_TAC [MAP_APPEND] >>
            qpat_x_assum `MAP _ (CL_Semantics_prefVarsAV _ _) = xs` SUBST1_TAC >>
            qpat_x_assum `MAP _ (args ++ [major]) = zs ++ [x]` SUBST1_TAC >>
            qpat_x_assum `env1 _ = CL_Model_genFT _ _ _ _ _ _ _` SUBST1_TAC >>
            first_assum ACCEPT_TAC) >>
         `rP t = LENGTH (pdoms c)` by metis_tac [] >>
         pop_assum SUBST1_TAC >>
         qpat_x_assum `CL_Semantics_interp L env1 (CL_Term_Term_mkAppN _ _) = _` SUBST1_TAC >>
         qpat_x_assum `L.Mem (CL_SetTheory_tagged L t (tup t zs) x) (CL_Model_graphPredG _ _ _ _ _ _ _)`
           (fn hp => qpat_x_assum `!v. L.Mem v (CL_Model_graphPredG _ _ _ _ _ _ _) ==> _`
             (fn hg => mp_tac (MATCH_MP hg hp))) >>
         qunabbrev_tac `env0` >> qunabbrev_tac `zs` >> qunabbrev_tac `x` >>
         ASM_SIMP_TAC bool_ss [CL_Model_blockRecMot_tagged])
     >- (qexists_tac `D` >> simp [])) >>
  qabbrev_tac `hs = CL_Model_genIhvT L KK rho rP rds tup
       (\c1 j1. MAP (CL_Model_genIhAV KK (LENGTH (pdoms c1))
                (LENGTH (pdoms c1) + LENGTH (fdoms c1 j1))) (ihd c1 j1)) xs c j fs g` >>
  `hs = MAP (\q. CL_Semantics_interp L sig1 (CL_Model_genIhAV KK (LENGTH (pdoms c)) D q)) (ihd c j)` by
    simp [Abbr `hs`, Abbr `D`, Abbr `sig1`, Abbr `frame`, CL_Model_genIhvT_def, MAP_MAP_o, o_DEF] >>
  `LENGTH hs = LENGTH (ihd c j)` by simp [] >>
  `!l q h. oEL l (ihd c j) = SOME q ==> oEL l hs = SOME h ==>
     L.Mem h (CL_Semantics_interp L sig0 (CL_Model_genIhDomAV D (motPos (FST q)) q))` by
    (rpt strip_tac >> fs [oEL_EQ_EL, EL_MAP] >> metis_tac [EL_MEM]) >>
  `LENGTH xs = rP c /\ minPos c j < LENGTH xs /\ minPos c j < rP c` by metis_tac [] >>
  `CL_Semantics_interp L (CL_Semantics_consList hs sig0)
      (CL_Model_genRb0 (LENGTH (pdoms c)) (minPos c j) (LENGTH (fdoms c j)) (LENGTH (ihd c j))) =
      FOLDL (CL_SetTheory_app L) (CL_List_getD xs (minPos c j) (CL_SetTheory_pt L)) (fs ++ hs)` by
    (qpat_x_assum `hs = MAP _ _` kall_tac >>
     qpat_x_assum `CL_SetTheory L` (fn h =>
       mp_tac (Q.SPECL [`rho`,`xs`,`fs`,`hs`,`minPos (c:num) (j:num)`] (MATCH_MP CL_Model_interp_genRb0 h))) >>
     simp [Abbr `sig0`]) >>
  pop_assum SUBST1_TAC >>
  qpat_x_assum `hs = MAP _ _` kall_tac >>
  qunabbrev_tac `sig0` >> qunabbrev_tac `D` >>
  ASM_SIMP_TAC bool_ss [CL_Model_blockRecMot_tagged] >>
  qpat_x_assum `!c. _ ==> !j. _ ==> !xs. CL_Semantics_SpineFit _ _ _ _ ==> _`
     (mp_tac o Q.SPEC `c`) >> ASM_SIMP_TAC bool_ss [] >>
  disch_then (mp_tac o Q.SPEC `j`) >> ASM_SIMP_TAC bool_ss [] >>
  disch_then (mp_tac o Q.SPEC `xs`) >> ASM_SIMP_TAC bool_ss [] >>
  disch_then (mp_tac o Q.SPEC `fs`) >> ASM_SIMP_TAC bool_ss [] >>
  disch_then (mp_tac o Q.SPEC `hs`) >> ASM_SIMP_TAC bool_ss [] >>
  metis_tac []
QED
