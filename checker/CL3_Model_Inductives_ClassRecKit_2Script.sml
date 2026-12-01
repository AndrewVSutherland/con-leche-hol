Theory CL3_Model_Inductives_ClassRecKit_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_Semantics_Interp CLT_Semantics_Tower_TowerKit
  CLT_SetTheory_Core CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_Pt CLT_SetTheory_Derive_Univ
  CLT_Term_Subst CLT_Term_Syntax CLT_Verify_Denote_VClosed CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM
  CL_T3TeleS CL_T3Triple CL3_Model_Inductives_BlockRecGraph_1 CL3_Model_Inductives_BlockRecPreRun_1
  CL3_Model_Inductives_BlockRecPreRun_2 CL3_Model_Inductives_BlockRecPreRun_3
  CL3_Model_Inductives_BlockRecPreRun_4 CL3_Model_Inductives_BlockRecPreRun_5
  CL3_Model_Inductives_BlockRecPreRun_6 CL3_Model_Inductives_BlockRecPreRun_7
  CL3_Model_Inductives_BlockRecPreRun_8 CL3_Model_Inductives_BlockRecPreRun_9
  CL3_Model_Inductives_BlockRecPreRun_10 CL3_Model_Inductives_BlockRecPreRun_11
  CL3_Model_Inductives_BlockRecPreRun_12 CL3_Model_Inductives_BlockRecPreRun_13
  CL3_Model_Inductives_BlockRecPreRun_14 CL3_Model_Inductives_BlockRecPreRun_15
  CL3_Model_Inductives_BlockRecPreRun_16 CL3_Model_Inductives_BlockRecPreRun_17
  CL3_Semantics_Tower_BlockRecTower_1 CL3_Semantics_Tower_BlockRecTower_2 CL3_Semantics_Tower_BlockRecTower_3
  CL3_Semantics_Tower_BlockRecTower_4 CL3_Semantics_Tower_BlockRecTower_5 CL3_Semantics_Tower_BlockRecTower_6
  CL3_Semantics_Tower_FixTower_1 CL3_Semantics_Tower_FixTower_2 CL3_Semantics_Tower_FixTower_3
  CL3_Semantics_Tower_FixTower_4 CL3_Semantics_Tower_FixTower_5 CL3_Semantics_Tower_FixTower_6
  CL3_Semantics_Tower_FixTower_7 CL3_Semantics_Tower_FixTower_8 CL3_Semantics_Tower_FixTower_9
  CL3_Semantics_Tower_FixTower_10 CL3_Semantics_Tower_SumTower_1 CL3_Semantics_Tower_SumTower_2
  CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4 CL3_Semantics_Tower_SumTower_5
  CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7 CL3_Semantics_Tower_SumTower_8
  CL3_Semantics_Tower_SumTower_9 CL3_Semantics_Tower_SumTower_10 CL3_Semantics_Tower_SumTower_11
  CL3_Semantics_Tower_SumTower_12 CL3_Semantics_Tower_SumTower_13 CL3_Semantics_Tower_SumTower_14
  CL3_Semantics_Tower_SumTower_15 CL3_Semantics_Tower_SumTower_16 CL3_Semantics_Tower_SumTower_17
  CL3_Semantics_Tower_SumTower_18 CL3_Semantics_Tower_SumTower_19 CL3_Semantics_Tower_SumTower_20
  CL3_Semantics_Tower_SumTower_21 CL3_Semantics_Tower_SumTower_22 CL3_Semantics_Tower_SumTower_23
  CL3_Semantics_Tower_SumTower_24 CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
  CL_SetTheory_Derive_Sep_1 CL_SetTheory_Derive_Graphs_2
  CL3_SetModel_UnionRec_1 CL3_SetModel_GraphRec_1 CL3_SetModel_GraphRec_2 CL3_Model_Inductives_ClassRecKit_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

fun set_then tac th = qpat_assum ‘CL_SetTheory L’ (fn h => tac (MATCH_MP th h));


Theorem graphKitR_ok[local]:
  !(L:'V CL_SetTheory_ops). CL_SetTheory L ==>
    (!(ell:num) (KK:num) (rho:num -> 'V) (nCt:num -> num) (concl:num -> CL_Term_Term) (Rb0:num -> num -> CL_Term_Term) (ihv:'V list -> num -> num -> 'V list -> 'V -> 'V list) (call:'V list -> num -> num -> 'V list -> 'V -> bool) (Is:'V list -> num -> 'V) (Cr:'V list -> num -> 'V) (injX:num -> num -> 'V list -> 'V) (uX:num -> num) (nIdxX:num -> num) (fit:'V list -> num -> 'V -> num -> 'V list -> bool).
       (!(xs:'V list) (c:num).
          c < KK ==>
          (!(i:'V).
             L.Mem i (Is xs c) ==>
             (!(x:'V).
                L.Mem x (CL_SetTheory_app L (Cr xs c) i) ==>
                L.Mem
                  (CL_Semantics_interp L
                     (CL_Semantics_consList (xs ++ (CL_Semantics_isOfW L (uX c) (nIdxX c) i ++ [x])) rho)
                     (concl c))
                  (CL_SetTheory_univ L ell)))) ==>
       (!(xs:'V list) (c:num).
          c < KK ==>
          (!(j:num).
             j < nCt c ==>
             (!(i:'V) (fs:'V list).
                L.Mem i (Is xs c) ==>
                fit xs c i j fs ==>
                (!(g:'V).
                   (!(v:'V).
                      L.Mem v (CL_Model_graphPredG L Is Cr KK call xs (c, (j, fs))) ==>
                      L.Mem (CL_SetTheory_app L g v) (CL_Model_blockRecMot L KK concl uX nIdxX rho xs v)) ==>
                   L.Mem
                     (CL_Semantics_interp L
                        (CL_Semantics_consList (ihv xs c j fs g) (CL_Semantics_consList (xs ++ fs) rho))
                        (Rb0 c j))
                     (CL_Model_blockRecMot L KK concl uX nIdxX rho xs
                        (CL_SetTheory_tagged L c i (injX c j fs))))))) ==>
       (!(xs:'V list) (u:'V).
          L.Mem u (CL_SetTheory_unionSet L KK (Is xs) (Cr xs)) ==>
          (!(e:num # (num # 'V list)) (e':num # (num # 'V list)).
             CL_Model_graphDecG L Is injX nCt KK fit xs u e ==>
             CL_Model_graphDecG L Is injX nCt KK fit xs u e' ==>
             e = e' \/
             (!(v:'V) (v':'V).
                L.Mem v (CL_Model_blockRecMot L KK concl uX nIdxX rho xs u) ==>
                L.Mem v' (CL_Model_blockRecMot L KK concl uX nIdxX rho xs u) ==>
                v = v'))) ==>
       (!(xs:'V list) (P:'V -> bool).
          (!(u:'V).
             L.Mem u (CL_SetTheory_unionSet L KK (Is xs) (Cr xs)) ==>
             (?(e:num # (num # 'V list)).
                CL_Model_graphDecG L Is injX nCt KK fit xs u e /\
                (!(v:'V). L.Mem v (CL_Model_graphPredG L Is Cr KK call xs e) ==> P v)) ==>
             P u) ==>
          (!(u:'V). L.Mem u (CL_SetTheory_unionSet L KK (Is xs) (Cr xs)) ==> P u)) ==>
       !xs. CL_SetTheory_GraphRecKit L ell (CL_SetTheory_unionSet L KK (Is xs) (Cr xs))
         (CL_Model_graphDecG L Is injX nCt KK fit xs)
         (CL_Model_graphPredG L Is Cr KK call xs)
         (CL_Model_blockRecMot L KK concl uX nIdxX rho xs)
         (CL_Model_blockGraphStep L rho Rb0 ihv xs))
Proof
  rpt strip_tac >>
  ‘!d. CL_SetTheory_Subset L (CL_Model_graphPredG L Is Cr KK call xs d)
         (CL_SetTheory_unionSet L KK (Is xs) (Cr xs))’ by
    simp [CL_Model_graphPredG_def, CL_SetTheory_sep_subset] >>
  ‘!u. L.Mem u (CL_SetTheory_unionSet L KK (Is xs) (Cr xs)) ==>
       L.Mem (CL_Model_blockRecMot L KK concl uX nIdxX rho xs u)
         (CL_SetTheory_univ L ell)’ by
    (set_then (qspecl_then [‘KK’,‘ell’,‘concl’,‘uX’,‘nIdxX’,‘rho’,‘xs’,‘Is xs’,‘Cr xs’] mp_tac)
       CL_Model_blockRecMot_mem_univ >> simp []) >>
  rewrite_tac [CL_SetTheory_GraphRecKit_def] >> rpt conj_tac
  >- simp []
  >- first_assum ACCEPT_TAC
  >- (rpt (gen_tac ORELSE disch_tac) >>
      ‘!v. L.Mem v (CL_Model_graphPredG L Is Cr KK call xs d) ==>
           L.Mem (CL_SetTheory_app L g v) (CL_Model_blockRecMot L KK concl uX nIdxX rho xs v)’ by
        (rpt strip_tac >>
         ‘L.Mem v (CL_SetTheory_unionSet L KK (Is xs) (Cr xs))’ by
           (qpat_assum ‘!d. CL_SetTheory_Subset L _ _’
             (qspec_then ‘d’ (fn th => qspec_then ‘v’ mp_tac (REWRITE_RULE [CL_SetTheory_Subset_def] th))) >>
            simp []) >>
         set_then (qspecl_then [‘ell’,‘CL_SetTheory_unionSet L KK (Is xs) (Cr xs)’,
           ‘CL_Model_graphDecG L Is injX nCt KK fit xs’,‘CL_Model_graphPredG L Is Cr KK call xs’,
           ‘CL_Model_blockRecMot L KK concl uX nIdxX rho xs’,‘CL_Model_blockGraphStep L rho Rb0 ihv xs’] mp_tac)
           CL_SetTheory_gGraph_mem_B >>
         impl_tac >- first_assum ACCEPT_TAC >>
         impl_tac >- simp [] >>
         disch_then (qspecl_then [‘v’,‘CL_SetTheory_app L g v’] mp_tac) >>
         impl_tac >- first_assum ACCEPT_TAC >>
         impl_tac >- (
           qpat_assum ‘L.Mem g (CL_SetTheory_piSet L _ _)’
             (fn h => set_then (fn t => qspec_then ‘v’ mp_tac (MATCH_MP t h)) CL_SetTheory_app_mem_of_mem_piSet) >>
           simp []) >>
         simp []) >>
      qpat_x_assum ‘CL_Model_graphDecG L Is injX nCt KK fit xs u d’
        (strip_assume_tac o REWRITE_RULE [CL_Model_graphDecG_def]) >>
      qpat_x_assum ‘u = CL_SetTheory_tagged L _ _ _’ SUBST_ALL_TAC >>
      qpat_x_assum ‘!xs c. c < KK ==> !j. j < nCt c ==> !i fs. _’
        (qspecl_then [‘xs’,‘FST d’] mp_tac) >>
      impl_tac >- first_assum ACCEPT_TAC >>
      disch_then (qspec_then ‘FST (SND d)’ mp_tac) >>
      impl_tac >- first_assum ACCEPT_TAC >>
      disch_then (qspecl_then [‘i’,‘SND (SND d)’] mp_tac) >>
      impl_tac >- first_assum ACCEPT_TAC >>
      impl_tac >- first_assum ACCEPT_TAC >>
      disch_then (qspec_then ‘g’ mp_tac) >>
      simp [CL_Model_blockGraphStep_def, PAIR])
  >- (qpat_x_assum ‘!xs u. L.Mem u _ ==> !e e'. _’ (qspec_then ‘xs’ ACCEPT_TAC))
  >- (first_assum (qspec_then ‘xs’ ACCEPT_TAC))
QED

(* Lean: ConLeche.Model.graphRecPre_coreR  Model_Inductives_ClassRecKit.lean:131 *)
Theorem CL_Model_graphRecPre_coreR:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(ell:num) (KK:num) (rho:num -> 'V) (nCt:num -> num) (rP:num -> num) (concl:num -> CL_Term_Term) (pdoms:num -> CL_Term_Term list) (fdoms:num -> num -> CL_Term_Term list) (Rb0:num -> num -> CL_Term_Term) (ihv:'V list -> num -> num -> 'V list -> 'V -> 'V list) (call:'V list -> num -> num -> 'V list -> 'V -> bool) (es:num -> num -> CL_Term_Term list) (ihs:num -> num -> CL_Term_Term list) (mk:num -> num -> CL_Term_Term) (rds:num -> CL_Term_Term list) (RecTy:num -> CL_Term_Term) (Is:'V list -> num -> 'V) (Cr:'V list -> num -> 'V) (injX:num -> num -> 'V list -> 'V) (uX:num -> num) (nIdxX:num -> num) (tupX:num -> 'V list -> 'V) (fit:'V list -> num -> 'V -> num -> 'V list -> bool).
       (!(c:num). c < KK ==> RecTy c = CL_Semantics_mkPisAV (rds c) (concl c)) ==>
       (!(c:num). c < KK ==> LENGTH (pdoms c) = rP c) ==>
       (!(c:num).
          c < KK ==>
          (!(ys:'V list).
             CL_Semantics_SpineFit L rho (rds c) ys ==>
             LENGTH (CL_Semantics_prefOf (rP c) ys) = rP c /\
             ys =
               CL_Semantics_prefOf (rP c) ys ++ (CL_Semantics_idxOf (rP c) ys ++ [CL_Semantics_majOf L ys]) /\
             L.Mem (tupX c (CL_Semantics_idxOf (rP c) ys)) (Is (CL_Semantics_prefOf (rP c) ys) c) /\
             L.Mem (CL_Semantics_majOf L ys)
               (CL_SetTheory_app L (Cr (CL_Semantics_prefOf (rP c) ys) c)
                  (tupX c (CL_Semantics_idxOf (rP c) ys))))) ==>
       (!(c:num).
          c < KK ==>
          (!(ys:'V list).
             CL_Semantics_SpineFit L rho (rds c) ys ==>
             CL_Model_blockRecMot L KK concl uX nIdxX rho (CL_Semantics_prefOf (rP c) ys)
               (CL_SetTheory_tagged L c (tupX c (CL_Semantics_idxOf (rP c) ys)) (CL_Semantics_majOf L ys)) =
               CL_Semantics_interp L (CL_Semantics_consList ys rho) (concl c))) ==>
       (!(xs:'V list) (c:num).
          c < KK ==>
          (!(i:'V).
             L.Mem i (Is xs c) ==>
             (!(x:'V).
                L.Mem x (CL_SetTheory_app L (Cr xs c) i) ==>
                L.Mem
                  (CL_Semantics_interp L
                     (CL_Semantics_consList (xs ++ (CL_Semantics_isOfW L (uX c) (nIdxX c) i ++ [x])) rho)
                     (concl c))
                  (CL_SetTheory_univ L ell)))) ==>
       (!(xs:'V list) (c:num).
          c < KK ==>
          (!(j:num).
             j < nCt c ==>
             (!(i:'V) (fs:'V list).
                L.Mem i (Is xs c) ==>
                fit xs c i j fs ==>
                (!(g:'V).
                   (!(v:'V).
                      L.Mem v (CL_Model_graphPredG L Is Cr KK call xs (c, (j, fs))) ==>
                      L.Mem (CL_SetTheory_app L g v) (CL_Model_blockRecMot L KK concl uX nIdxX rho xs v)) ==>
                   L.Mem
                     (CL_Semantics_interp L
                        (CL_Semantics_consList (ihv xs c j fs g) (CL_Semantics_consList (xs ++ fs) rho))
                        (Rb0 c j))
                     (CL_Model_blockRecMot L KK concl uX nIdxX rho xs
                        (CL_SetTheory_tagged L c i (injX c j fs))))))) ==>
       (!(xs:'V list) (u:'V).
          L.Mem u (CL_SetTheory_unionSet L KK (Is xs) (Cr xs)) ==>
          (!(e:num # (num # 'V list)) (e':num # (num # 'V list)).
             CL_Model_graphDecG L Is injX nCt KK fit xs u e ==>
             CL_Model_graphDecG L Is injX nCt KK fit xs u e' ==>
             e = e' \/
             (!(v:'V) (v':'V).
                L.Mem v (CL_Model_blockRecMot L KK concl uX nIdxX rho xs u) ==>
                L.Mem v' (CL_Model_blockRecMot L KK concl uX nIdxX rho xs u) ==>
                v = v'))) ==>
       (!(xs:'V list) (P:'V -> bool).
          (!(u:'V).
             L.Mem u (CL_SetTheory_unionSet L KK (Is xs) (Cr xs)) ==>
             (?(e:num # (num # 'V list)).
                CL_Model_graphDecG L Is injX nCt KK fit xs u e /\
                (!(v:'V). L.Mem v (CL_Model_graphPredG L Is Cr KK call xs e) ==> P v)) ==>
             P u) ==>
          (!(u:'V). L.Mem u (CL_SetTheory_unionSet L KK (Is xs) (Cr xs)) ==> P u)) ==>
       (!(a:num -> 'V).
          (!(c:num). c < KK ==> L.Mem (a c) (CL_Semantics_interp L rho (RecTy c))) ==>
          (!(c:num).
             c < KK ==>
             (!(j:num).
                j < nCt c ==>
                (!(xs:'V list) (fs:'V list).
                   LENGTH xs = LENGTH (pdoms c) ==>
                   CL_Semantics_SpineFit L (CL_Semantics_chainFrame KK a rho) (pdoms c ++ fdoms c j)
                     (xs ++ fs) ==>
                   CL_Semantics_SpineFit L rho (rds c)
                     (xs ++
                        (MAP
                           (CL_Semantics_interp L
                              (CL_Semantics_consList (xs ++ fs) (CL_Semantics_chainFrame KK a rho)))
                           (es c j) ++
                           [CL_Semantics_interp L
                              (CL_Semantics_consList (xs ++ fs) (CL_Semantics_chainFrame KK a rho))
                              (mk c j)])))))) ==>
       (!(a:num -> 'V).
          (!(c:num). c < KK ==> L.Mem (a c) (CL_Semantics_interp L rho (RecTy c))) ==>
          (!(c:num).
             c < KK ==>
             (!(j:num).
                j < nCt c ==>
                (!(xs:'V list) (fs:'V list).
                   LENGTH xs = LENGTH (pdoms c) ==>
                   CL_Semantics_SpineFit L (CL_Semantics_chainFrame KK a rho) (pdoms c ++ fdoms c j)
                     (xs ++ fs) ==>
                   fit xs c
                     (tupX c
                        (MAP
                           (CL_Semantics_interp L
                              (CL_Semantics_consList (xs ++ fs) (CL_Semantics_chainFrame KK a rho)))
                           (es c j)))
                     j
                     fs /\
                   CL_Semantics_interp L
                     (CL_Semantics_consList (xs ++ fs) (CL_Semantics_chainFrame KK a rho))
                     (mk c j) =
                     injX c j fs)))) ==>
       (!(a:num -> 'V) (xs:'V list) (r:'V -> 'V).
          (!(c':num).
             c' < KK ==>
             (!(is:'V list) (x:'V).
                LENGTH xs = rP c' ==>
                CL_Semantics_SpineFit L rho (rds c') (xs ++ (is ++ [x])) ==>
                r (CL_SetTheory_tagged L c' (tupX c' is) x) =
                  FOLDL (CL_SetTheory_app L) (a c') (xs ++ (is ++ [x])))) ==>
          (!(c:num).
             c < KK ==>
             (!(j:num).
                j < nCt c ==>
                (!(fs:'V list).
                   LENGTH xs = LENGTH (pdoms c) ==>
                   CL_Semantics_SpineFit L (CL_Semantics_chainFrame KK a rho) (pdoms c ++ fdoms c j)
                     (xs ++ fs) ==>
                   ihv xs c j fs
                     (CL_SetTheory_graph L r (CL_Model_graphPredG L Is Cr KK call xs (c, (j, fs)))) =
                     MAP
                       (CL_Semantics_interp L
                          (CL_Semantics_consList (xs ++ fs) (CL_Semantics_chainFrame KK a rho)))
                       (ihs c j))))) ==>
       (?(a:num -> 'V).
          (!(c:num). c < KK ==> L.Mem (a c) (CL_Semantics_interp L rho (RecTy c))) /\
          (!(e:CL_Term_Term).
             MEM e
               (CL_Semantics_iotaEqsAV KK nCt pdoms fdoms es mk ihs
                  (\(c:num) (j:num).
                     CL_Term_Term_liftN KK (Rb0 c j)
                       (LENGTH (pdoms c) + LENGTH (fdoms c j) + LENGTH (ihs c j)))) ==>
             L.Mem (CL_SetTheory_pt L) (CL_Semantics_interp L (CL_Semantics_chainFrame KK a rho) e))))
Proof
  rpt strip_tac >>
  qabbrev_tac ‘D = (Is,Cr,tupX,CL_Model_graphKitR L ell KK rho nCt concl Rb0 ihv call Is Cr injX uX nIdxX fit)’ >>
  qabbrev_tac ‘a = CL_Semantics_famCandG L ell KK rP rds concl rho D’ >>
  ‘FST D = Is /\ FST (SND D) = Cr /\ FST (SND (SND D)) = tupX /\
   (!xs. FST (SND (SND (SND D)) xs) = CL_Model_graphDecG L Is injX nCt KK fit xs) /\
   (!xs. FST (SND (SND (SND (SND D)) xs)) = CL_Model_graphPredG L Is Cr KK call xs) /\
   (!xs. FST (SND (SND (SND (SND (SND D)) xs))) = CL_Model_blockRecMot L KK concl uX nIdxX rho xs) /\
   (!xs. SND (SND (SND (SND (SND (SND D)) xs))) = CL_Model_blockGraphStep L rho Rb0 ihv xs)’ by
    simp [Abbr ‘D’, CL_Model_graphKitR_def] >>
  ‘!xs. CL_SetTheory_GraphRecKit L ell (CL_SetTheory_unionSet L KK (Is xs) (Cr xs))
         (CL_Model_graphDecG L Is injX nCt KK fit xs)
         (CL_Model_graphPredG L Is Cr KK call xs)
         (CL_Model_blockRecMot L KK concl uX nIdxX rho xs)
         (CL_Model_blockGraphStep L rho Rb0 ihv xs)’ by
    (set_then (qspecl_then [‘ell’,‘KK’,‘rho’,‘nCt’,‘concl’,‘Rb0’,‘ihv’,‘call’,‘Is’,‘Cr’,‘injX’,‘uX’,‘nIdxX’,‘fit’] mp_tac)
       graphKitR_ok >>
     ntac 4 (impl_tac >- first_assum ACCEPT_TAC) >>
     disch_then ACCEPT_TAC) >>
  ‘CL_Semantics_GraphFamData L ell KK rP rds concl rho Is Cr tupX
     (CL_Model_blockRecMot L KK concl uX nIdxX rho)’ by
    (rewrite_tac [CL_Semantics_GraphFamData_def] >> conj_tac >> first_assum ACCEPT_TAC) >>
  ‘!c. c < KK ==> L.Mem (a c) (CL_Semantics_interp L rho (RecTy c))’ by
    (set_then (qspecl_then [‘ell’,‘KK’,‘rP’,‘rds’,‘concl’,‘rho’,‘D’] mp_tac)
       CL_Semantics_famCandG_mem >>
     simp [Abbr ‘a’] >> CONV_TAC (DEPTH_CONV ETA_CONV) >> simp []) >>
  set_then (qspecl_then [‘ell’,‘KK’,‘rP’,‘rds’,‘concl’,‘rho’,‘RecTy’,‘nCt’,‘pdoms’,‘fdoms’,‘es’,‘mk’,‘ihs’,
    ‘\c j. CL_Term_Term_liftN KK (Rb0 c j) (LENGTH (pdoms c) + LENGTH (fdoms c j) + LENGTH (ihs c j))’,
    ‘D’,‘\(xs:'V list) (c:num) (j:num) (fs:'V list). (c,j,fs)’] mp_tac) CL_Semantics_famCandG_hCand >>
  qpat_assum ‘Abbrev (a = _)’ (fn th => REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  simp [] >> CONV_TAC (DEPTH_CONV ETA_CONV) >> simp [] >>
  impl_tac
  >- (rpt strip_tac >>
      ‘LENGTH xs = LENGTH (pdoms c)’ by simp [] >>
      qpat_assum ‘!a. _ ==> !c. _ ==> !j. _ ==> !xs fs. _ ==> _ ==> CL_Semantics_SpineFit _ _ _ _’
        (qspec_then ‘a’ mp_tac) >>
      impl_tac >- first_assum ACCEPT_TAC >>
      disch_then (qspec_then ‘c’ mp_tac) >>
      impl_tac >- first_assum ACCEPT_TAC >>
      disch_then (qspec_then ‘j’ mp_tac) >>
      impl_tac >- first_assum ACCEPT_TAC >>
      disch_then (qspecl_then [‘xs’,‘fs’] mp_tac) >>
      impl_tac >- first_assum ACCEPT_TAC >>
      impl_tac >- first_assum ACCEPT_TAC >> disch_tac >>
      qpat_assum ‘!a. _ ==> !c. _ ==> !j. _ ==> !xs fs. _ ==> _ ==> _ /\ _’
        (qspec_then ‘a’ mp_tac) >>
      impl_tac >- first_assum ACCEPT_TAC >>
      disch_then (qspec_then ‘c’ mp_tac) >>
      impl_tac >- first_assum ACCEPT_TAC >>
      disch_then (qspec_then ‘j’ mp_tac) >>
      impl_tac >- first_assum ACCEPT_TAC >>
      disch_then (qspecl_then [‘xs’,‘fs’] mp_tac) >>
      impl_tac >- first_assum ACCEPT_TAC >>
      impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
      qpat_assum ‘!c. c < KK ==> !ys. _ ==> LENGTH _ = _ /\ _’
        (qspec_then ‘c’ mp_tac) >>
      impl_tac >- first_assum ACCEPT_TAC >>
      disch_then (fn th => first_assum (fn hs =>
        qpat_assum ‘LENGTH xs = rP c’ (fn hl =>
          assume_tac (SIMP_RULE (srw_ss()) [hl,CL_Semantics_prefOf_split,CL_Semantics_idxOf_split]
            (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 (MATCH_MP th hs)))))))) >>
      simp [CL_Model_graphDecG_def] >>
      qpat_assum ‘fit xs c _ j fs’ (fn th => EXISTS_TAC (rand (rator (rator (concl th))))) >>
      simp []) >>
  impl_tac
  >- (rpt strip_tac >>
      qpat_abbrev_tac ‘rr = CL_SetTheory_GraphRecKit_recAt L ell _ _’ >>
      ‘!c is x. LENGTH xs = rP c ==> CL_Semantics_SpineFit L rho (rds c) (xs ++ (is ++ [x])) ==>
         rr (CL_SetTheory_tagged L c (tupX c is) x) =
         FOLDL (CL_SetTheory_app L) (a c) (xs ++ (is ++ [x]))’ by
        (set_then (qspecl_then [‘ell’,‘KK’,‘rP’,‘rds’,‘concl’,‘rho’,‘D’] mp_tac)
           CL_Semantics_famCandG_fold >>
         simp [Abbr ‘rr’,Abbr ‘a’] >> CONV_TAC (DEPTH_CONV ETA_CONV) >> simp [] >>
         disch_then (fn th => simp [GSYM th])) >>
      ‘LENGTH xs = LENGTH (pdoms c)’ by simp [] >>
      qpat_assum ‘!a xs r. _’ (qspecl_then [‘a’,‘xs’,‘rr’] mp_tac) >>
      impl_tac >- (rpt strip_tac >> simp []) >>
      disch_then (qspec_then ‘c’ mp_tac) >>
      impl_tac >- first_assum ACCEPT_TAC >>
      disch_then (qspec_then ‘j’ mp_tac) >>
      impl_tac >- first_assum ACCEPT_TAC >>
      disch_then (qspec_then ‘fs’ mp_tac) >>
      impl_tac >- first_assum ACCEPT_TAC >>
      impl_tac >- first_assum ACCEPT_TAC >>
      disch_then assume_tac >>
      simp [CL_Model_blockGraphStep_def] >>
      ‘LENGTH (xs ++ fs) = LENGTH (pdoms c) + LENGTH (fdoms c j)’ by
        (set_then (qspecl_then [‘pdoms c ++ fdoms c j’,‘CL_Semantics_chainFrame KK a rho’,‘xs ++ fs’] mp_tac)
           CL_Semantics_SpineFit_length_eq >> simp []) >>
      set_then (qspecl_then [‘KK’,‘a’,‘rho’,‘xs ++ fs’,
        ‘MAP (CL_Semantics_interp L (CL_Semantics_consList (xs ++ fs)
           (CL_Semantics_chainFrame KK a rho))) (ihs c j)’,‘Rb0 c j’] mp_tac)
        CL_Model_interp_Rb_chain >> simp []) >>
  simp []
QED
