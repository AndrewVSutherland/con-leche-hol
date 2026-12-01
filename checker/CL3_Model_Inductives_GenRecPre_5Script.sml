Theory CL3_Model_Inductives_GenRecPre_5
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Semantics_Interp CLT_SetTheory_Core CLT_SetTheory_Derive_Graphs CL_SetTheory_Derive_Graphs_1
  CL3_Model_Inductives_ClassRecKit_1 CL3_Model_Inductives_ClassRecKit_2 CL3_Model_Inductives_ClassRecKit_3
  CL3_Model_Inductives_ClassRecKit_4 CL3_Model_Inductives_ClassRecKit_5 CL3_Model_Inductives_GenRecAssembly_1
  CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3
  CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6
  CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9
  CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12
  CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14 CL3_SetModel_UnionRec_1
  CL3_Semantics_Tower_BlockRecTower_1 CL3_Semantics_Tower_BlockRecTower_2 CL3_Semantics_Tower_BlockRecTower_3
  CL3_Semantics_Tower_BlockRecTower_4 CL3_Semantics_Tower_BlockRecTower_5 CL3_Semantics_Tower_BlockRecTower_6
  CL3_Model_Inductives_BlockRecGraph_1 CL3_Model_Inductives_GenRecPre_1 CL3_Model_Inductives_GenRecPre_2
  CL3_Model_Inductives_GenRecPre_3 CL3_Model_Inductives_GenRecPre_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.genCallT_iff  Model_Inductives_GenRecPre.lean:337 *)
Theorem CL_Model_genCallT_iff:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(rho:num -> 'V) (tup:num -> 'V list -> 'V) (ihd:num -> num -> (num # (CL_Term_Term list # (CL_Term_Term list # CL_Term_Term))) list) (xs:'V list) (c:num) (j:num) (fs:'V list) (v:'V).
       CL_Model_genCallT L tup rho ihd xs c j fs v <=>
         (?(t:num) (is:'V list) (x:'V).
            CL_Model_genIhCallAt L rho ihd xs c j fs t is x /\ v = CL_SetTheory_tagged L t (tup t is) x))
Proof
  simp [CL_Model_genCallT_def, CL_Model_genIhCallAt_def] >> metis_tac []
QED

(* Lean: ConLeche.Model.genHchainG  Model_Inductives_GenRecPre.lean:348 *)
Theorem CL_Model_genHchainG:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(KK:num) (rho:num -> 'V) (rP:num -> num) (nCt:num -> num) (rds:num -> CL_Term_Term list) (Is:'V list -> num -> 'V) (Cr:'V list -> num -> 'V) (tup:num -> 'V list -> 'V) (pdoms:num -> CL_Term_Term list) (fdoms:num -> num -> CL_Term_Term list) (ihd:num -> num -> (num # (CL_Term_Term list # (CL_Term_Term list # CL_Term_Term))) list).
       (!(c:num).
          c < KK ==>
          (!(xs:'V list) (is:'V list) (x:'V).
             LENGTH xs = rP c ==>
             CL_Semantics_SpineFit L rho (rds c) (xs ++ (is ++ [x])) ==>
             L.Mem (tup c is) (Is xs c) /\ L.Mem x (CL_SetTheory_app L (Cr xs c) (tup c is)))) ==>
       (!(c:num).
          c < KK ==>
          (!(j:num).
             j < nCt c ==>
             (!(xs:'V list) (fs:'V list) (a:num -> 'V).
                LENGTH xs = LENGTH (pdoms c) ==>
                CL_Semantics_SpineFit L (CL_Semantics_chainFrame KK a rho) (pdoms c ++ fdoms c j) (xs ++ fs) ==>
                (!(t:num) (is:'V list) (x:'V).
                   CL_Model_genIhCallAt L rho ihd xs c j fs t is x ==>
                   t < KK /\ LENGTH xs = rP t /\ CL_Semantics_SpineFit L rho (rds t) (xs ++ (is ++ [x])))))) ==>
       (!(c:num).
          c < KK ==>
          (!(j:num).
             j < nCt c ==>
             (!(xs:'V list) (fs:'V list) (a:num -> 'V) (a':num -> 'V).
                LENGTH xs = LENGTH (pdoms c) ==>
                CL_Semantics_SpineFit L (CL_Semantics_chainFrame KK a rho) (pdoms c ++ fdoms c j) (xs ++ fs) ==>
                (!(t:num) (is:'V list) (x:'V).
                   CL_Model_genIhCallAt L rho ihd xs c j fs t is x ==>
                   FOLDL (CL_SetTheory_app L) (a t) (xs ++ (is ++ [x])) =
                     FOLDL (CL_SetTheory_app L) (a' t) (xs ++ (is ++ [x]))) ==>
                MAP
                  (CL_Semantics_interp L
                     (CL_Semantics_consList (xs ++ fs) (CL_Semantics_chainFrame KK a rho)))
                  (MAP (CL_Model_genIhAV KK (LENGTH (pdoms c)) (LENGTH (pdoms c) + LENGTH (fdoms c j)))
                     (ihd c j)) =
                  MAP
                    (CL_Semantics_interp L
                       (CL_Semantics_consList (xs ++ fs) (CL_Semantics_chainFrame KK a' rho)))
                    (MAP (CL_Model_genIhAV KK (LENGTH (pdoms c)) (LENGTH (pdoms c) + LENGTH (fdoms c j)))
                       (ihd c j))))) ==>
       (!(a:num -> 'V) (xs:'V list) (r:'V -> 'V).
          (!(c':num).
             c' < KK ==>
             (!(is:'V list) (x:'V).
                LENGTH xs = rP c' ==>
                CL_Semantics_SpineFit L rho (rds c') (xs ++ (is ++ [x])) ==>
                r (CL_SetTheory_tagged L c' (tup c' is) x) =
                  FOLDL (CL_SetTheory_app L) (a c') (xs ++ (is ++ [x])))) ==>
          (!(c:num).
             c < KK ==>
             (!(j:num).
                j < nCt c ==>
                (!(fs:'V list).
                   LENGTH xs = LENGTH (pdoms c) ==>
                   CL_Semantics_SpineFit L (CL_Semantics_chainFrame KK a rho) (pdoms c ++ fdoms c j)
                     (xs ++ fs) ==>
                   CL_Model_genIhvT L KK rho rP rds tup
                     (\(c1:num) (j1:num).
                        MAP
                          (CL_Model_genIhAV KK (LENGTH (pdoms c1)) (LENGTH (pdoms c1) + LENGTH (fdoms c1 j1)))
                          (ihd c1 j1))
                     xs
                     c
                     j
                     fs
                     (CL_SetTheory_graph L r
                        (CL_Model_graphPredG L Is Cr KK (CL_Model_genCallT L tup rho ihd) xs (c, (j, fs)))) =
                     MAP
                       (CL_Semantics_interp L
                          (CL_Semantics_consList (xs ++ fs) (CL_Semantics_chainFrame KK a rho)))
                       (MAP (CL_Model_genIhAV KK (LENGTH (pdoms c)) (LENGTH (pdoms c) + LENGTH (fdoms c j)))
                          (ihd c j)))))))
Proof
  rpt strip_tac >>
  simp [CL_Model_genIhvT_def] >>
  qabbrev_tac `pred = CL_Model_graphPredG L Is Cr KK (CL_Model_genCallT L tup rho ihd) xs (c,j,fs)` >>
  qabbrev_tac `aa = CL_Model_genFT L rho rP rds tup (CL_SetTheory_graph L r pred)` >>
  qpat_x_assum `!c. c < KK ==> !j. j < nCt c ==> !xs fs a a'. _`
    (mp_tac o Q.SPEC `c`) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (mp_tac o Q.SPEC `j`) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (mp_tac o Q.SPECL [`xs`, `fs`, `a`, `aa`]) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >-
   (rpt strip_tac >>
    `t < KK /\ LENGTH xs = rP t /\
     CL_Semantics_SpineFit L rho (rds t) (xs ++ (is ++ [x]))` by
      (qpat_x_assum `!c. c < KK ==> !j. j < nCt c ==> !xs fs a. _`
         (mp_tac o Q.SPEC `c`) >>
       impl_tac >- first_assum ACCEPT_TAC >>
       disch_then (mp_tac o Q.SPEC `j`) >>
       impl_tac >- first_assum ACCEPT_TAC >>
       disch_then (mp_tac o Q.SPECL [`xs`, `fs`, `a`]) >>
       impl_tac >- first_assum ACCEPT_TAC >>
       impl_tac >- first_assum ACCEPT_TAC >>
       disch_then (mp_tac o Q.SPECL [`t`, `is`, `x`]) >>
       simp []) >>
    `L.Mem (tup t is) (Is xs t) /\ L.Mem x (CL_SetTheory_app L (Cr xs t) (tup t is))` by
      (qpat_x_assum `!c. c < KK ==> !xs is x. _` (mp_tac o Q.SPEC `t`) >>
       impl_tac >- first_assum ACCEPT_TAC >>
       disch_then (mp_tac o Q.SPECL [`xs`, `is`, `x`]) >>
       simp []) >>
    `L.Mem (CL_SetTheory_tagged L t (tup t is) x) pred` by
      (simp [Abbr`pred`, CL_Model_mem_graphPredG] >>
       conj_tac >- (irule CL_SetTheory_tagged_mem_unionSet >> simp []) >>
       simp [CL_Model_genCallT_iff] >> metis_tac []) >>
    simp [Abbr`aa`, CL_Model_genFT_def] >>
    qspecl_then
      [`\sp (u:num -> 'V). CL_SetTheory_app L (CL_SetTheory_graph L r pred)
          (CL_SetTheory_tagged L t (tup t (CL_Semantics_idxOf (rP t) sp)) (CL_Semantics_majOf L sp))`,
       `rds t`, `rho`, `[]`, `xs ++ (is ++ [x])`] mp_tac
      (UNDISCH (Q.SPEC `L` CL_Semantics_lamTowerA_fold)) >>
    impl_tac >- first_assum ACCEPT_TAC >>
    pure_rewrite_tac [GSYM listTheory.APPEND_ASSOC] >>
    asm_simp_tac bool_ss
      [listTheory.APPEND, CL_Semantics_idxOf_split, CL_Semantics_majOf_split,
       CL_SetTheory_app_graph]) >>
  disch_then (ACCEPT_TAC o SYM)
QED
