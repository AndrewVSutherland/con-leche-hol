Theory CL3_Semantics_Tower_BlockRecTower_6
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_SetTheory_Core CLT_SetTheory_Derive_Graphs CLT_Semantics_Interp CLT_SetTheory_Derive_Univ
  CL_SetTheory_Derive_Univ_1 CLT_Semantics_Tower_TowerKit CLT_SetTheory_Derive_TypeU CLT_SetTheory_Derive_Pt
  CL3_SetModel_GraphRec_1 CL3_SetModel_GraphRec_2 CL3_SetModel_UnionRec_1 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_Semantics_Tower_BlockRecTower_1 CL3_Semantics_Tower_BlockRecTower_2
  CL3_Semantics_Tower_BlockRecTower_3 CL3_Semantics_Tower_BlockRecTower_4 CL3_Semantics_Tower_BlockRecTower_5
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.famCandG  Semantics_Tower_BlockRecTower.lean:1298 *)
Definition CL_Semantics_famCandG_def:
  (CL_Semantics_famCandG : 'V CL_SetTheory_ops -> num -> num -> (num -> num) -> (num -> CL_Term_Term list) -> (num -> CL_Term_Term) -> (num -> 'V) -> ('V list -> num -> 'V) # ('V list -> num -> 'V) # (num -> 'V list -> 'V) # ('V list -> ('V -> 'R -> bool) # ('R -> 'V) # ('V -> 'V) # ('R -> 'V -> 'V)) -> num -> 'V)
    (L:'V CL_SetTheory_ops) (ell:num) (KK:num) (rP:num -> num) (rds:num -> CL_Term_Term list)
    (concl:num -> CL_Term_Term) (rho:num -> 'V)
    (D:('V list -> num -> 'V) # ('V list -> num -> 'V) # (num -> 'V list -> 'V) # ('V list -> ('V -> 'R -> bool) # ('R -> 'V) # ('V -> 'V) # ('R -> 'V -> 'V))) (c:num) =
    CL_Semantics_lamTowerA L rho [] (rds c)
      (\(ys:'V list) (fr:num -> 'V).
         CL_SetTheory_GraphRecKit_recAt L ell
           (CL_SetTheory_unionSet L KK (FST D (CL_Semantics_prefOf (rP c) ys)) (FST (SND D) (CL_Semantics_prefOf (rP c) ys)))
           (SND (SND (SND D)) (CL_Semantics_prefOf (rP c) ys))
           (CL_SetTheory_tagged L c (FST (SND (SND D)) c (CL_Semantics_idxOf (rP c) ys)) (CL_Semantics_majOf L ys)))
End

(* Lean: ConLeche.Semantics.GraphFamData.mem_union  Semantics_Tower_BlockRecTower.lean:1305 *)
Theorem CL_Semantics_GraphFamData_mem_union:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(ell:num) (KK:num) (rP:num -> num) (rds:num -> CL_Term_Term list) (concl:num -> CL_Term_Term) (rho:num -> 'V) D.
       CL_Semantics_GraphFamData L ell KK rP rds concl rho (FST D) (FST (SND D)) (FST (SND (SND D)))
         (SND (SND (SND D))) ==>
       (!(c:num).
          c < KK ==>
          (!(ys:'V list).
             CL_Semantics_SpineFit L rho (rds c) ys ==>
             L.Mem
               (CL_SetTheory_tagged L c (FST (SND (SND D)) c (CL_Semantics_idxOf (rP c) ys))
                  (CL_Semantics_majOf L ys))
               (CL_SetTheory_unionSet L KK (FST D (CL_Semantics_prefOf (rP c) ys))
                  (FST (SND D) (CL_Semantics_prefOf (rP c) ys))))))
Proof
  rw [CL_Semantics_GraphFamData_def] >>
  irule CL_SetTheory_tagged_mem_unionSet >>
  metis_tac []
QED

(* Lean: ConLeche.Semantics.famCandG_mem  Semantics_Tower_BlockRecTower.lean:1313 *)
Theorem CL_Semantics_famCandG_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(ell:num) (KK:num) (rP:num -> num) (rds:num -> CL_Term_Term list) (concl:num -> CL_Term_Term) (rho:num -> 'V) (D:('V list -> num -> 'V) # ('V list -> num -> 'V) # (num -> 'V list -> 'V) # ('V list -> ('V -> 'R -> bool) # ('R -> 'V) # ('V -> 'V) # ('R -> 'V -> 'V))).
       CL_Semantics_GraphFamData L ell KK rP rds concl rho (FST D) (FST (SND D)) (FST (SND (SND D)))
         (\(xs:'V list). FST (SND (SND ((SND (SND (SND D))) xs)))) /\
       (!(xs:'V list).
          CL_SetTheory_GraphRecKit L ell (CL_SetTheory_unionSet L KK (FST D xs) (FST (SND D) xs))
            (FST (SND (SND (SND D)) xs)) (FST (SND (SND (SND (SND D)) xs))) (FST (SND (SND (SND (SND (SND D)) xs)))) (SND (SND (SND (SND (SND (SND D)) xs))))) ==>
       (!(c:num).
          c < KK ==>
          L.Mem (CL_Semantics_famCandG L ell KK rP rds concl rho D c) (CL_Semantics_interp L rho (CL_Semantics_mkPisAV (rds c) (concl c)))))
Proof
  rpt strip_tac >>
  simp [CL_Semantics_famCandG_def] >>
  irule CL_Semantics_lamTowerA_mem >> simp [] >>
  irule CL_Semantics_towerWalkA_of_spines_body >> simp [] >>
  rpt strip_tac >>
  qabbrev_tac `ps = CL_Semantics_prefOf (rP c) ys` >>
  qabbrev_tac `u = CL_SetTheory_tagged L c
    (FST (SND (SND D)) c (CL_Semantics_idxOf (rP c) ys))
    (CL_Semantics_majOf L ys)` >>
  `L.Mem u (CL_SetTheory_unionSet L KK (FST D ps) (FST (SND D) ps))` by
    (unabbrev_all_tac >>
     drule_then (qspecl_then [`ell`, `KK`, `rP`, `rds`, `concl`, `rho`,
       `(FST D, FST (SND D), FST (SND (SND D)),
          \xs. FST (SND (SND (SND (SND (SND D)) xs))))`] mp_tac)
       CL_Semantics_GraphFamData_mem_union >> simp []) >>
  `FST (SND (SND (SND (SND (SND D)) ps))) u =
       CL_Semantics_interp L (CL_Semantics_consList ys rho) (concl c)` by
    (unabbrev_all_tac >> fs [CL_Semantics_GraphFamData_def]) >>
  qpat_x_assum `!xs. CL_SetTheory_GraphRecKit _ _ _ _ _ _ _`
    (qspec_then `ps` assume_tac) >>
  metis_tac [CL_SetTheory_GraphRecKit_rec_mem_B,
             CL_SetTheory_GraphRecKit_def, CL_SetTheory_IsTy_of_mem_univ]
QED

(* Lean: ConLeche.Semantics.famCandG_fold  Semantics_Tower_BlockRecTower.lean:1326 *)
Theorem CL_Semantics_famCandG_fold:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(ell:num) (KK:num) (rP:num -> num) (rds:num -> CL_Term_Term list) (concl:num -> CL_Term_Term) (rho:num -> 'V) (D:('V list -> num -> 'V) # ('V list -> num -> 'V) # (num -> 'V list -> 'V) # ('V list -> ('V -> 'R -> bool) # ('R -> 'V) # ('V -> 'V) # ('R -> 'V -> 'V))).
       CL_Semantics_GraphFamData L ell KK rP rds concl rho (FST D) (FST (SND D)) (FST (SND (SND D)))
         (\(xs:'V list). FST (SND (SND ((SND (SND (SND D))) xs)))) /\
       (!(xs:'V list).
          CL_SetTheory_GraphRecKit L ell (CL_SetTheory_unionSet L KK (FST D xs) (FST (SND D) xs))
            (FST (SND (SND (SND D)) xs)) (FST (SND (SND (SND (SND D)) xs))) (FST (SND (SND (SND (SND (SND D)) xs)))) (SND (SND (SND (SND (SND (SND D)) xs))))) ==>
       (!(c:num) (xs:'V list) (is:'V list) (t:'V).
          LENGTH xs = rP c ==>
          CL_Semantics_SpineFit L rho (rds c) (xs ++ (is ++ [t])) ==>
          FOLDL (CL_SetTheory_app L) (CL_Semantics_famCandG L ell KK rP rds concl rho D c) (xs ++ (is ++ [t])) =
            CL_SetTheory_GraphRecKit_recAt L ell (CL_SetTheory_unionSet L KK (FST D xs) (FST (SND D) xs))
              (SND (SND (SND D)) xs) (CL_SetTheory_tagged L c (FST (SND (SND D)) c is) t)))
Proof
  rpt strip_tac >>
  PURE_REWRITE_TAC [CL_Semantics_famCandG_def] >>
  qmatch_goalsub_abbrev_tac `CL_Semantics_lamTowerA L rho [] (rds c) body` >>
  `FOLDL (CL_SetTheory_app L) (CL_Semantics_lamTowerA L rho [] (rds c) body)
      (xs ++ (is ++ [t])) = body (xs ++ (is ++ [t]))
      (CL_Semantics_consList (xs ++ (is ++ [t])) rho)` by
    (mp_tac CL_Semantics_lamTowerA_fold >>
     disch_then (qspec_then `L` mp_tac) >> simp [] >>
     disch_then (qspecl_then [`body`, `rds c`, `rho`, `[]`, `xs ++ (is ++ [t])`] mp_tac) >>
     simp []) >>
  PURE_ASM_REWRITE_TAC [] >>
  simp [Abbr `body`, CL_Semantics_prefOf_split, CL_Semantics_idxOf_split,
        CL_Semantics_majOf_split]
QED

(* Lean: ConLeche.Semantics.famCandG_hCand  Semantics_Tower_BlockRecTower.lean:1341 *)
Theorem CL_Semantics_famCandG_hCand:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(ell:num) (KK:num) (rP:num -> num) (rds:num -> CL_Term_Term list) (concl:num -> CL_Term_Term) (rho:num -> 'V) (RecTy:num -> CL_Term_Term) (nCt:num -> num) (pdoms:num -> CL_Term_Term list) (fdoms:num -> num -> CL_Term_Term list) (es:num -> num -> CL_Term_Term list) (mk:num -> num -> CL_Term_Term) (ihs:num -> num -> CL_Term_Term list) (Rb:num -> num -> CL_Term_Term) (D:('V list -> num -> 'V) # ('V list -> num -> 'V) # (num -> 'V list -> 'V) # ('V list -> ('V -> 'R -> bool) # ('R -> 'V) # ('V -> 'V) # ('R -> 'V -> 'V))) (dOf:'V list -> num -> num -> 'V list -> 'R).
       CL_Semantics_GraphFamData L ell KK rP rds concl rho (FST D) (FST (SND D)) (FST (SND (SND D)))
         (\(xs:'V list). FST (SND (SND ((SND (SND (SND D))) xs)))) /\
       (!(xs:'V list).
          CL_SetTheory_GraphRecKit L ell (CL_SetTheory_unionSet L KK (FST D xs) (FST (SND D) xs))
            (FST (SND (SND (SND D)) xs)) (FST (SND (SND (SND (SND D)) xs))) (FST (SND (SND (SND (SND (SND D)) xs)))) (SND (SND (SND (SND (SND (SND D)) xs))))) ==>
       (!(c:num). c < KK ==> RecTy c = CL_Semantics_mkPisAV (rds c) (concl c)) ==>
       (!(c:num). c < KK ==> LENGTH (pdoms c) = rP c) ==>
       (!(c:num).
          c < KK ==>
          (!(j:num).
             j < nCt c ==>
             (!(xs:'V list) (fs:'V list).
                LENGTH xs = LENGTH (pdoms c) ==>
                CL_Semantics_SpineFit L (CL_Semantics_chainFrame KK (CL_Semantics_famCandG L ell KK rP rds concl rho D) rho) (pdoms c ++ fdoms c j) (xs ++ fs) ==>
                CL_Semantics_SpineFit L rho (rds c)
                  (xs ++ (MAP (CL_Semantics_interp L (CL_Semantics_consList (xs ++ fs) (CL_Semantics_chainFrame KK (CL_Semantics_famCandG L ell KK rP rds concl rho D) rho))) (es c j) ++
                          [CL_Semantics_interp L (CL_Semantics_consList (xs ++ fs) (CL_Semantics_chainFrame KK (CL_Semantics_famCandG L ell KK rP rds concl rho D) rho)) (mk c j)]))))) ==>
       (!(c:num).
          c < KK ==>
          (!(j:num).
             j < nCt c ==>
             (!(xs:'V list) (fs:'V list).
                LENGTH xs = LENGTH (pdoms c) ==>
                CL_Semantics_SpineFit L (CL_Semantics_chainFrame KK (CL_Semantics_famCandG L ell KK rP rds concl rho D) rho) (pdoms c ++ fdoms c j) (xs ++ fs) ==>
                FST (SND (SND (SND D)) xs)
                  (CL_SetTheory_tagged L c
                     (FST (SND (SND D)) c (MAP (CL_Semantics_interp L (CL_Semantics_consList (xs ++ fs) (CL_Semantics_chainFrame KK (CL_Semantics_famCandG L ell KK rP rds concl rho D) rho))) (es c j)))
                     (CL_Semantics_interp L (CL_Semantics_consList (xs ++ fs) (CL_Semantics_chainFrame KK (CL_Semantics_famCandG L ell KK rP rds concl rho D) rho)) (mk c j)))
                  (dOf xs c j fs)))) ==>
       (!(c:num).
          c < KK ==>
          (!(j:num).
             j < nCt c ==>
             (!(xs:'V list) (fs:'V list).
                LENGTH xs = LENGTH (pdoms c) ==>
                CL_Semantics_SpineFit L (CL_Semantics_chainFrame KK (CL_Semantics_famCandG L ell KK rP rds concl rho D) rho) (pdoms c ++ fdoms c j) (xs ++ fs) ==>
                SND (SND (SND (SND (SND (SND D)) xs))) (dOf xs c j fs)
                  (CL_SetTheory_graph L
                     (\(v:'V). CL_SetTheory_GraphRecKit_recAt L ell (CL_SetTheory_unionSet L KK (FST D xs) (FST (SND D) xs)) (SND (SND (SND D)) xs) v)
                     (FST (SND (SND (SND (SND D)) xs)) (dOf xs c j fs))) =
                  CL_Semantics_interp L
                    (CL_Semantics_consList (MAP (CL_Semantics_interp L (CL_Semantics_consList (xs ++ fs) (CL_Semantics_chainFrame KK (CL_Semantics_famCandG L ell KK rP rds concl rho D) rho))) (ihs c j)) (CL_Semantics_consList (xs ++ fs) (CL_Semantics_chainFrame KK (CL_Semantics_famCandG L ell KK rP rds concl rho D) rho)))
                    (Rb c j)))) ==>
       (?(a:num -> 'V).
          (!(c:num). c < KK ==> L.Mem (a c) (CL_Semantics_interp L rho (RecTy c))) /\
          (!(e:CL_Term_Term).
             MEM e (CL_Semantics_iotaEqsAV KK nCt pdoms fdoms es mk ihs Rb) ==>
             L.Mem (CL_SetTheory_pt L) (CL_Semantics_interp L (CL_Semantics_chainFrame KK a rho) e))))
Proof
  let fun atL th k =
    qpat_assum `CL_SetTheory L` (fn h => k (MP (ISPEC (rand (concl h)) th) h))
  in
  rpt strip_tac >>
  atL CL_Semantics_famCandG_mem (qspecl_then [`ell`, `KK`, `rP`, `rds`, `concl`, `rho`, `D`] mp_tac) >>
  impl_tac >- simp [] >> strip_tac >>
  atL CL_Semantics_famCandG_fold (qspecl_then [`ell`, `KK`, `rP`, `rds`, `concl`, `rho`, `D`] mp_tac) >>
  impl_tac >- simp [] >> strip_tac >>
  qabbrev_tac `cand = CL_Semantics_famCandG L ell KK rP rds concl rho D` >>
  atL CL_Semantics_hCand_iotaEqsAV_of (qspecl_then [`KK`, `RecTy`, `nCt`, `pdoms`, `fdoms`, `es`, `mk`,
    `ihs`, `Rb`, `rho`, `cand`] (match_mp_tac o CONV_RULE (REWR_CONV AND_IMP_INTRO))) >>
  conj_tac >- (rpt strip_tac >> metis_tac []) >>
  rpt strip_tac >>
  let fun specialize pat =
    qpat_x_assum pat (qspec_then `c`
      (fn th => qspec_then `j`
        (fn th' => qspecl_then [`xs`, `fs`] (assume_tac o UNDISCH o UNDISCH)
          (UNDISCH th')) (UNDISCH th)))
  in
    specialize `!c. _ ==> !j. _ ==> !xs fs. _ ==> _ ==> CL_Semantics_SpineFit L rho _ _` >>
    specialize `!c. _ ==> !j. _ ==> !xs fs. _ ==> _ ==>
      FST (SND (SND (SND D)) xs) _ _` >>
    specialize `!c. _ ==> !j. _ ==> !xs fs. _ ==> _ ==>
      SND (SND (SND (SND (SND (SND D)) xs))) _ _ = _`
  end >>
  `LENGTH xs = rP c` by metis_tac [] >>
  atL CL_Semantics_GraphFamData_mem_union (qspecl_then [`ell`, `KK`, `rP`, `rds`, `concl`, `rho`,
    `(FST D, FST (SND D), FST (SND (SND D)),
       \xs. FST (SND (SND (SND (SND (SND D)) xs))))`] mp_tac) >>
  simp [] >> disch_then (qspec_then `c` mp_tac) >> simp [] >>
  qabbrev_tac `interp = CL_Semantics_interp L
    (CL_Semantics_consList (xs ++ fs) (CL_Semantics_chainFrame KK cand rho))` >>
  disch_then (qspec_then `xs ++ (MAP interp (es c j) ++ [interp (mk c j)])` mp_tac) >>
  simp [CL_Semantics_prefOf_split, CL_Semantics_idxOf_split, CL_Semantics_majOf_split] >>
  strip_tac >>
  qpat_x_assum `!xs. CL_SetTheory_GraphRecKit _ _ _ _ _ _ _`
    (qspec_then `xs` assume_tac) >>
  PURE_REWRITE_TAC [MAP_APPEND, MAP] >>
  qpat_x_assum `!c xs is t. _ ==> _ ==> FOLDL _ (cand c) _ = _`
    (qspecl_then [`c`, `xs`, `MAP interp (es c j)`, `interp (mk c j)`]
      (SUBST1_TAC o REWRITE_RULE [APPEND_ASSOC] o UNDISCH o UNDISCH)) >>
  atL CL_SetTheory_GraphRecKit_rec_eq
    (qspecl_then [`ell`, `CL_SetTheory_unionSet L KK (FST D xs) (FST (SND D) xs)`,
       `SND (SND (SND D)) xs`]
      (fn th => qspecl_then
        [`CL_SetTheory_tagged L c (FST (SND (SND D)) c (MAP interp (es c j))) (interp (mk c j))`,
         `dOf xs c j fs`] mp_tac (UNDISCH th))) >>
  simp []
  end
QED
