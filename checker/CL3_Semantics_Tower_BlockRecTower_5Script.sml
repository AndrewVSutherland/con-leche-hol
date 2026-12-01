Theory CL3_Semantics_Tower_BlockRecTower_5
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT3_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_SetTheory_Derive_Pt CLT_Semantics_Interp CLT_SetTheory_Derive_Univ CLT_Semantics_WellDenoted
  CLT_SetTheory_Core CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_TypeU CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_SetModel_GraphRec_1 CL3_SetModel_GraphRec_2 CL3_SetModel_UnionRec_1
  CL3_Semantics_Tower_BlockRecTower_1 CL3_Semantics_Tower_BlockRecTower_2 CL3_Semantics_Tower_BlockRecTower_3
  CL3_Semantics_Tower_BlockRecTower_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.BlockRecPre  Semantics_Tower_BlockRecTower.lean:1064 *)
Definition CL_Semantics_BlockRecPre_def:
  CL_Semantics_BlockRecPre (L:'V CL_SetTheory_ops) (s:num) (KK:num) (RecTy:num -> CL_Term_Term)
    (eqs:CL_Term_Term list)
    (rho:num -> 'V) <=>
    (!(c:num).
       c < KK ==>
       L.Mem (CL_Semantics_interp L rho (RecTy c)) (CL_SetTheory_univ L s) /\
       CL_Semantics_WellDenoted L rho (RecTy c)) /\
    (!(rs:'V list).
       LENGTH rs = KK ==>
       (!(c:num).
          c < KK ==> L.Mem (CL_List_getD rs c (CL_SetTheory_pt L)) (CL_Semantics_interp L rho (RecTy c))) ==>
       (!(e:CL_Term_Term).
          MEM e eqs ==>
          L.Mem (CL_Semantics_interp L (CL_Semantics_consList rs rho) e) (CL_SetTheory_univZero L) /\
          CL_Semantics_WellDenoted L (CL_Semantics_consList rs rho) e)) /\
    (?(cand:num -> 'V).
       (!(c:num). c < KK ==> L.Mem (cand c) (CL_Semantics_interp L rho (RecTy c))) /\
       (!(e:CL_Term_Term).
          MEM e eqs ==>
          L.Mem (CL_SetTheory_pt L) (CL_Semantics_interp L (CL_Semantics_chainFrame KK cand rho) e)))
End

(* Lean: ConLeche.Semantics.blockRecAV_facts  Semantics_Tower_BlockRecTower.lean:1084 *)
Theorem CL_Semantics_blockRecAV_facts:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(s:num) (KK:num) (RecTy:num -> CL_Term_Term) (eqs:CL_Term_Term list) (rho:num -> 'V).
       CL_Semantics_BlockRecPre L s KK RecTy eqs rho ==>
       (?(a:num -> 'V).
          (!(c:num).
             c < KK ==>
             L.Mem (a c) (CL_Semantics_interp L rho (RecTy c)) /\
             CL_Semantics_interp L rho (CL_Semantics_blockRecAV s KK RecTy eqs c) = a c /\
             CL_Semantics_WellDenoted L rho (CL_Semantics_blockRecAV s KK RecTy eqs c)) /\
          (!(e:CL_Term_Term).
             MEM e eqs ==>
             L.Mem (CL_SetTheory_pt L) (CL_Semantics_interp L (CL_Semantics_chainFrame KK a rho) e))))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >>
  rw [CL_Semantics_BlockRecPre_def, CL_Semantics_chainFrame_def,
      CL_Semantics_blockRecAV_def] >>
  irule (Q.SPECL [`s`, `KK`, `RecTy`, `eqs`, `rho`]
    (MATCH_MP CL_Semantics_blockRecAVI_facts (ASSUME ``CL_SetTheory (L:'V CL_SetTheory_ops)``))) >>
  simp [] >> qexists_tac `cand` >> simp []
QED

(* Lean: ConLeche.Semantics.blockRecAV_iota  Semantics_Tower_BlockRecTower.lean:1097 *)
Theorem CL_Semantics_blockRecAV_iota:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(s:num) (KK:num) (RecTy:num -> CL_Term_Term) (nCt:num -> num) (pdoms:num -> CL_Term_Term list) (fdoms:num -> num -> CL_Term_Term list) (es:num -> num -> CL_Term_Term list) (mk:num -> num -> CL_Term_Term) (ihs:num -> num -> CL_Term_Term list) (Rb:num -> num -> CL_Term_Term) (rho:num -> 'V).
       CL_Semantics_BlockRecPre L s KK RecTy (CL_Semantics_iotaEqsAV KK nCt pdoms fdoms es mk ihs Rb) rho ==>
       (?(a:num -> 'V).
          (!(c:num).
             c < KK ==>
             L.Mem (a c) (CL_Semantics_interp L rho (RecTy c)) /\
             CL_Semantics_interp L rho
               (CL_Semantics_blockRecAV s KK RecTy (CL_Semantics_iotaEqsAV KK nCt pdoms fdoms es mk ihs Rb) c) =
               a c /\
             CL_Semantics_WellDenoted L rho
               (CL_Semantics_blockRecAV s KK RecTy (CL_Semantics_iotaEqsAV KK nCt pdoms fdoms es mk ihs Rb) c)) /\
          (!(c:num).
             c < KK ==>
             (!(j:num).
                j < nCt c ==>
                (!(xs:'V list) (fs:'V list).
                   LENGTH xs = LENGTH (pdoms c) ==>
                   CL_Semantics_SpineFit L (CL_Semantics_chainFrame KK a rho) (pdoms c ++ fdoms c j)
                     (xs ++ fs) ==>
                   FOLDL (CL_SetTheory_app L) (a c)
                     (xs ++
                        MAP
                          (CL_Semantics_interp L
                             (CL_Semantics_consList (xs ++ fs) (CL_Semantics_chainFrame KK a rho)))
                          (es c j ++ [mk c j])) =
                     CL_Semantics_interp L
                       (CL_Semantics_consList
                          (MAP
                             (CL_Semantics_interp L
                                (CL_Semantics_consList (xs ++ fs) (CL_Semantics_chainFrame KK a rho)))
                             (ihs c j))
                          (CL_Semantics_consList (xs ++ fs) (CL_Semantics_chainFrame KK a rho)))
                       (Rb c j))))))
Proof
  gen_tac >> disch_tac >> rpt gen_tac >>
  disch_then (strip_assume_tac o MATCH_MP
    (Q.SPECL [`s`, `KK`, `RecTy`,
      `CL_Semantics_iotaEqsAV KK nCt pdoms fdoms es mk ihs Rb`, `rho`]
      (MATCH_MP CL_Semantics_blockRecAV_facts
        (ASSUME ``CL_SetTheory (L:'V CL_SetTheory_ops)``)))) >>
  qexists_tac `a` >> conj_tac >- (first_assum ACCEPT_TAC) >>
  rpt strip_tac >>
  irule (Q.SPECL [`KK`, `c`, `pdoms c`, `fdoms c j`, `es c j`,
     `mk c j`, `ihs c j`, `Rb c j`, `CL_Semantics_chainFrame KK a rho`, `a c`]
    (MATCH_MP CL_Semantics_iotaEqAV_law
      (ASSUME ``CL_SetTheory (L:'V CL_SetTheory_ops)``))) >>
  asm_rewrite_tac [] >>
  metis_tac [CL_Semantics_chainFrame_apply, CL_Semantics_mem_iotaEqsAV]
QED

(* Lean: ConLeche.Semantics.hEq_iotaEqsAV_of  Semantics_Tower_BlockRecTower.lean:1142 *)
Theorem CL_Semantics_hEq_iotaEqsAV_of:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(KK:num) (RecTy:num -> CL_Term_Term) (nCt:num -> num) (pdoms:num -> CL_Term_Term list) (fdoms:num -> num -> CL_Term_Term list) (es:num -> num -> CL_Term_Term list) (mk:num -> num -> CL_Term_Term) (ihs:num -> num -> CL_Term_Term list) (Rb:num -> num -> CL_Term_Term) (rho:num -> 'V).
       (!(rs:'V list).
          LENGTH rs = KK ==>
          (!(c:num).
             c < KK ==> L.Mem (CL_List_getD rs c (CL_SetTheory_pt L)) (CL_Semantics_interp L rho (RecTy c))) ==>
          (!(c:num).
             c < KK ==>
             (!(j:num).
                j < nCt c ==>
                CL_Semantics_FieldsOkB L 0 (CL_Semantics_consList rs rho) (pdoms c ++ fdoms c j) /\
                (!(ys:'V list).
                   CL_Semantics_SpineFit L (CL_Semantics_consList rs rho) (pdoms c ++ fdoms c j) ys ==>
                   CL_Semantics_WellDenoted L (CL_Semantics_consList ys (CL_Semantics_consList rs rho))
                     (CL_Term_Term_mkAppN
                        (CL_Term_Term_bvar (LENGTH (pdoms c) + LENGTH (fdoms c j) + (KK - 1 - c)))
                        (CL_Semantics_prefVarsAV (LENGTH (pdoms c)) (LENGTH (fdoms c j)) ++ es c j ++
                           [mk c j])) /\
                   CL_Semantics_WellDenoted L (CL_Semantics_consList ys (CL_Semantics_consList rs rho))
                     (CL_Semantics_instsAV 0 (ihs c j) (Rb c j)))))) ==>
       (!(rs:'V list).
          LENGTH rs = KK ==>
          (!(c:num).
             c < KK ==> L.Mem (CL_List_getD rs c (CL_SetTheory_pt L)) (CL_Semantics_interp L rho (RecTy c))) ==>
          (!(e:CL_Term_Term).
             MEM e (CL_Semantics_iotaEqsAV KK nCt pdoms fdoms es mk ihs Rb) ==>
             L.Mem (CL_Semantics_interp L (CL_Semantics_consList rs rho) e) (CL_SetTheory_univZero L) /\
             CL_Semantics_WellDenoted L (CL_Semantics_consList rs rho) e)))
Proof
  gen_tac >> disch_tac >> rpt gen_tac >> disch_tac >>
  gen_tac >> disch_tac >> disch_tac >>
  qspecl_then [`KK`, `nCt`, `pdoms`, `fdoms`, `es`, `mk`, `ihs`, `Rb`,
    `\e. L.Mem (CL_Semantics_interp L (CL_Semantics_consList rs rho) e)
      (CL_SetTheory_univZero L) /\ CL_Semantics_WellDenoted L (CL_Semantics_consList rs rho) e`]
    (match_mp_tac o BETA_RULE) CL_Semantics_forall_iotaEqsAV >>
  rpt strip_tac
  >- (irule CL_Semantics_iotaEqAV_univZero >> (first_assum ACCEPT_TAC)) >>
  irule (MATCH_MP CL_Semantics_wd_iotaEqAV
    (ASSUME ``CL_SetTheory (L:'V CL_SetTheory_ops)``)) >>
  first_x_assum (qspecl_then [`rs`] mp_tac) >> simp [] >>
  disch_then (qspecl_then [`c`] mp_tac) >> simp [] >>
  disch_then (qspecl_then [`j`] mp_tac) >> simp []
QED

(* Lean: ConLeche.Semantics.hCand_iotaEqsAV_of  Semantics_Tower_BlockRecTower.lean:1165 *)
Theorem CL_Semantics_hCand_iotaEqsAV_of:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(KK:num) (RecTy:num -> CL_Term_Term) (nCt:num -> num) (pdoms:num -> CL_Term_Term list) (fdoms:num -> num -> CL_Term_Term list) (es:num -> num -> CL_Term_Term list) (mk:num -> num -> CL_Term_Term) (ihs:num -> num -> CL_Term_Term list) (Rb:num -> num -> CL_Term_Term) (rho:num -> 'V) (cand:num -> 'V).
       (!(c:num). c < KK ==> L.Mem (cand c) (CL_Semantics_interp L rho (RecTy c))) ==>
       (!(c:num).
          c < KK ==>
          (!(j:num).
             j < nCt c ==>
             (!(xs:'V list) (fs:'V list).
                LENGTH xs = LENGTH (pdoms c) ==>
                CL_Semantics_SpineFit L (CL_Semantics_chainFrame KK cand rho) (pdoms c ++ fdoms c j)
                  (xs ++ fs) ==>
                FOLDL (CL_SetTheory_app L) (cand c)
                  (xs ++
                     MAP
                       (CL_Semantics_interp L
                          (CL_Semantics_consList (xs ++ fs) (CL_Semantics_chainFrame KK cand rho)))
                       (es c j ++ [mk c j])) =
                  CL_Semantics_interp L
                    (CL_Semantics_consList
                       (MAP
                          (CL_Semantics_interp L
                             (CL_Semantics_consList (xs ++ fs) (CL_Semantics_chainFrame KK cand rho)))
                          (ihs c j))
                       (CL_Semantics_consList (xs ++ fs) (CL_Semantics_chainFrame KK cand rho)))
                    (Rb c j)))) ==>
       (?(a:num -> 'V).
          (!(c:num). c < KK ==> L.Mem (a c) (CL_Semantics_interp L rho (RecTy c))) /\
          (!(e:CL_Term_Term).
             MEM e (CL_Semantics_iotaEqsAV KK nCt pdoms fdoms es mk ihs Rb) ==>
             L.Mem (CL_SetTheory_pt L) (CL_Semantics_interp L (CL_Semantics_chainFrame KK a rho) e))))
Proof
  rpt strip_tac >> qexists_tac `cand` >> conj_tac >- (first_assum ACCEPT_TAC) >>
  qspecl_then [`KK`, `nCt`, `pdoms`, `fdoms`, `es`, `mk`, `ihs`, `Rb`,
    `\e. L.Mem (CL_SetTheory_pt L)
      (CL_Semantics_interp L (CL_Semantics_chainFrame KK cand rho) e)`]
    (match_mp_tac o BETA_RULE) CL_Semantics_forall_iotaEqsAV >>
  rpt strip_tac >>
  irule (Q.SPECL [`KK`, `c`, `pdoms c`, `fdoms c j`, `es c j`,
     `mk c j`, `ihs c j`, `Rb c j`, `CL_Semantics_chainFrame KK cand rho`, `cand c`]
    (MATCH_MP CL_Semantics_pt_mem_iotaEqAV_of
      (ASSUME ``CL_SetTheory (L:'V CL_SetTheory_ops)``))) >>
  metis_tac [CL_Semantics_chainFrame_apply]
QED

(* Lean: ConLeche.Semantics.towerWalkA_of_spines_body  Semantics_Tower_BlockRecTower.lean:1187 *)
Theorem CL_Semantics_towerWalkA_of_spines_body:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(CC:CL_Term_Term) (g:'V list -> (num -> 'V) -> 'V) (ds:CL_Term_Term list) (rho:num -> 'V) (acc:'V list).
       (!(ys:'V list).
          CL_Semantics_SpineFit L rho ds ys ==>
          L.Mem (g (acc ++ ys) (CL_Semantics_consList ys rho))
            (CL_Semantics_interp L (CL_Semantics_consList ys rho) CC) /\
          CL_SetTheory_IsTy L (CL_Semantics_interp L (CL_Semantics_consList ys rho) CC)) ==>
       CL_Semantics_TowerWalkA L CC g rho acc ds)
Proof
  gen_tac >> disch_tac >> qx_genl_tac [`CC`, `g`] >> Induct_on `ds`
  >- (rw [CL_Semantics_TowerWalkA_def] >>
      first_x_assum (qspec_then `[]` mp_tac) >>
      simp [CL_Semantics_SpineFit_def, CL_Semantics_consList_nil]) >>
  rw [CL_Semantics_TowerWalkA_def] >> first_x_assum irule >>
  rpt strip_tac >> first_x_assum (qspec_then `a::ys` mp_tac) >>
  asm_simp_tac bool_ss [CL_Semantics_SpineFit_def, CL_Semantics_consList_cons,
    GSYM APPEND_ASSOC, APPEND]
QED

(* Lean: ConLeche.Semantics.prefOf  Semantics_Tower_BlockRecTower.lean:1242 *)
Definition CL_Semantics_prefOf_def:
  (CL_Semantics_prefOf : num -> 'V list -> 'V list) (rP:num) (ys:'V list) = TAKE rP ys
End

(* Lean: ConLeche.Semantics.idxOf  Semantics_Tower_BlockRecTower.lean:1245 *)
Definition CL_Semantics_idxOf_def:
  (CL_Semantics_idxOf : num -> 'V list -> 'V list) (rP:num) (ys:'V list) = CL_List_dropLast (DROP rP ys)
End

(* Lean: ConLeche.Semantics.majOf  Semantics_Tower_BlockRecTower.lean:1248 *)
Definition CL_Semantics_majOf_def:
  (CL_Semantics_majOf : 'V CL_SetTheory_ops -> 'V list -> 'V) (L:'V CL_SetTheory_ops) (ys:'V list) =
    CL_List_headD (REVERSE ys) (CL_SetTheory_pt L)
End

(* Lean: ConLeche.Semantics.prefOf_split  Semantics_Tower_BlockRecTower.lean:1252 *)
Theorem CL_Semantics_prefOf_split:
  !(rP:num) (xs:'V list) (is:'V list) (t:'V).
    LENGTH xs = rP ==> CL_Semantics_prefOf rP (xs ++ (is ++ [t])) = xs
Proof
  rw [CL_Semantics_prefOf_def, TAKE_APPEND1]
QED

(* Lean: ConLeche.Semantics.idxOf_split  Semantics_Tower_BlockRecTower.lean:1257 *)
Theorem CL_Semantics_idxOf_split:
  !(rP:num) (xs:'V list) (is:'V list) (t:'V).
    LENGTH xs = rP ==> CL_Semantics_idxOf rP (xs ++ (is ++ [t])) = is
Proof
  rw [CL_Semantics_idxOf_def, DROP_APPEND, arithmeticTheory.SUB_EQ_0, DROP_def] >>
  Induct_on `is` >> simp [CL_List_dropLast_def] >>
  Cases_on `is` >> gvs [CL_List_dropLast_def]
QED

(* Lean: ConLeche.Semantics.majOf_split  Semantics_Tower_BlockRecTower.lean:1262 *)
Theorem CL_Semantics_majOf_split:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==> (!(xs:'V list) (is:'V list) (t:'V). CL_Semantics_majOf L (xs ++ (is ++ [t])) = t)
Proof
  simp [CL_Semantics_majOf_def, REVERSE_APPEND, CL_List_headD_def]
QED

(* Lean: ConLeche.Semantics.GraphFamData  Semantics_Tower_BlockRecTower.lean:1266 *)
Definition CL_Semantics_GraphFamData_def:
  CL_Semantics_GraphFamData (L:'V CL_SetTheory_ops) (ell:num) (KK:num) (rP:num -> num)
    (rds:num -> CL_Term_Term list)
    (concl:num -> CL_Term_Term)
    (rho:num -> 'V)
    (Is:'V list -> num -> 'V)
    (Cr:'V list -> num -> 'V)
    (tupOf:num -> 'V list -> 'V)
    kit <=>
    (!(c:num).
       c < KK ==>
       (!(ys:'V list).
          CL_Semantics_SpineFit L rho (rds c) ys ==>
          LENGTH (CL_Semantics_prefOf (rP c) ys) = rP c /\
          ys = CL_Semantics_prefOf (rP c) ys ++ (CL_Semantics_idxOf (rP c) ys ++ [CL_Semantics_majOf L ys]) /\
          L.Mem (tupOf c (CL_Semantics_idxOf (rP c) ys)) (Is (CL_Semantics_prefOf (rP c) ys) c) /\
          L.Mem (CL_Semantics_majOf L ys)
            (CL_SetTheory_app L (Cr (CL_Semantics_prefOf (rP c) ys) c)
               (tupOf c (CL_Semantics_idxOf (rP c) ys))))) /\
    (!(c:num).
       c < KK ==>
       (!(ys:'V list).
          CL_Semantics_SpineFit L rho (rds c) ys ==>
          kit (CL_Semantics_prefOf (rP c) ys)
            (CL_SetTheory_tagged L c (tupOf c (CL_Semantics_idxOf (rP c) ys)) (CL_Semantics_majOf L ys)) =
            CL_Semantics_interp L (CL_Semantics_consList ys rho) (concl c)))
End
