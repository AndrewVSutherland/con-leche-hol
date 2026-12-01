Theory CL3_Model_Inductives_BlockRuleFit_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Prelude CLT_SetModel_TupleTower CLT_Kernel_Env CLT_Term_Syntax CLT_SetTheory_Derive_Pt CLT_Kernel_Name
  CLT_Semantics_Interp CLT_Semantics_Sat CLT_SetTheory_Core CLT_SetTheory_Derive_Graphs CLT_Model_Env_EnvModel
  CL3_Model_Inductives_BlockRep_1 CL3_Model_Inductives_BlockRep_2 CL3_Model_Inductives_BlockRep_3
  CL3_Model_Inductives_BlockRep_4 CL3_Model_Inductives_BlockRep_5 CL3_Semantics_Tower_SumTower_1
  CL3_Semantics_Tower_SumTower_2 CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4
  CL3_Semantics_Tower_SumTower_5 CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7
  CL3_Semantics_Tower_SumTower_8 CL3_Semantics_Tower_SumTower_9 CL3_Semantics_Tower_SumTower_10
  CL3_Semantics_Tower_SumTower_11 CL3_Semantics_Tower_SumTower_12 CL3_Semantics_Tower_SumTower_13
  CL3_Semantics_Tower_SumTower_14 CL3_Semantics_Tower_SumTower_15 CL3_Semantics_Tower_SumTower_16
  CL3_Semantics_Tower_SumTower_17 CL3_Semantics_Tower_SumTower_18 CL3_Semantics_Tower_SumTower_19
  CL3_Semantics_Tower_SumTower_20 CL3_Semantics_Tower_SumTower_21 CL3_Semantics_Tower_SumTower_22
  CL3_Semantics_Tower_SumTower_23 CL3_Semantics_Tower_SumTower_24 CL3_Model_Inductives_FixKit_1
  CL3_Model_Inductives_FixKit_2 CL3_Model_Inductives_FixKit_3 CL3_Model_Inductives_FixKit_4
  CL3_Model_Inductives_FixKit_5 CL3_Model_Inductives_FixKit_6 CL3_Model_Inductives_FixKit_7
  CL3_Model_Inductives_FixKit_8 CL3_Model_Inductives_FixKit_9 CL3_Model_Inductives_FixKit_10
  CL3_Model_Inductives_FixKit_11 CL3_Model_Inductives_FixKit_12 CL3_Model_Inductives_FixKit_13
  CL3_Model_Inductives_FixKit_14 CL3_Model_Inductives_FixKit_15 CL3_Model_Inductives_FixKit_16
  CL3_Model_Inductives_FixKit_17 CL3_Model_Inductives_FixKit_18 CL3_Semantics_Tower_FixTower_1
  CL3_Semantics_Tower_FixTower_2 CL3_Semantics_Tower_FixTower_3 CL3_Semantics_Tower_FixTower_4
  CL3_Semantics_Tower_FixTower_5 CL3_Semantics_Tower_FixTower_6 CL3_Semantics_Tower_FixTower_7
  CL3_Semantics_Tower_FixTower_8 CL3_Semantics_Tower_FixTower_9 CL3_Semantics_Tower_FixTower_10
  CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3
  CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6
  CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9
  CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12
  CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14 CL3_Kernel_Inductives_FieldTele_1
  CL3_Kernel_Inductives_FieldTele_2 CL3_Kernel_Inductives_FieldTele_3 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_Inductives_SumKit_1
  CL3_Model_Inductives_SumKit_2 CL3_Model_Inductives_SumKit_3 CL3_Model_Inductives_SumKit_4
  CL3_Model_Inductives_SumKit_5 CL3_Model_Inductives_SumKit_6 CL3_Model_Inductives_SumKit_7
  CL3_Model_Inductives_SumKit_8 CL3_Model_Inductives_SumKit_9 CL3_Model_Inductives_BlockData_1
  CL3_Model_Inductives_BlockData_2 CL3_Model_Inductives_StructEntryKit_1 CL3_Model_Inductives_StructEntryKit_2
  CL3_Model_Inductives_StructEntryKit_3 CL3_Model_Inductives_StructEntryKit_4
  CL3_Model_Inductives_StructEntryKit_5 CL3_Model_Inductives_StructEntryKit_6
  CL3_Model_Inductives_StructEntryKit_7 CL3_Model_Inductives_StructEntryKit_8
  CL3_Model_Inductives_StructEntryKit_9 CL3_Model_Inductives_BlockRuleFit_1 CL3_Model_Inductives_BlockRuleFit_2
  CL3_Model_Inductives_BlockRuleFit_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

fun conjunct_at n th = List.nth (CONJUNCTS th, n);

(* Lean: ConLeche.Model.blockDeclaredFit_srcVals_zero  Model_Inductives_BlockRuleFit.lean:466 *)
Theorem CL_Model_blockDeclaredFit_srcVals_zero:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envC:CL_Env) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       (!(names:CL_Name list) (lps:CL_Name list) (d:'V CL_Model_BlockData).
          CL_Model_BlockModelAt L envC (FST mpC) names d ==>
          (!(mm:num) (j:num) (ctor:CL_ConstantVal # num).
             oEL j (d.ctorsM mm) = SOME ctor ==>
             CL_Model_BlockCtorFacts L envC (FST mpC) d lps mm j ctor ==>
             d.large ==>
             (!(psi:CL_Name -> num).
                CL_Model_BlockData_w d psi = 0 ==>
                (!(sigma:num -> 'V).
                   CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_params d psi)) sigma <=>
                     CL_Semantics_Sat L (REVERSE (TAKE d.nP (d.dsF mm j psi))) sigma) ==>
                LENGTH (CL_Model_BlockData_IdsM d mm psi) = CL_Model_BlockData_nIdxAt d mm ==>
                (!(rho:num -> 'V) (ps:'V list).
                   CL_Semantics_SpineFit L rho (CL_Model_BlockData_params d psi) ps ==>
                   mm < CL_Model_BlockData_N d ==>
                   (!(t:'V).
                      L.Mem t (CL_Model_BlockData_idx L d psi (CL_Semantics_consList ps rho) mm) ==>
                      (!(fs:'V list).
                         CL_Model_BlockData_DeclaredFit L d psi (CL_Semantics_consList ps rho) t mm j fs ==>
                         fs =
                           CL_Semantics_srcVals L
                             (CL_Semantics_isOfW L (d.uM mm psi) (CL_Model_BlockData_nIdxAt d mm) t)
                             (CL_Semantics_srcList (CL_List_getD (CL_Model_BlockData_Ess d mm psi) j [])
                                (LENGTH (CL_List_getD (CL_Model_BlockData_Fss d mm psi) j []))))))))))
Proof
  rpt strip_tac >>
  `CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_params d psi))
    (CL_Semantics_consList ps rho)` by metis_tac [CL_Model_BlockData_satOfSpine] >>
  `CL_Semantics_IdxOk L (d.uM mm psi) (CL_Semantics_consList ps rho)
    (CL_Model_BlockData_IdsM d mm psi)` by
    (qpat_x_assum `CL_Model_BlockModelAt _ _ _ _ _`
       (irule o conjunct_at 1 o REWRITE_RULE [CL_Model_BlockModelAt_def]) >>
     simp []) >>
  `LENGTH (CL_List_getD (CL_Model_BlockData_Ess d mm psi) j []) =
   LENGTH (CL_Model_BlockData_IdsM d mm psi)` by
    (`CL_List_getD (CL_Model_BlockData_Ess d mm psi) j [] = d.esF mm j psi` by
       (simp [CL_Model_BlockData_Ess_def, CL_Model_BlockData_cds_def] >>
        metis_tac [CL_Model_essOfR_fixCtorDataList_getD]) >>
     qpat_x_assum `CL_Model_BlockCtorFacts _ _ _ _ _ _ _ _`
       (assume_tac o conjunct_at 3 o REWRITE_RULE [CL_Model_CtorDataI_def] o
        conjunct_at 0 o REWRITE_RULE [CL_Model_BlockCtorDataI_def] o
        conjunct_at 2 o REWRITE_RULE [CL_Model_BlockCtorFacts_def]) >>
     simp []) >>
  qpat_assum `CL_SetTheory L` (fn set =>
    qpat_x_assum `L.Mem t (CL_Model_BlockData_idx _ _ _ _ _)`
      (strip_assume_tac o MATCH_MP (MATCH_MP CL_Semantics_mem_idxSet_elim set) o
       REWRITE_RULE [CL_Model_BlockData_idx_def])) >>
  qpat_x_assum `t = CL_Semantics_tupW _ _ _` SUBST_ALL_TAC >>
  fs [CL_Model_BlockData_DeclaredFit_def] >>
  `CL_Semantics_isOfW L (d.uM mm psi) (CL_Model_BlockData_nIdxAt d mm)
     (CL_Semantics_tupW L (d.uM mm psi) is) = is` by
     metis_tac [CL_Semantics_isOfW_tupW] >>
  `CL_Semantics_idxValsAt L (CL_Semantics_consList ps rho)
     (CL_List_getD (CL_Model_BlockData_Ess d mm psi) j []) fs = is` by
    (`LENGTH is = LENGTH (CL_Model_BlockData_IdsM d mm psi)` by
       metis_tac [CL_Semantics_SpineFit_length_eq] >>
     simp [CL_Semantics_idxValsAt_def, LIST_EQ_REWRITE] >>
     rpt strip_tac >>
     qpat_x_assum `!l. l < LENGTH (CL_Model_BlockData_IdsM _ _ _) ==> _`
       (qspec_then `x` mp_tac) >>
     `CL_SetTheory_Tower_projS L x (CL_Semantics_tupW L (d.uM mm psi) is) =
      CL_List_getD is x (CL_SetTheory_pt L)` by metis_tac [CL_Semantics_projS_tupW] >>
     simp [EL_MAP, CL_List_getD_def, oEL_THM, CL_Option_getD_def]) >>
  simp [] >>
  irule CL_Semantics_srcVals_of_fit >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  qexists_tac `CL_Semantics_consList ps rho` >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  rpt strip_tac >> irule CL_Model_blockCtorFieldProp >> metis_tac []
QED

(* Lean: ConLeche.Model.blockRuleDeclaredFit_any  Model_Inductives_BlockRuleFit.lean:510 *)
Theorem CL_Model_blockRuleDeclaredFit_any:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envC:CL_Env) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       (!(names:CL_Name list) (lps:CL_Name list) (d:'V CL_Model_BlockData).
          CL_Model_BlockModelAt L envC (FST mpC) names d ==>
          (!(mm:num) (j:num) (ctor:CL_ConstantVal # num).
             oEL j (d.ctorsM mm) = SOME ctor ==>
             CL_Model_BlockCtorFacts L envC (FST mpC) d lps mm j ctor ==>
             mm < d.k ==>
             (!(psi:CL_Name -> num) (psij:CL_Name -> num).
                (!(q:CL_Name). MEM q (FST ctor).levelParams ==> psij q = psi q) ==>
                (CL_Model_BlockData_w d psi = 0 ==> d.large) ==>
                (CL_Model_BlockData_w d psi = 0 ==> LENGTH (d.ctorsM mm) <= 1) ==>
                (!(sigma:num -> 'V).
                   CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_params d psi)) sigma <=>
                     CL_Semantics_Sat L (REVERSE (TAKE d.nP (d.dsF mm j psi))) sigma) ==>
                (!(rho:num -> 'V) (ps:'V list) (is:'V list) (ys:CL_Term_Term list).
                   CL_Semantics_SpineFit L rho (CL_Model_BlockData_params d psi) ps ==>
                   CL_Semantics_SpineFit L (CL_Semantics_consList ps rho) (CL_Model_BlockData_IdsM d mm psi)
                     is ==>
                   CL_Semantics_SpineFit L rho (CL_Model_BlockData_params d psi)
                     (MAP (CL_Semantics_interp L rho) (TAKE d.nP ys)) ==>
                   CL_Semantics_SpineFit L
                     (CL_Semantics_consList (MAP (CL_Semantics_interp L rho) (TAKE d.nP ys)) rho)
                     (CL_List_getD (CL_Model_BlockData_Fss d mm psi) j [])
                     (MAP (CL_Semantics_interp L rho) (DROP d.nP ys)) ==>
                   (CL_Model_BlockData_w d psi = 0 ==>
                    MAP
                      (CL_Semantics_interp L
                         (CL_Semantics_consList (MAP (CL_Semantics_interp L rho) (DROP d.nP ys))
                            (CL_Semantics_consList (MAP (CL_Semantics_interp L rho) (TAKE d.nP ys)) rho)))
                      (CL_List_getD (CL_Model_BlockData_Ess d mm psi) j []) =
                      is) ==>
                   L.Mem (CL_Semantics_interp L rho (CL_Term_Term_mkAppN (FST mpC (FST ctor).name psij) ys))
                     (FOLDL (CL_SetTheory_app L)
                        (CL_Semantics_interp L rho (FST mpC (CL_Model_BlockData_memberName d mm) psi))
                        (ps ++ is)) ==>
                   CL_Model_BlockData_DeclaredFit L d psi (CL_Semantics_consList ps rho)
                     (CL_Model_BlockData_tup L d psi mm is)
                     mm
                     j
                     (MAP (CL_Semantics_interp L rho) (DROP d.nP ys)))))))
Proof
  rpt strip_tac >>
  Cases_on `CL_Model_BlockData_w d psi = 0`
  >- (irule CL_Model_blockRuleDeclaredFit_sq >> metis_tac []) >>
  fs [CL_Model_BlockCtorFacts_def] >>
  irule CL_Model_blockRuleDeclaredFit_run >> metis_tac []
QED

(* Lean: ConLeche.Model.blockCtorMajor_value  Model_Inductives_BlockRuleFit.lean:542 *)
Theorem CL_Model_blockCtorMajor_value:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envC:CL_Env) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       (!(names:CL_Name list) (d:'V CL_Model_BlockData) (TT:CL_Name).
          CL_Model_BlockModelAt L envC (FST mpC) names d ==>
          (!(mm:num) (j:num) (ctor:CL_ConstantVal # num).
             oEL j (d.ctorsM mm) = SOME ctor ==>
             CL_Env_findQ envC (FST ctor).name =
               SOME (CL_ConstantInfo_ctorInfo (FST ctor) d.nP (SND ctor) TT) ==>
             mm < CL_Model_BlockData_N d ==>
             (!(psi:CL_Name -> num) (psij:CL_Name -> num).
                (!(q:CL_Name). MEM q (FST ctor).levelParams ==> psij q = psi q) ==>
                (!(rho:num -> 'V) (ys:CL_Term_Term list).
                   CL_Semantics_SpineFit L rho (CL_Model_BlockData_params d psi)
                     (MAP (CL_Semantics_interp L rho) (TAKE d.nP ys)) ==>
                   CL_Semantics_SpineFit L
                     (CL_Semantics_consList (MAP (CL_Semantics_interp L rho) (TAKE d.nP ys)) rho)
                     (CL_List_getD (CL_Model_BlockData_Fss d mm psi) j [])
                     (MAP (CL_Semantics_interp L rho) (DROP d.nP ys)) ==>
                   CL_Semantics_interp L rho (CL_Term_Term_mkAppN (FST mpC (FST ctor).name psij) ys) =
                     d.inj psi mm j (MAP (CL_Semantics_interp L rho) (DROP d.nP ys)))))))
Proof
  rpt strip_tac >>
  `FST mpC (FST ctor).name psij = FST mpC (FST ctor).name psi` by
    (qpat_x_assum `CL_Env_findQ _ _ = SOME _` (fn find =>
       let val (lhs,rhs) = dest_eq (concl find) in
         qpat_x_assum `CL_Model_EnvModel _ _ _`
           (mp_tac o Q.SPECL [`psij`, `psi`] o (fn th => MATCH_MP th find) o
            SPECL [rand lhs, rand rhs] o
            conjunct_at 5 o REWRITE_RULE [CL_Model_EnvModel_def])
       end) >>
     simp [CL_ConstantInfo_toConstantVal_def]) >>
  simp [CL_Model_interp_mkAppN_foldl] >>
  `MAP (CL_Semantics_interp L rho) ys =
   MAP (CL_Semantics_interp L rho) (TAKE d.nP ys) ++
   MAP (CL_Semantics_interp L rho) (DROP d.nP ys)` by
    (ONCE_REWRITE_TAC [GSYM MAP_APPEND] >> REWRITE_TAC [TAKE_DROP]) >>
  pop_assum (fn th => ONCE_REWRITE_TAC [th]) >>
  qpat_x_assum `CL_Model_BlockModelAt _ _ _ _ _`
    (irule o conjunct_at 6 o REWRITE_RULE [CL_Model_BlockModelAt_def]) >>
  metis_tac []
QED
