Theory CL3_Model_Inductives_BlockRecData_17
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Inductives_StructParts CLT_Term_Syntax CLT3_Kernel_Inductives_BlockShape CLT_SetTheory_Derive_Pt
  CLT_Kernel_Expr CLT_Kernel_Name CLT_Semantics_Interp CLT_Semantics_WellDenoted CLT_Model_Env_Laws
  CLT_Kernel_CoreDefs CLT_Kernel_Level CLT_Kernel_Env CLT_SetTheory_Core CLT_Model_Env_EnvModel
  CLT_Verify_Level CLT_Semantics_Tower_TowerKit CLT3_Kernel_Env CLT_Kernel_Basis_Names CL_SetTheory_Derive_Pt_2
  CLT_Verify_Denote CL3_Model_Inductives_BlockRecLaw_1 CL3_Model_Inductives_BlockRecLaw_2
  CL3_Model_Inductives_BlockRecLaw_3 CL3_Model_Inductives_BlockRecLaw_4 CL3_Model_Inductives_BlockRecLaw_5
  CL3_Model_Inductives_BlockRecLaw_6 CL3_Model_Inductives_BlockRecLaw_7 CL3_Model_Inductives_BlockRecLaw_8
  CL3_Model_Inductives_BlockRecLaw_9 CL3_Model_Inductives_BlockRecLaw_10
  CL3_Model_Inductives_BlockRecAssembly_1 CL3_Model_Inductives_BlockRecAssembly_2
  CL3_Model_Inductives_BlockRecAssembly_3 CL3_Model_Inductives_BlockRecAssembly_4
  CL3_Model_Inductives_BlockRecAssembly_5 CL3_Model_Inductives_BlockRecAssembly_6
  CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3
  CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6
  CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9
  CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12
  CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14 CL3_Model_Inductives_BlockRecMem_1
  CL3_Model_Inductives_BlockRecMem_2 CL3_Model_Inductives_BlockRecMem_3 CL3_Model_Inductives_BlockRecMem_4
  CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Model_Inductives_FixKit_1 CL3_Model_Inductives_FixKit_2 CL3_Model_Inductives_FixKit_3
  CL3_Model_Inductives_FixKit_4 CL3_Model_Inductives_FixKit_5 CL3_Model_Inductives_FixKit_6
  CL3_Model_Inductives_FixKit_7 CL3_Model_Inductives_FixKit_8 CL3_Model_Inductives_FixKit_9
  CL3_Model_Inductives_FixKit_10 CL3_Model_Inductives_FixKit_11 CL3_Model_Inductives_FixKit_12
  CL3_Model_Inductives_FixKit_13 CL3_Model_Inductives_FixKit_14 CL3_Model_Inductives_FixKit_15
  CL3_Model_Inductives_FixKit_16 CL3_Model_Inductives_FixKit_17 CL3_Model_Inductives_FixKit_18
  CL3_Verify_Denote_ConstsBound_1 CL3_Verify_Denote_ConstsBound_2 CL3_Model_Levels_1 CL3_Model_Levels_2
  CL3_Model_Inductives_BlockStageRec_1 CL3_Model_Inductives_BlockStageRec_2
  CL3_Model_Inductives_BlockStageRec_3 CL3_Model_Inductives_BlockStageRec_4
  CL3_Model_Inductives_BlockStageRec_5 CL3_Model_Inductives_BlockStageRec_6 CL3_Semantics_Tower_BlockRecTower_1
  CL3_Semantics_Tower_BlockRecTower_2 CL3_Semantics_Tower_BlockRecTower_3 CL3_Semantics_Tower_BlockRecTower_4
  CL3_Semantics_Tower_BlockRecTower_5 CL3_Semantics_Tower_BlockRecTower_6 CL3_Verify_Inductives_RecStage_1
  CL3_Verify_Inductives_RecStage_2 CL3_Verify_Inductives_RecStage_3 CL3_Verify_Inductives_BlockWF_1
  CL3_Verify_Inductives_BlockWF_2 CL3_Verify_Inductives_BlockWF_3 CL3_Verify_Inductives_BlockWF_4
  CL3_Model_Rules_DefEqSoundKit_1 CL3_Model_Inductives_BlockRecData_1 CL3_Model_Inductives_BlockRecData_2
  CL3_Model_Inductives_BlockRecData_3 CL3_Model_Inductives_BlockRecData_4 CL3_Model_Inductives_BlockRecData_5
  CL3_Model_Inductives_BlockRecData_7 CL3_Model_Inductives_BlockRecData_8 CL3_Model_Inductives_BlockRecData_9
  CL3_Model_Inductives_BlockRecData_10 CL3_Model_Inductives_BlockRecData_11
  CL3_Model_Inductives_BlockRecData_12 CL3_Model_Inductives_BlockRecData_13
  CL3_Model_Inductives_BlockRecData_14 CL3_Model_Inductives_BlockRecData_15
  CL3_Model_Inductives_BlockRecData_16
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.BlockRuleDataB  Model_Inductives_BlockRecData.lean:1723 *)
Definition CL_Model_BlockRuleDataB_def:
  (CL_Model_BlockRuleDataB : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list -> CL_BlockShape -> num -> CL_Env -> (CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list -> ((CL_Name -> num) -> num) -> (num -> num) -> ((CL_Name -> num) -> num -> CL_Term_Term list) -> ((CL_Name -> num) -> num -> num -> CL_Term_Term list) -> ((CL_Name -> num) -> num -> num -> CL_Term_Term list) -> ((CL_Name -> num) -> num -> num -> CL_Term_Term list) -> ((CL_Name -> num) -> num -> num -> CL_Term_Term) -> ((CL_Name -> num) -> num -> num -> CL_Term_Term) -> ((CL_Name -> num) -> CL_Term_Term) -> (CL_Name -> num) -> num -> num -> CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list)) -> CL_ConstantVal # num -> CL_RecRule -> CL_Expr -> bool)
    (L:'V CL_SetTheory_ops)
    (envC:CL_Env)
    (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)
    (p:CL_BlockShape)
    (nP:num)
    (env3:CL_Env)
    (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list)
    (s:(CL_Name -> num) -> num)
    (nCt:num -> num)
    (pdoms0:(CL_Name -> num) -> num -> CL_Term_Term list)
    (fdoms0:(CL_Name -> num) -> num -> num -> CL_Term_Term list)
    (es0:(CL_Name -> num) -> num -> num -> CL_Term_Term list)
    (ihs:(CL_Name -> num) -> num -> num -> CL_Term_Term list)
    (mk0:(CL_Name -> num) -> num -> num -> CL_Term_Term)
    (Rb0:(CL_Name -> num) -> num -> num -> CL_Term_Term)
    (ctorTy:(CL_Name -> num) -> CL_Term_Term)
    (phi:CL_Name -> num)
    (j:num)
    (i:num)
    (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list)))
    (ctor:CL_ConstantVal # num)
    (rl:CL_RecRule)
    (rhs:CL_Expr) <=>
    !(us:CL_Level list).
      LENGTH us = LENGTH (FST r).levelParams ==>
      CL_Level_eval (CL_Level_substFn phi (FST r).levelParams us) (CL_structElimLevel p.elim p.large) <> 0 ==>
      (!(usj:CL_Level list) (rho:num -> 'V) (xs:CL_Term_Term list) (ys:CL_Term_Term list) (restR:CL_Term_Term) (restC:CL_Term_Term).
         LENGTH xs = CL_BlockShape_majorIdxAt p j ==>
         LENGTH ys = nP + SND ctor ==>
         LENGTH usj = LENGTH (FST ctor).levelParams ==>
         CL_Level_substFn phi (FST ctor).levelParams usj =
           CL_Level_substFn phi (FST ctor).levelParams
             (FST
                (CL_recFireComparands rl nP (FST r).levelParams us (FST ctor).levelParams []
                   (CL_BlockShape_rulePrefixAt p j))) ==>
         (!(y:CL_Term_Term). MEM y ys ==> CL_Semantics_WellDenoted L rho y) ==>
         (CL_Semantics_interp L rho
            (CL_Term_Term_mkAppN (FST mpC (FST ctor).name (CL_Level_substFn phi (FST ctor).levelParams usj))
               ys) =
            CL_SetTheory_pt L ==>
          CL_Model_IotaIndexPin L rho restC nP (CL_BlockShape_majorIdxAt p j)
            (CL_BlockShape_rulePrefixAt p j)
            xs) ==>
         CL_Model_TeleFitPA L rho
           (CL_Model_blockRecTyAV (FST mpC) envC rs (CL_Level_substFn phi (FST r).levelParams us) j)
           (xs ++
              [CL_Term_Term_mkAppN
                 (FST mpC (FST ctor).name (CL_Level_substFn phi (FST ctor).levelParams usj))
                 ys])
           restR ==>
         CL_Model_TeleFitPA L rho (ctorTy (CL_Level_substFn phi (FST ctor).levelParams usj)) ys restC ==>
         CL_Semantics_SpineFit L rho
           (pdoms0 (CL_Level_substFn phi (FST r).levelParams us) j ++
              fdoms0 (CL_Level_substFn phi (FST r).levelParams us) j i)
           (MAP (CL_Semantics_interp L rho) (TAKE (CL_BlockShape_rulePrefixAt p j) xs) ++
              MAP (CL_Semantics_interp L rho) (DROP nP ys)) /\
         MAP
           (CL_Semantics_interp L
              (CL_Semantics_consList
                 (MAP (CL_Semantics_interp L rho) (TAKE (CL_BlockShape_rulePrefixAt p j) xs) ++
                    MAP (CL_Semantics_interp L rho) (DROP nP ys))
                 rho))
           (es0 (CL_Level_substFn phi (FST r).levelParams us) j i) =
           MAP (CL_Semantics_interp L rho) (DROP (CL_BlockShape_rulePrefixAt p j) xs) /\
         CL_Semantics_interp L
           (CL_Semantics_consList
              (MAP (CL_Semantics_interp L rho) (TAKE (CL_BlockShape_rulePrefixAt p j) xs) ++
                 MAP (CL_Semantics_interp L rho) (DROP nP ys))
              rho)
           (mk0 (CL_Level_substFn phi (FST r).levelParams us) j i) =
           CL_Semantics_interp L rho
             (CL_Term_Term_mkAppN (FST mpC (FST ctor).name (CL_Level_substFn phi (FST ctor).levelParams usj))
                ys) /\
         (!(a:num -> 'V).
            (!(c':num).
               c' < LENGTH rs ==>
               CL_Semantics_interp L rho
                 (CL_Model_blockRecLeafAV (FST mpC) envC rs s
                    (CL_Model_blockRecEqs nCt rs pdoms0 fdoms0 es0 ihs mk0 Rb0)
                    (CL_Level_substFn phi (FST r).levelParams us)
                    c') =
                 a c') ==>
            CL_Semantics_interp L rho
              (CL_Term_Term_mkAppN
                 (CL_Model_blockRuleRaOf
                    (CL_Model_blockRecAcv (FST mpC) envC rs s
                       (CL_Model_blockRecEqs nCt rs pdoms0 fdoms0 es0 ihs mk0 Rb0))
                    env3
                    rhs
                    (CL_Level_substFn phi (FST r).levelParams us))
                 (TAKE (CL_BlockShape_rulePrefixAt p j) xs ++ DROP nP ys)) =
              CL_Semantics_interp L
                (CL_Semantics_consList
                   (MAP
                      (CL_Semantics_interp L
                         (CL_Model_blockRuleFrame L (LENGTH rs) a rho (CL_BlockShape_rulePrefixAt p j) nP xs
                            ys))
                      (ihs (CL_Level_substFn phi (FST r).levelParams us) j i))
                   (CL_Semantics_consList
                      (MAP (CL_Semantics_interp L rho) (TAKE (CL_BlockShape_rulePrefixAt p j) xs) ++
                         MAP (CL_Semantics_interp L rho) (DROP nP ys))
                      rho))
                (Rb0 (CL_Level_substFn phi (FST r).levelParams us) j i)) /\
         (!(lds:CL_Term_Term list) (A:CL_Term_Term).
            CL_Model_blockRuleRaOf
              (CL_Model_blockRecAcv (FST mpC) envC rs s
                 (CL_Model_blockRecEqs nCt rs pdoms0 fdoms0 es0 ihs mk0 Rb0))
              env3
              rhs
              (CL_Level_substFn phi (FST r).levelParams us) =
              CL_Semantics_mkLamsAV lds A ==>
            LENGTH lds = CL_BlockShape_rulePrefixAt p j + SND ctor ==>
            CL_Semantics_SpineFit L rho lds
              (MAP (CL_Semantics_interp L rho) (TAKE (CL_BlockShape_rulePrefixAt p j) xs) ++
                 MAP (CL_Semantics_interp L rho) (DROP nP ys))))
End

Theorem blockRecLeafAV_point_local:
  CL_SetTheory L /\ CL_Model_BlockRecLeafOk L env acv rs s eqs /\
  j < LENGTH rs /\
  L.Mem (CL_Semantics_interp L rho (CL_Model_blockRecTyAV acv env rs psi j))
    (CL_SetTheory_univZero L) ==>
  CL_Semantics_interp L rho (CL_Model_blockRecLeafAV acv env rs s eqs psi j) =
    CL_SetTheory_pt L
Proof
  rw [CL_Model_BlockRecLeafOk_def, CL_Model_blockRecLeafAV_def] >>
  first_assum (mp_tac o MATCH_MP (SPEC_ALL CL_Semantics_blockRecAV_facts)) >>
  disch_then (qspecl_then [‘s psi’, ‘LENGTH rs’,
    ‘CL_Model_blockRecTyAV acv env rs psi’, ‘eqs psi’, ‘rho’] mp_tac) >>
  impl_tac >- metis_tac[] >>
  disch_then (qx_choose_then ‘a’ (CONJUNCTS_THEN2 (qspec_then ‘j’ mp_tac) kall_tac)) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  strip_tac >> metis_tac [CL_SetTheory_eq_pt_of_mem_univZero]
QED

Theorem mem_take_append_drop_local:
  MEM a (TAKE k xs ++ DROP n ys) ==> MEM a xs \/ MEM a ys
Proof
  simp [MEM_APPEND] >> metis_tac [TAKE_DROP, MEM_APPEND]
QED

Theorem envModel_acvalParamsAt_local:
  CL_Model_EnvModel L env acv ==> CL_Model_AcvalParamsAt env acv
Proof
  simp [CL_Model_EnvModel_def, CL_Model_AcvalParamsAt_def]
QED

(* Lean: ConLeche.Model.blockRuleRhsOk_base  Model_Inductives_BlockRecData.lean:1807 *)
Theorem CL_Model_blockRuleRhsOk_base:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(R:num -> CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list)) -> bool # CL_RecRule list) (TT:CL_Name) (envC:CL_Env) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       (!(p:CL_BlockShape) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list) (FF:num) (s:(CL_Name -> num) -> num) (nCt:num -> num) (pdoms0:(CL_Name -> num) -> num -> CL_Term_Term list) (fdoms0:(CL_Name -> num) -> num -> num -> CL_Term_Term list) (es0:(CL_Name -> num) -> num -> num -> CL_Term_Term list) (ihs:(CL_Name -> num) -> num -> num -> CL_Term_Term list) (mk0:(CL_Name -> num) -> num -> num -> CL_Term_Term) (Rb0:(CL_Name -> num) -> num -> num -> CL_Term_Term).
          CL_RecStageG CL_CheckMode_verified FF envC p rs ==>
          (!(rc:CL_RecShape). MEM rc p.recs ==> ~MEM rc.cvR.name CL_reservedBasisNames) ==>
          ALL_DISTINCT
            (MAP (\(x:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))). (FST x).name)
               rs) ==>
          CL_Model_BlockRecLeafOk L envC (FST mpC) rs s
            (CL_Model_blockRecEqs nCt rs pdoms0 fdoms0 es0 ihs mk0 Rb0) ==>
          (!(m3:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
             CL_Model_EnvModel L (CL_consBlockRecsR R p 0 rs envC) m3 ==>
             m3 =
               CL_Model_blockRecAcv (FST mpC) envC rs s
                 (CL_Model_blockRecEqs nCt rs pdoms0 fdoms0 es0 ihs mk0 Rb0) ==>
             (!(phi:CL_Name -> num) (j:num) (i:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
                oEL j rs = SOME r ==>
                (!(rhs:CL_Expr).
                   oEL i (FST (SND r)) = SOME rhs ==>
                   (!(ctor:CL_ConstantVal # num) (rl:CL_RecRule).
                      rl.rhs = rhs ==>
                      rl.ctor = (FST ctor).name ==>
                      (!(nP:num).
                         rl.nfields = SND ctor ==>
                         CL_Env_findQ envC (FST ctor).name =
                           SOME (CL_ConstantInfo_ctorInfo (FST ctor) nP (SND ctor) TT) ==>
                         CL_Verify_ConstsBound envC (FST ctor).type ==>
                         (!(ctorTy:(CL_Name -> num) -> CL_Term_Term).
                            (!(psi:CL_Name -> num).
                               CL_Verify_denote (FST mpC) envC psi 0 (FST ctor).type = SOME (ctorTy psi)) ==>
                            (!(psi:CL_Name -> num). LENGTH (pdoms0 psi j) = CL_BlockShape_rulePrefixAt p j) ==>
                            (!(acv:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (psi:CL_Name -> num) (Ra:CL_Term_Term).
                               CL_Verify_denote acv (CL_consBlockRecsR R p 0 rs envC) psi 0 rhs = SOME Ra ==>
                               (?(lds:CL_Term_Term list) (A:CL_Term_Term).
                                  Ra = CL_Semantics_mkLamsAV lds A /\
                                  LENGTH lds = CL_BlockShape_rulePrefixAt p j + SND ctor)) ==>
                            CL_Model_BlockRuleDataB L envC mpC p nP (CL_consBlockRecsR R p 0 rs envC) rs s
                              nCt
                              pdoms0
                              fdoms0
                              es0
                              ihs
                              mk0
                              Rb0
                              ctorTy
                              phi
                              j
                              i
                              r
                              ctor
                              rl
                              rhs ==>
                            (!(psi:CL_Name -> num) (rho:num -> 'V).
                               CL_Level_eval psi (CL_structElimLevel p.elim p.large) = 0 ==>
                               L.Mem
                                 (CL_Semantics_interp L rho (CL_Model_blockRecTyAV (FST mpC) envC rs psi j))
                                 (CL_SetTheory_univZero L)) ==>
                            (!(psi:CL_Name -> num) (Ra:CL_Term_Term).
                               CL_Verify_denote
                                 (CL_Model_blockRecAcv (FST mpC) envC rs s
                                    (CL_Model_blockRecEqs nCt rs pdoms0 fdoms0 es0 ihs mk0 Rb0))
                                 (CL_consBlockRecsR R p 0 rs envC)
                                 psi
                                 0
                                 rhs =
                                 SOME Ra ==>
                               CL_Level_eval psi (CL_structElimLevel p.elim p.large) = 0 ==>
                               (!(rho:num -> 'V). CL_Semantics_interp L rho Ra = CL_SetTheory_pt L)) ==>
                            CL_Model_BlockRuleRhsOk L R envC p rs pdoms0 fdoms0 es0 ihs mk0 Rb0
                              (CL_Model_blockRecLeafAV (FST mpC) envC rs s
                                 (CL_Model_blockRecEqs nCt rs pdoms0 fdoms0 es0 ihs mk0 Rb0))
                              m3
                              phi
                              j
                              i
                              r
                              rl))))))))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  ‘j < LENGTH rs /\ MEM r rs’ by metis_tac[oEL_EQ_EL, EL_MEM] >>
  ‘MEM rhs (FST (SND r))’ by metis_tac[oEL_EQ_EL, EL_MEM] >>
  qabbrev_tac ‘eqs = CL_Model_blockRecEqs nCt rs pdoms0 fdoms0 es0 ihs mk0 Rb0’ >>
  (first_assum (mp_tac o MATCH_MP (SPEC_ALL CL_Model_blockRuleRhs_read_run)) >>
   disch_then (qspecl_then [‘R’, ‘envC’, ‘mpC’] mp_tac) >>
   impl_tac >- first_assum ACCEPT_TAC >>
   disch_then (qspecl_then [‘p’, ‘rs’, ‘FF’, ‘s’, ‘eqs’] mp_tac) >>
   rpt (impl_tac >- first_assum ACCEPT_TAC) >>
   disch_then (qspec_then ‘m3’ mp_tac) >>
   rpt (impl_tac >- first_assum ACCEPT_TAC) >>
   disch_then (qspec_then ‘r’ mp_tac) >>
   impl_tac >- first_assum ACCEPT_TAC >>
   disch_then (qspec_then ‘rhs’ mp_tac) >>
   impl_tac >- first_assum ACCEPT_TAC >> strip_tac) >>
  (first_assum (mp_tac o MATCH_MP (SPEC_ALL CL_Model_blockRuleRhsOk_of)) >>
   disch_then (qspecl_then [‘R’, ‘envC’, ‘p’, ‘rs’, ‘pdoms0’, ‘fdoms0’,
     ‘es0’, ‘ihs’, ‘mk0’, ‘Rb0’, ‘m3’] mp_tac) >>
   impl_tac >- first_assum ACCEPT_TAC >>
   disch_then (qspecl_then [‘phi’, ‘j’, ‘i’, ‘r’, ‘rl’,
     ‘CL_Model_blockRecLeafAV (FST mpC) envC rs s eqs’,
     ‘CL_Model_blockRuleRaOf m3 (CL_consBlockRecsR R p 0 rs envC) rhs’] mp_tac) >>
   impl_tac >-
     (qpat_x_assum ‘!phi us. CL_Verify_denote _ _ _ _ _ = _’ (fn th =>
        qpat_x_assum ‘rl.rhs = rhs’ (fn h => REWRITE_TAC [h] >> rpt strip_tac >> MATCH_ACCEPT_TAC th))) >>
   rpt (impl_tac >- first_assum ACCEPT_TAC) >> disch_then match_mp_tac) >>
  PURE_REWRITE_TAC [CL_Model_BlockRuleFire_def] >> BETA_TAC >>
  rpt (gen_tac ORELSE disch_tac) >>
  ‘CL_Env_findQ (CL_consBlockRecsR R p 0 rs envC) rl.ctor =
     SOME (CL_ConstantInfo_ctorInfo (FST ctor) nP (SND ctor) TT)’ by
    (qpat_x_assum ‘rl.ctor = _’ (fn th => REWRITE_TAC [th]) >>
     qspecl_then [‘R’, ‘p’, ‘rs’, ‘envC’] mp_tac CL_Model_findQ_consBlockRecsR_keep >>
     impl_tac >-
       qpat_x_assum ‘CL_RecStageG _ _ _ _ _’
         (ACCEPT_TAC o MATCH_MP (SPEC_ALL CL_recStage_cvFacts)) >>
     disch_then match_mp_tac >> first_assum ACCEPT_TAC) >>
  ‘cvj = FST ctor /\ cnP = nP /\ cnF = SND ctor’ by
    (qpat_x_assum ‘CL_Env_findQ _ rl.ctor = SOME (CL_ConstantInfo_ctorInfo cvj cnP cnF _)’ (fn h1 =>
       qpat_x_assum ‘CL_Env_findQ _ rl.ctor = SOME (CL_ConstantInfo_ctorInfo (FST ctor) nP _ _)’ (fn h2 =>
         mp_tac (TRANS (SYM h1) h2) >> simp []))) >>
  qpat_x_assum ‘cvj = FST ctor’ SUBST_ALL_TAC >>
  qpat_x_assum ‘cnP = nP’ SUBST_ALL_TAC >>
  PURE_REWRITE_TAC [CL_Model_BlockRuleBase_def] >>
  ‘m3 rl.ctor = FST mpC (FST ctor).name’ by
    (qpat_x_assum ‘rl.ctor = _’ (fn th => REWRITE_TAC [th]) >>
     first_assum (mp_tac o MATCH_MP (SPEC_ALL CL_Model_blockRecAcv_stored)) >>
     disch_then (qspecl_then [‘R’, ‘envC’, ‘p’, ‘rs’, ‘FF’, ‘s’, ‘eqs’, ‘mpC’] mp_tac) >>
     rpt (impl_tac >- first_assum ACCEPT_TAC) >>
     disch_then (qspec_then ‘m3’ mp_tac) >>
     rpt (impl_tac >- first_assum ACCEPT_TAC) >>
     disch_then (qspec_then ‘(FST ctor).name’ mp_tac) >>
     qpat_x_assum ‘CL_Env_findQ envC _ = SOME _’ (fn th => simp [th])) >>
  qpat_x_assum ‘m3 rl.ctor = _’ (fn th => RULE_ASSUM_TAC (REWRITE_RULE [th]) >> REWRITE_TAC [th]) >>
  (first_assum (mp_tac o MATCH_MP (SPEC_ALL CL_Model_blockRuleTVa_run)) >>
   disch_then (qspecl_then [‘R’, ‘envC’, ‘p’, ‘rs’, ‘FF’, ‘s’, ‘eqs’, ‘mpC’] mp_tac) >>
   rpt (impl_tac >- first_assum ACCEPT_TAC) >>
   disch_then (qspec_then ‘m3’ mp_tac) >>
   rpt (impl_tac >- first_assum ACCEPT_TAC) >>
   disch_then (qspecl_then [‘j’, ‘r’] mp_tac) >>
   impl_tac >- first_assum ACCEPT_TAC >>
   disch_then (qspecl_then [‘phi’, ‘us’, ‘TVa’] mp_tac) >>
   impl_tac >- first_assum ACCEPT_TAC >>
   disch_then SUBST_ALL_TAC) >>
  drule envModel_acvalParamsAt_local >>
  disch_then (assume_tac o MATCH_MP (SPEC_ALL CL_Model_denote_instLevels)) >>
  ‘CL_Verify_denote m3 (CL_consBlockRecsR R p 0 rs envC)
     (CL_Level_substFn phi (FST ctor).levelParams usj) 0 (FST ctor).type =
     SOME (ctorTy (CL_Level_substFn phi (FST ctor).levelParams usj))’ by
    (first_assum (mp_tac o MATCH_MP (SPEC_ALL CL_Model_blockRecDenote_cross)) >>
     disch_then (qspecl_then [‘R’, ‘envC’, ‘p’, ‘rs’, ‘FF’, ‘s’, ‘eqs’, ‘mpC’] mp_tac) >>
     rpt (impl_tac >- first_assum ACCEPT_TAC) >>
     disch_then (qspec_then ‘m3’ mp_tac) >>
     rpt (impl_tac >- first_assum ACCEPT_TAC) >>
     disch_then (qspecl_then [‘CL_Level_substFn phi (FST ctor).levelParams usj’, ‘0’, ‘(FST ctor).type’] mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then irule >> first_assum irule) >>
  ‘TVja = ctorTy (CL_Level_substFn phi (FST ctor).levelParams usj)’ by
    metis_tac [optionTheory.SOME_11] >>
  qpat_x_assum ‘TVja = _’ SUBST_ALL_TAC >>
  ‘CL_Verify_denote m3 (CL_consBlockRecsR R p 0 rs envC)
     (CL_Level_substFn phi (FST r).levelParams us) 0 rhs =
     SOME (CL_Model_blockRuleRaOf m3 (CL_consBlockRecsR R p 0 rs envC) rhs
       (CL_Level_substFn phi (FST r).levelParams us))’ by
    metis_tac [] >>
  qpat_x_assum ‘m3 = _’ SUBST_ALL_TAC >>
  qpat_x_assum ‘rl.nfields = _’ (fn th => RULE_ASSUM_TAC (REWRITE_RULE [th])) >>
  Cases_on ‘CL_Level_eval (CL_Level_substFn phi (FST r).levelParams us)
               (CL_structElimLevel p.elim p.large) = 0’
  >- (qabbrev_tac ‘psiR = CL_Level_substFn phi (FST r).levelParams us’ >>
      qabbrev_tac ‘Ra = CL_Model_blockRuleRaOf (CL_Model_blockRecAcv (FST mpC) envC rs s eqs)
         (CL_consBlockRecsR R p 0 rs envC) rhs psiR’ >>
      ‘CL_Semantics_interp L rho Ra = CL_SetTheory_pt L’ by
        (qpat_x_assum ‘!psi Ra. CL_Verify_denote _ _ _ _ _ = _ ==> _’
           (qspecl_then [‘psiR’, ‘Ra’] mp_tac) >>
         rpt (impl_tac >- first_assum ACCEPT_TAC) >>
         disch_then (qspec_then ‘rho’ ACCEPT_TAC)) >>
      ‘CL_Semantics_interp L rho (CL_Model_blockRecLeafAV (FST mpC) envC rs s eqs psiR j) =
         CL_SetTheory_pt L’ by
        (irule blockRecLeafAV_point_local >>
         rpt (conj_tac ORELSE first_assum ACCEPT_TAC) >> first_assum irule >>
         first_assum ACCEPT_TAC) >>
      conj_tac
      >- (DISJ2_TAC >> conj_tac >> irule CL_Model_Rules_interp_mkAppN_pt >>
          conj_tac >> first_assum ACCEPT_TAC) >>
      rpt disch_tac >> irule CL_Model_mkAppN_wellDenoted_of_pt >>
      rpt (conj_tac ORELSE first_assum ACCEPT_TAC) >>
      TRY (simp [Abbr ‘Ra’] >> first_assum irule >> NO_TAC) >>
      metis_tac [mem_take_append_drop_local]) >>
  (qpat_x_assum ‘Abbrev (eqs = _)’ (fn ab =>
     qpat_x_assum ‘CL_Model_BlockRuleDataB L envC mpC p nP _ rs s nCt pdoms0
         fdoms0 es0 ihs mk0 Rb0 ctorTy phi j i r ctor rl rhs’
       (mp_tac o REWRITE_RULE [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] ab)] o
                 REWRITE_RULE [CL_Model_BlockRuleDataB_def])) >>
   disch_then (qspec_then ‘us’ mp_tac) >>
   rpt (impl_tac >- first_assum ACCEPT_TAC) >>
   disch_then (qspecl_then [‘usj’, ‘rho’, ‘xs’, ‘ys’, ‘restR’, ‘restC’] mp_tac) >>
   rpt (impl_tac >- first_assum ACCEPT_TAC) >>
   strip_tac) >>
  conj_tac >- (DISJ1_TAC >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  rpt disch_tac >>
  first_assum (mp_tac o MATCH_MP (SPEC_ALL CL_Model_blockRuleHapp_run)) >>
  disch_then (qspecl_then [‘p’, ‘j’, ‘ctor’,
    ‘CL_Model_blockRuleRaOf (CL_Model_blockRecAcv (FST mpC) envC rs s eqs)
      (CL_consBlockRecsR R p 0 rs envC) rhs (CL_Level_substFn phi (FST r).levelParams us)’] mp_tac) >>
  impl_tac >-
    (qpat_x_assum ‘!acv psi Ra. CL_Verify_denote _ _ _ _ _ = _ ==> _’
       (qspecl_then [‘CL_Model_blockRecAcv (FST mpC) envC rs s eqs’,
         ‘CL_Level_substFn phi (FST r).levelParams us’] (match_mp_tac o SPEC_ALL)) >>
     first_assum ACCEPT_TAC) >>
  disch_then (qspec_then ‘rho’ mp_tac) >>
  impl_tac >-
    qpat_x_assum ‘!psi rho. CL_Semantics_WellDenoted _ _ (CL_Model_blockRuleRaOf _ _ _ _)’
      (qspecl_then [‘CL_Level_substFn phi (FST r).levelParams us’, ‘rho’] ACCEPT_TAC) >>
  disch_then (qspecl_then [‘xs’, ‘ys’, ‘nP’] mp_tac) >>
  rpt (impl_tac >- first_assum ACCEPT_TAC) >>
  disch_then ACCEPT_TAC
QED
