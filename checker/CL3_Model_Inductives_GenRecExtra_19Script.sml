Theory CL3_Model_Inductives_GenRecExtra_19
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL_Verify_EnvWF_1 CLT_Kernel_Env CLT_Term_Syntax CLT_SetTheory_Derive_Pt CL_Model_Rules_RedSoundKit_2
  CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_CoreDefs CLT_Semantics_Interp CLT_SetTheory_Derive_Univ
  CLT_SetTheory_Derive_Graphs CL_Semantics_Interp_1 CL_SetTheory_Derive_TypeU_1 CLT_Semantics_WellDenoted
  CLT_Model_Env_Laws CLT3_Kernel_Inductives_RecCheck CLT_Semantics_Tower_TowerKit CLT_Semantics_Sat
  CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_Kernel_ExprOps CL_Model_Rules_RedSoundKit_4
  CLT3_Kernel_Inductives_BlockShape CLT_Verify_Denote CLT_SetTheory_Derive_TypeU
  CL3_Model_Inductives_StructEntryKit_1 CL3_Model_Inductives_StructEntryKit_2
  CL3_Model_Inductives_StructEntryKit_3 CL3_Model_Inductives_StructEntryKit_4
  CL3_Model_Inductives_StructEntryKit_5 CL3_Model_Inductives_StructEntryKit_6
  CL3_Model_Inductives_StructEntryKit_7 CL3_Model_Inductives_StructEntryKit_8
  CL3_Model_Inductives_StructEntryKit_9 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Verify_Denote_TeleOpen_1
  CL3_Kernel_Inductives_Positivity_1 CL3_Model_Rules_RedSoundKit_1 CL3_Model_Inductives_TargetClasses_1
  CL3_Model_Inductives_TargetClasses_2 CL3_Model_Inductives_TargetClasses_3
  CL3_Model_Inductives_TargetClasses_4 CL3_Model_Inductives_TargetClasses_5
  CL3_Model_Inductives_TargetClasses_6 CL3_Model_Inductives_TargetClasses_7
  CL3_Model_Inductives_TargetClasses_8 CL3_Model_Inductives_BlockRep_1 CL3_Model_Inductives_BlockRep_2
  CL3_Model_Inductives_BlockRep_3 CL3_Model_Inductives_BlockRep_4 CL3_Model_Inductives_BlockRep_5
  CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4
  CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8
  CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3
  CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6
  CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9
  CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12
  CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14 CL3_Model_Inductives_TargetRuleData_1
  CL3_Semantics_Inductives_FieldsEqOn_1 CL3_Model_Inductives_StructRecKit_1 CL3_Model_Inductives_StructRecKit_2
  CL3_Model_Inductives_GenClsSem_1 CL3_Model_Inductives_GenClsSem_2 CL3_Model_Inductives_GenClsSem_3
  CL3_Model_Inductives_GenClsSem_4 CL3_Model_Inductives_GenClsSem_5 CL3_Model_Inductives_GenClsSem_6
  CL3_Model_Inductives_GenClsSem_7 CL3_Model_Inductives_GenClsSem_8 CL3_Model_Inductives_GenClsSem_9
  CL3_Model_Inductives_GenClsSem_10 CL3_Model_Inductives_GenClsSem_11 CL3_Model_Inductives_GenClsSem_12
  CL3_Model_Env_CanonCrest_1 CL3_Model_Env_CanonCrest_2 CL3_Model_IndTele_1
  CL3_Model_Inductives_TargetCallKit_1 CL3_Model_Inductives_TargetCallKit_2 CL3_Model_IndFrame_1
  CL3_Model_IndFrame_2 CL3_Model_Cover_1 CL3_Model_Cover_2 CL3_Model_Cover_3 CL3_Model_Cover_4
  CL3_Model_Cover_5 CL3_Model_Inductives_GenRecExtra_1 CL3_Model_Inductives_GenRecExtra_2
  CL3_Model_Inductives_GenRecExtra_3 CL3_Model_Inductives_GenRecExtra_4 CL3_Model_Inductives_GenRecExtra_7
  CL3_Model_Inductives_GenRecExtra_9 CL3_Model_Inductives_GenRecExtra_14 CL3_Model_Inductives_GenRecExtra_16
  CLT_Prelude CLT_Model_Currency CL3_Model_Inductives_GenRecExtra_17 CL3_Model_Inductives_GenRecExtra_18
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem genOut_param_interp[local]:
  !L rho ys n f es q.
    CL_SetTheory L /\ LENGTH ys = n + f /\ q < n ==>
    CL_Semantics_interp L rho
      (CL_List_getD
        (MAP (CL_Term_Term_instSeq ys (n + f - 1)) (CL_Model_paramBvars n f ++ es))
        q CL_Term_instInhabitedTerm) =
    CL_Semantics_interp L rho (CL_List_getD ys q CL_Term_instInhabitedTerm)
Proof
  rpt strip_tac >>
  `q < LENGTH (CL_Model_paramBvars n f)` by simp [CL_Model_paramBvars_def, LENGTH_COUNT_LIST] >>
  `q < LENGTH (CL_Model_paramBvars n f ++ es)` by (simp [CL_Model_paramBvars_def, LENGTH_COUNT_LIST] >> decide_tac) >>
  `q < n + f` by decide_tac >>
  `q < LENGTH ys` by decide_tac >>
  `n + f - 1 - q < LENGTH ys` by decide_tac >>
  `LENGTH ys - 1 - (n + f - 1 - q) = q` by decide_tac >>
  `!e. CL_Semantics_interp L rho (CL_Term_Term_instSeq ys (n + f - 1) e) =
    CL_Semantics_interp L (CL_Model_chain L rho ys) e` by
    metis_tac [CL_Model_interp_instSeq] >>
  asm_simp_tac bool_ss [CL_List_getD_def, oEL_THM, CL_Option_getD_def,
    LENGTH_MAP, EL_MAP, EL_APPEND1, optionTheory.option_case_def] >>
  asm_simp_tac bool_ss [CL_Model_paramBvars_def, LENGTH_MAP, LENGTH_COUNT_LIST,
    EL_MAP, EL_COUNT_LIST, CL_Semantics_interp_bvar, CL_Model_chain_lt,
    CL_List_getD_def, oEL_THM, CL_Option_getD_def, optionTheory.option_case_def]
QED

Theorem genOut_ctor_sem[local]:
  !L env m ds nm cv n f it psi tv rho.
    CL_Model_EnvModelM L env m ds /\
    CL_Env_findQ env nm = SOME (CL_ConstantInfo_ctorInfo cv n f it) /\
    CL_Verify_denote m env psi 0 cv.type = SOME tv ==>
    CL_Model_WellDenotedTy L rho tv /\
    L.Mem (CL_Semantics_interp L rho (m cv.name psi)) (CL_Semantics_interp L rho tv)
Proof
  rpt gen_tac >> strip_tac >>
  drule_then assume_tac CL_Env_findQ_mem >>
  qpat_x_assum `CL_Model_EnvModelM _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [CL_Model_EnvModelM_def]) >>
  conj_tac
  >- (qpat_x_assum `!co. MEM co _ ==> !p t. _ ==> !r. CL_Model_WellDenotedTy _ r t`
        (qspec_then `CL_ConstantInfo_ctorInfo cv n f it` mp_tac) >>
      simp [CL_ConstantInfo_toConstantVal_def] >>
      disch_then (qspecl_then [`psi`, `tv`] mp_tac) >> simp [])
  >- (qpat_x_assum `!co. MEM co _ ==> !p t. _ ==> !r. L.Mem _ _`
        (qspec_then `CL_ConstantInfo_ctorInfo cv n f it` mp_tac) >>
      simp [CL_ConstantInfo_toConstantVal_def, CL_ConstantInfo_name_def] >>
      disch_then (qspecl_then [`psi`, `tv`] mp_tac) >> simp [])
QED

Theorem genOut_pars_len[local]:
  !L env m ds D mm i cv n f it psi.
    CL_Model_EnvModelM L env m ds /\ MEM D ds /\ mm < D.k /\ i < D.nctors mm /\
    CL_Env_findQ env (D.ctorName mm i) = SOME (CL_ConstantInfo_ctorInfo cv n f it) ==>
    LENGTH (D.pars mm psi) = n
Proof
  rpt strip_tac >>
  qpat_x_assum `CL_Model_EnvModelM _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [CL_Model_EnvModelM_def]) >>
  first_x_assum (drule_then strip_assume_tac) >>
  `LENGTH (D.pars mm psi) = LENGTH (D.params psi)` by fs [CL_Model_LfpClause_def] >>
  qpat_x_assum `CL_Model_LfpCtorReads _ _ _ _` mp_tac >>
  simp [CL_Model_LfpCtorReads_def] >> strip_tac >>
  first_x_assum (qspec_then `mm` mp_tac) >> simp [] >>
  disch_then (qspec_then `i` mp_tac) >> simp [] >>
  strip_tac >> gvs []
QED

(* CL_Model_genOut_residual, with its free variable CL_Model_GenClsRd (its theory does not have
   CL3_Model_Inductives_GenClsSem_4 among its ancestors) instantiated to the constant. *)
Theorem genOut_residual_inst[local]:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envC:CL_Env) (pp:CL_BlockShape) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       (!(d:'V CL_Model_BlockData) (Dc:num -> 'V CL_Model_LfpDatum) (mc:num -> num) (cvc:num -> CL_ConstantVal).
          CL_Model_LfpCover L envC (SND mpC) [] ==>
          (!(j:num) (cvI:CL_ConstantVal).
             CL_Model_GenClsRd L envC mpC d Dc mc cvc pp out j cvI ==>
             (!(i:num) (ctor:CL_ConstantVal # num).
                oEL i (CL_Model_tgtMajor out j).ctors = SOME ctor ==>
                (!(psij:CL_Name -> num) (TVja:CL_Term_Term).
                   CL_Verify_denote (FST mpC) envC psij 0 (FST ctor).type = SOME TVja ==>
                   (!(rho:num -> 'V) (ys:CL_Term_Term list) (restC:CL_Term_Term).
                      LENGTH ys = (CL_Model_tgtMajor out j).nPc + SND ctor ==>
                      CL_Model_TeleFitPA L rho TVja ys restC ==>
                      (?(Es:CL_Term_Term list).
                         restC =
                           CL_Term_Term_mkAppN (FST mpC (CL_Model_tgtMajor out j).ind psij)
                             (MAP (CL_Term_Term_instSeq ys ((CL_Model_tgtMajor out j).nPc + SND ctor - 1))
                                (CL_Model_paramBvars (CL_Model_tgtMajor out j).nPc (SND ctor) ++ Es)) /\
                         (!(psi:CL_Name -> num).
                            LENGTH (CL_Model_paramBvars (CL_Model_tgtMajor out j).nPc (SND ctor) ++ Es) =
                              (CL_Model_tgtMajor out j).nPc +
                                LENGTH
                                  ((CL_Model_tgtClsD d Dc out j).ids (CL_Model_tgtClsM mc pp out j) psi)))))))))
Proof
  let
    val th = CL3_Model_Inductives_GenRecExtra_18Theory.CL_Model_genOut_residual
    val c = prim_mk_const {Name = "CL_Model_GenClsRd", Thy = "CL3_Model_Inductives_GenClsSem_4"}
    val s = List.mapPartial (fn v => if fst (dest_var v) = "CL_Model_GenClsRd"
                                     then SOME (v |-> c) else NONE) (free_vars (concl th))
  in
    ACCEPT_TAC (INST s th)
  end
QED

(* Lean: ConLeche.Model.genOut_typed  Model_Inductives_GenRecExtra.lean:1633 *)
Theorem CL_Model_genOut_typed:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envC:CL_Env) (pp:CL_BlockShape) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       (!(d:'V CL_Model_BlockData) (Dc:num -> 'V CL_Model_LfpDatum) (mc:num -> num) (cvc:num -> CL_ConstantVal).
          CL_Model_LfpCover L envC (SND mpC) [] ==>
          (!(j:num) (cvI:CL_ConstantVal).
             CL_Model_GenClsRd L envC mpC d Dc mc cvc pp out j cvI ==>
             (!(i:num) (ctor:CL_ConstantVal # num).
                oEL i (CL_Model_tgtMajor out j).ctors = SOME ctor ==>
                (!(psij:CL_Name -> num) (TVja:CL_Term_Term).
                   CL_Verify_denote (FST mpC) envC psij 0 (FST ctor).type = SOME TVja ==>
                   (!(rho:num -> 'V) (ys:CL_Term_Term list) (restC:CL_Term_Term).
                      LENGTH ys = (CL_Model_tgtMajor out j).nPc + SND ctor ==>
                      CL_Model_TeleFitPA L rho TVja ys restC ==>
                      (!(y:CL_Term_Term). MEM y ys ==> CL_Semantics_WellDenoted L rho y) ==>
                      (?(args:CL_Term_Term list).
                         LENGTH args =
                           (CL_Model_tgtMajor out j).nPc +
                             LENGTH ((CL_Model_tgtClsD d Dc out j).ids (CL_Model_tgtClsM mc pp out j) psij) /\
                         (!(q:num).
                            q < (CL_Model_tgtMajor out j).nPc ==>
                            CL_Semantics_interp L rho (CL_List_getD args q CL_Term_instInhabitedTerm) =
                              CL_Semantics_interp L rho (CL_List_getD ys q CL_Term_instInhabitedTerm)) /\
                         restC = CL_Term_Term_mkAppN (FST mpC (CL_Model_tgtMajor out j).ind psij) args /\
                         L.Mem
                           (CL_Semantics_interp L rho (CL_Term_Term_mkAppN (FST mpC (FST ctor).name psij) ys))
                           (FOLDL (CL_SetTheory_app L)
                              (CL_Semantics_interp L rho (FST mpC (CL_Model_tgtMajor out j).ind psij))
                              (MAP (CL_Semantics_interp L rho) args)) /\
                         (!(sigma:num -> 'V).
                            CL_Semantics_SpineFit L sigma
                              ((CL_Model_tgtClsD d Dc out j).pars (CL_Model_tgtClsM mc pp out j) psij ++
                                 (CL_Model_tgtClsD d Dc out j).ids (CL_Model_tgtClsM mc pp out j) psij)
                              (MAP (CL_Semantics_interp L rho) args)) /\
                         L.Mem
                           (FOLDL (CL_SetTheory_app L)
                              (CL_Semantics_interp L rho (FST mpC (CL_Model_tgtMajor out j).ind psij))
                              (MAP (CL_Semantics_interp L rho) args))
                           (CL_SetTheory_univ L ((CL_Model_tgtClsD d Dc out j).w psij)))))))))
Proof
  rpt strip_tac >>
  drule_all genOut_residual_inst >> strip_tac >>
  qpat_x_assum `CL_Model_GenClsRd _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [CL_Model_GenClsRd_def]) >>
  first_x_assum (drule_then strip_assume_tac) >>
  drule_all genOut_ctor_sem >> disch_then (qspec_then `rho` strip_assume_tac) >>
  drule_all genOut_pars_len >> strip_tac >>
  `CL_Semantics_WellDenoted L rho TVja` by fs [CL_Model_WellDenotedTy_def] >>
  `CL_Semantics_WellDenoted L rho (FST mpC (FST ctor).name psij)` by
    (qpat_x_assum `CL_Model_EnvModel _ _ _` mp_tac >> simp [CL_Model_EnvModel_def]) >>
  drule_all CL_Model_Rules_mkAppN_of_fitA >> strip_tac >>
  drule_all CL_Model_Rules_teleFitPA_rest_graded >> strip_tac >>
  drule_all CL_Model_Rules_teleFitPA_rest_isTy >> strip_tac >>
  `CL_Semantics_interp L rho restC <> CL_SetTheory_pt L` by metis_tac [CL_SetTheory_IsTy_ne_pt] >>
  drule_all CL_Model_EnvModelM_member_mem_tower >> strip_tac >>
  qmatch_asmsub_abbrev_tac `restC = CL_Term_Term_mkAppN FF args` >>
  qabbrev_tac `pds = (CL_Model_tgtClsD d Dc out j).pars (CL_Model_tgtClsM mc pp out j) psij ++
                     (CL_Model_tgtClsD d Dc out j).ids (CL_Model_tgtClsM mc pp out j) psij` >>
  `!sigma. L.Mem (CL_Semantics_interp L rho FF)
      (CL_Semantics_interp L sigma
        (CL_Semantics_mkPisAV pds (CL_Term_Term_sort ((CL_Model_tgtClsD d Dc out j).w psij))))` by
    (gen_tac >> first_x_assum (qspecl_then [`psij`, `rho`, `sigma`] mp_tac) >>
     simp [Abbr `FF`, Abbr `pds`]) >>
  `LENGTH args = (CL_Model_tgtMajor out j).nPc +
     LENGTH ((CL_Model_tgtClsD d Dc out j).ids (CL_Model_tgtClsM mc pp out j) psij)` by
    (simp [Abbr `args`] >> qpat_x_assum `!psi. LENGTH (_ ++ Es) = _` (qspec_then `psij` mp_tac) >>
     simp []) >>
  `LENGTH args = LENGTH pds` by fs [Abbr `pds`] >>
  `CL_Semantics_interp L rho restC =
     FOLDL (CL_SetTheory_app L) (CL_Semantics_interp L rho FF) (MAP (CL_Semantics_interp L rho) args)` by
    (qpat_x_assum `restC = _` SUBST1_TAC >> irule CL_Model_interp_mkAppN_foldl >> simp []) >>
  `!sigma. CL_Semantics_SpineFit L sigma pds (MAP (CL_Semantics_interp L rho) args)` by
    (gen_tac >> drule CL_Model_spineFit_of_wellDenoted_mkAppN_pi >>
     disch_then (qspecl_then [`CL_Term_Term_sort ((CL_Model_tgtClsD d Dc out j).w psij)`,
       `pds`, `FF`, `args`, `rho`, `sigma`] mp_tac) >>
     impl_tac >- (qpat_x_assum `restC = _` (fs o single o GSYM)) >> simp []) >>
  qexists_tac `args` >>
  rpt conj_tac
  >- simp []
  >- (rpt strip_tac >> qunabbrev_tac `args` >> irule genOut_param_interp >> fs [])
  >- simp []
  >- (qpat_x_assum `CL_Semantics_interp L rho restC = _` (fn th =>
        qpat_x_assum `L.Mem _ (CL_Semantics_interp L rho restC)` (fn th2 =>
          ACCEPT_TAC (REWRITE_RULE [th] th2))))
  >- fs [Abbr `pds`]
  >- (drule CL_Model_foldl_app_mem_mkPisAV >>
      disch_then (qspecl_then [`CL_Term_Term_sort ((CL_Model_tgtClsD d Dc out j).w psij)`, `pds`, `rho`,
        `MAP (CL_Semantics_interp L rho) args`, `CL_Semantics_interp L rho FF`] mp_tac) >>
      simp [CL_Semantics_interp_sort])
QED
