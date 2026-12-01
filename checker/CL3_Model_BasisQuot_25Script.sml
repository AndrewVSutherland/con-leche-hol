Theory CL3_Model_BasisQuot_25
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Prelude CLT3_Kernel_CoreDefs CLT3_Kernel_TrustAxioms CLT_Kernel_Basis_Quot CLT_Kernel_Env CLT_Kernel_Basis_Names
  CLT_Term_Syntax CLT_Kernel_Basis CLT_Kernel_Basis_Builder CLT_Verify_EnvPreds CLT_Kernel_Expr CLT_Kernel_Name
  CLT_Semantics_Interp CLT_SetTheory_Derive_Univ CLT_SetTheory_Derive_Graphs CLT_Model_Env_Laws CLT_Term_Const
  CLT_Verify_Denote_Pinned CLT_Semantics_WellDenoted CLT_SetTheory_Core CLT_Model_Env_EnvModel
  CLT_SetTheory_Derive_Pt CLT_SetModel_Value CLT_Verify_EnvWF CLT_Verify_Level CLT_Model_Currency
  CLT_Verify_Denote CLT_Verify_Denote_VClosed CL3_Semantics_BasisRules_1 CL3_Verify_Denote_Pinned_1 CL3_Model_BasisStep_1
  CL3_Model_BasisStep_2 CL3_Model_Install_1 CL3_Model_Install_2 CL3_Model_Install_3 CL3_Model_Install_4
  CL3_Model_Install_5 CL3_Model_Install_6 CL3_Model_Cover_1 CL3_Model_Cover_2 CL3_Model_Cover_3
  CL3_Model_Cover_4 CL3_Model_Cover_5 CL3_Model_RecRulesCons_1 CL3_Model_RecRulesCons_2
  CL3_Model_RecRulesCons_3 CL3_Model_RecRulesCons_4 CL3_Model_RecRulesCons_5 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Semantics_Interp_1
  CL3_Verify_Denote_Install_1 CL3_Verify_Denote_Install_2 CL3_Model_BasisQuot_1 CL3_Model_BasisQuot_2
  CL3_Model_BasisQuot_3 CL3_Model_BasisQuot_4 CL3_Model_BasisQuot_5 CL3_Model_BasisQuot_6 CL3_Model_BasisQuot_7
  CL3_Model_BasisQuot_8 CL3_Model_BasisQuot_9 CL3_Model_BasisQuot_10 CL3_Model_BasisQuot_11
  CL3_Model_BasisQuot_12 CL3_Model_BasisQuot_13 CL3_Model_BasisQuot_14 CL3_Model_BasisQuot_15
  CL3_Model_BasisQuot_16 CL3_Model_BasisQuot_17 CL3_Model_BasisQuot_18 CL3_Model_BasisQuot_19
  CL3_Model_BasisQuot_20 CL3_Model_BasisQuot_21 CL3_Model_BasisQuot_22 CL3_Model_BasisQuot_23
  CL3_Model_BasisQuot_24
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem quotLift_name_local:
  CL_ConstantInfo_name CL_quotLiftA = CL_quotLiftName
Proof
  EVAL_TAC
QED

Theorem quotLift_pinned_local:
  CL_pinnedInfo CL_quotLiftName = CL_quotLiftA /\
  !psi. CL_Verify_pinnedStructT CL_quotLiftName psi =
    SOME (CL_Term_Term_const CL_Term_BConst_quotLift [psi CL_uN; psi CL_vN])
Proof
  CONJ_TAC >- EVAL_TAC >> gen_tac >>
  simp [CL_Verify_pinnedStructT_def, CL_quotLiftName_def, CL_quotMkName_def,
        CL_quotName_def, CL_natName_def, CL_natZeroName_def, CL_natSuccName_def,
        CL_emptyName_def, CL_falseName_def] >> EVAL_TAC
QED

Theorem quotLift_explicit_local:
  CL_quotLiftA = CL_ConstantInfo_recInfo (CL_ConstantInfo_toConstantVal CL_quotLiftA)
      5 5 F [CL_Semantics_quotLiftRule]
Proof
  EVAL_TAC
QED

Theorem quotLift_rec_shape_local:
  !cv mI rP isK rules.
    CL_quotLiftA = CL_ConstantInfo_recInfo cv mI rP isK rules <=>
    cv = CL_ConstantInfo_toConstantVal CL_quotLiftA /\
    mI = 5 /\ rP = 5 /\ ~isK /\ rules = [CL_Semantics_quotLiftRule]
Proof
  ONCE_REWRITE_TAC [quotLift_explicit_local] >>
  simp [CL_ConstantInfo_toConstantVal_def, EQ_SYM_EQ]
QED

Theorem quotLift_head_local:
  !env q.
    CL_Env_findQ env CL_quotMkName = SOME (CL_ConstantInfo_atLps CL_quotMkA [q]) ==>
    CL_EnvWF <| consts := CL_quotLiftA :: env.consts; tables := env.tables |> ==>
    CL_Model_ConsHead env CL_quotLiftA
      (\psi. CL_Term_Term_const CL_Term_BConst_quotLift [psi CL_uN; psi CL_vN])
Proof
  rpt strip_tac >> match_mp_tac (REWRITE_RULE [AND_IMP_INTRO] CL_Model_ConsHead_ofBasis) >>
  simp [quotLift_name_local, quotLift_pinned_local, CL_Term_Term_Closed_def,
        CL_Term_Term_bvarsBelow_def, quotLift_rec_shape_local] >>
  rpt strip_tac >>
  gvs [CL_Semantics_quotLiftRule_def, CL_ConstantInfo_atLps_def, CL_quotMkA_def] >>
  metis_tac []
QED

(* Lean: ConLeche.Model.extendQuotLift  Model_BasisQuot.lean:2771 *)
Theorem CL_Model_extendQuotLift:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (q:CL_Name) (x:CL_Name) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       CL_Env_findQ env CL_quotName = SOME (CL_ConstantInfo_atLps CL_quotA [q]) ==>
       CL_Env_findQ env CL_quotMkName = SOME (CL_ConstantInfo_atLps CL_quotMkA [x]) ==>
       CL_Verify_EqStored env ==>
       CL_Env_findQ env (CL_ConstantInfo_name CL_quotLiftA) = NONE ==>
       CL_EnvWF <| consts := (CL_quotLiftA :: env.consts) ; tables := env.tables |> ==>
       (!(ex:CL_Name list).
          CL_Model_CoverTo L env mp ex <| consts := (CL_quotLiftA :: env.consts) ; tables := env.tables |>
            ex))
Proof
  rpt strip_tac >>
  `CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp)` by simp [] >>
  `!psi. CL_Verify_denote
     (CL_Verify_acvalWith (FST mp) (CL_ConstantInfo_name CL_quotLiftA)
        (\p. CL_Term_Term_const CL_Term_BConst_quotLift [p CL_uN; p CL_vN]))
     <| consts := CL_quotLiftA :: env.consts; tables := env.tables |>
     psi 0 (CL_ConstantInfo_toConstantVal CL_quotLiftA).type =
     SOME (CL_Model_quotLiftTy
       (FST mp CL_eqName (CL_Level_substFn psi [CL_Verify_eqLp env] [CL_Level_param CL_vN]))
       (psi CL_uN) (psi CL_vN))` by
    (gen_tac >>
     mp_tac (Q.SPECL [`\p. CL_Term_Term_const CL_Term_BConst_quotLift [p CL_uN; p CL_vN]`, `q`, `psi`]
               (UNDISCH (Q.SPECL [`env`, `FST (mp : (CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)`]
                 (UNDISCH (Q.SPEC `L` CL_Model_denote_quotLiftA_type))))) >>
     asm_rewrite_tac []) >>
  mp_tac (Q.SPECL [`CL_quotLiftA`,
            `\p. CL_Term_Term_const CL_Term_BConst_quotLift [p CL_uN; p CL_vN]`, `ex`]
           (UNDISCH (Q.SPECL [`env`, `mp`]
             (UNDISCH (Q.SPEC `L` CL_Model_coverTo_cons))))) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- (ONCE_REWRITE_TAC [quotLift_explicit_local] >> simp []) >>
  impl_tac >-
    (mp_tac (Q.SPECL [`CL_quotLiftA`,
               `\p. CL_Term_Term_const CL_Term_BConst_quotLift [p CL_uN; p CL_vN]`]
              (UNDISCH (Q.SPECL [`env`, `mp`]
                (UNDISCH (Q.SPEC `L` CL_Model_declStep_preserves_of_basis_rec_cons))))) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     impl_tac >- (rewrite_tac [quotLift_name_local] >> EVAL_TAC) >>
     impl_tac >- (ONCE_REWRITE_TAC [quotLift_explicit_local] >> simp []) >>
     impl_tac >- (rewrite_tac [quotLift_name_local] >> EVAL_TAC) >>
     impl_tac >- (rewrite_tac [quotLift_name_local] >> EVAL_TAC) >>
     impl_tac >- (rewrite_tac [quotLift_name_local] >> EVAL_TAC) >>
     impl_tac >- (rewrite_tac [quotLift_name_local] >> EVAL_TAC) >>
     impl_tac >- (DISJ1_TAC >> ONCE_REWRITE_TAC [quotLift_explicit_local] >> simp []) >>
     impl_tac >- (irule quotLift_head_local >> metis_tac []) >>
     impl_tac >-
       (simp [CL_quotLiftA_def, CL_ConstantInfo_toConstantVal_def,
              CL_BasisDSL_uN_def, CL_BasisDSL_vN_def, CL_BasisDSL_bn_def, CL_uN_def, CL_vN_def] >>
        metis_tac []) >>
     impl_tac >- simp [CL_Semantics_WellDenoted_def] >>
     impl_tac >- (asm_rewrite_tac [] >> simp []) >>
     impl_tac >-
       (asm_rewrite_tac [] >> simp [] >> rpt gen_tac >>
        match_mp_tac (CONV_RULE (STRIP_QUANT_CONV (REWR_CONV AND_IMP_INTRO))
          (UNDISCH (Q.SPEC `L` CL_Model_quotLiftTy_wellDenoted))) >>
        mp_tac (Q.SPECL [`env`, `mp`] (UNDISCH (Q.SPEC `L` CL_Model_quotLift_eqLaws))) >>
        asm_simp_tac bool_ss [] >> disch_then (qspec_then `psi` strip_assume_tac) >>
        asm_rewrite_tac []) >>
     impl_tac >-
       (asm_rewrite_tac [] >> simp [CL_Semantics_interp_def, CL_SetModel_bval_def, CL_Term_lv_def, CL_List_getD_def, CL_Option_getD_def, oEL_THM] >>
        rpt gen_tac >> match_mp_tac (CONV_RULE (STRIP_QUANT_CONV (REWR_CONV AND_IMP_INTRO))
          (UNDISCH (Q.SPEC `L` CL_Model_quotLiftTy_mem))) >>
        mp_tac (Q.SPECL [`env`, `mp`] (UNDISCH (Q.SPEC `L` CL_Model_quotLift_eqLaws))) >>
        asm_simp_tac bool_ss [] >> disch_then (qspec_then `psi` strip_assume_tac) >>
        asm_rewrite_tac []) >>
     impl_tac >-
       (mp_tac (Q.SPECL [`CL_quotLiftA`,
                  `\p. CL_Term_Term_const CL_Term_BConst_quotLift [p CL_uN; p CL_vN]`,
                  `CL_ConstantInfo_toConstantVal CL_quotLiftA`, `5`, `5`, `F`,
                  `[CL_Semantics_quotLiftRule]`]
                 (UNDISCH (Q.SPECL [`env`, `mp`]
                   (UNDISCH (Q.SPEC `L` CL_Model_recRules_cons_rec))))) >>
        impl_tac >- first_assum ACCEPT_TAC >>
        impl_tac >- ACCEPT_TAC quotLift_explicit_local >>
        disch_then (fn th => rpt gen_tac >> disch_tac >> disch_tac >> gen_tac >>
          match_mp_tac (UNDISCH (UNDISCH (Q.SPECL [`m2`] th)) |> Q.SPEC `phi`)) >>
        simp [] >>
        `CL_Model_EqLaw L env (FST mp)` by fs [CL_Model_EnvModelM_def] >>
        mp_tac (Q.SPECL [`env`, `q`, `x`, `FST (mp : (CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)`] (UNDISCH (Q.SPEC `L` CL_Model_quotLiftLaw))) >>
        asm_rewrite_tac [] >> disch_then (qspec_then `m2` mp_tac) >>
        asm_rewrite_tac [] >> disch_then (qspec_then `phi` ACCEPT_TAC)) >>
     disch_then ACCEPT_TAC) >>
  impl_tac >- (ONCE_REWRITE_TAC [quotLift_explicit_local] >> simp []) >>
  disch_then ACCEPT_TAC
QED

Theorem basis_pin_singleton_local:
  !L env m n pin.
    CL_Model_EnvModel L env m /\ MEM n CL_reservedBasisNames /\
    CL_pinnedInfo n = pin /\
    LENGTH (CL_ConstantInfo_toConstantVal pin).levelParams = 1 /\
    IS_SOME (CL_Env_findQ env n) ==>
    ?q. CL_Env_findQ env n = SOME (CL_ConstantInfo_atLps pin [q])
Proof
  rpt gen_tac >> strip_tac >> Cases_on `CL_Env_findQ env n` >> fs [] >>
  `CL_Verify_BasisPinnedTT env m` by fs [CL_Model_EnvModel_def] >>
  qpat_x_assum `CL_Verify_BasisPinnedTT env m` (mp_tac o REWRITE_RULE [CL_Verify_BasisPinnedTT_def]) >>
  disch_then (qspecl_then [`n`, `x`] mp_tac) >>
  asm_rewrite_tac [] >> strip_tac >>
  qpat_x_assum `CL_Verify_PinCopy _ _` (strip_assume_tac o REWRITE_RULE [CL_Verify_PinCopy_def]) >>
  `?y. (CL_ConstantInfo_toConstantVal x).levelParams = [y]`
    by metis_tac [LENGTH_EQ_1] >>
  metis_tac []
QED

(* Lean: ConLeche.Model.quotStored_of  Model_BasisQuot.lean:2826 *)
Theorem CL_Model_quotStored_of:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       IS_SOME (CL_Env_findQ env CL_quotName) ==>
       (?(q:CL_Name). CL_Env_findQ env CL_quotName = SOME (CL_ConstantInfo_atLps CL_quotA [q])))
Proof
  rpt strip_tac >>
  qspecl_then [`L`, `env`, `FST mp`] match_mp_tac basis_pin_singleton_local >>
  asm_rewrite_tac [] >> EVAL_TAC
QED

(* Lean: ConLeche.Model.quotMkStored_of  Model_BasisQuot.lean:2838 *)
Theorem CL_Model_quotMkStored_of:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       IS_SOME (CL_Env_findQ env CL_quotMkName) ==>
       (?(x:CL_Name). CL_Env_findQ env CL_quotMkName = SOME (CL_ConstantInfo_atLps CL_quotMkA [x])))
Proof
  rpt strip_tac >>
  qspecl_then [`L`, `env`, `FST mp`] match_mp_tac basis_pin_singleton_local >>
  asm_rewrite_tac [] >> EVAL_TAC
QED
