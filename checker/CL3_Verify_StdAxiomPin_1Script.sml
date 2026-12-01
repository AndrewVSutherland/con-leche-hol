Theory CL3_Verify_StdAxiomPin_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_StdAxioms CLT_Kernel_Basis_Names
  CLT_Kernel_Env CLT_Kernel_Name CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Kernel_Expr CL_Kernel_Expr_2 CL3_Kernel_StdAxioms_1 CL3_Verify_OfReducePin_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem std_pin_names_distinct[local]:
  CL_choiceName <> CL_propextName
Proof
  simp [CL_choiceName_def, CL_propextName_def]
QED

(* Lean: ConLeche.Verify.iff_shapes  Verify_StdAxiomPin.lean:25 *)
Theorem CL_Verify_iff_shapes:
  !(env:CL_Env) (cv:CL_ConstantVal).
    CL_stdAxiomOk env cv ==>
    cv.name = CL_propextName ==>
    IS_SOME (CL_Env_findQ env CL_eqName) /\
    (?(cvI:CL_ConstantVal) (caps:CL_IndCaps).
       CL_Env_findQ env CL_iffName = SOME (CL_ConstantInfo_indInfo cvI caps) /\
       cvI.levelParams = [] /\
       cvI.type = (CL_ConstantInfo_toConstantVal CL_iffA).type) /\
    (?(cvIi:CL_ConstantVal) (TT:CL_Name).
       CL_Env_findQ env CL_iffIntroName = SOME (CL_ConstantInfo_ctorInfo cvIi 2 2 TT) /\
       cvIi.levelParams = [] /\
       cvIi.type = (CL_ConstantInfo_toConstantVal CL_iffIntroA).type) /\
    (?(cvIr:CL_ConstantVal) (mI:num) (rP:num) (isK:bool) (rules:CL_RecRule list).
       CL_Env_findQ env CL_iffRecName = SOME (CL_ConstantInfo_recInfo cvIr mI rP isK rules) /\
       cvIr.levelParams = (CL_ConstantInfo_toConstantVal CL_iffRecA).levelParams /\
       cvIr.type = (CL_ConstantInfo_toConstantVal CL_iffRecA).type) /\
    CL_ConstantVal_matchesPin cv CL_propextA
Proof
  rpt gen_tac >> strip_tac >> strip_tac >>
  fs [CL_stdAxiomOk_def, std_pin_names_distinct] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >- (Cases_on `CL_Env_findQ env CL_iffName` >> gvs [] >>
      Cases_on `x` >> gvs [CL_ConstantVal_matchesPin_def, CL_iffA_def,
                           CL_ConstantInfo_toConstantVal_def])
  >- (Cases_on `CL_Env_findQ env CL_iffIntroName` >> gvs [] >>
      Cases_on `x` >> gvs [] >>
      qpat_x_assum `num_CASE _ _ _` mp_tac >>
      rpt (CASE_TAC >> fs []) >>
      simp [ADD1, CL_ConstantVal_matchesPin_def, CL_iffIntroA_def,
            CL_ConstantInfo_toConstantVal_def])
  >- (Cases_on `CL_Env_findQ env CL_iffRecName` >> gvs [] >>
      Cases_on `x` >> gvs [] >>
      qpat_x_assum `num_CASE _ _ _` mp_tac >>
      rpt (CASE_TAC >> fs []) >> simp [CL_ConstantVal_matchesPin_def])
QED

(* Lean: ConLeche.Verify.nonempty_shapes  Verify_StdAxiomPin.lean:83 *)
Theorem CL_Verify_nonempty_shapes:
  !(env:CL_Env) (cv:CL_ConstantVal).
    CL_stdAxiomOk env cv ==>
    cv.name = CL_choiceName ==>
    (?(cvN:CL_ConstantVal) (caps:CL_IndCaps).
       CL_Env_findQ env CL_nonemptyName = SOME (CL_ConstantInfo_indInfo cvN caps) /\
       cvN.levelParams = (CL_ConstantInfo_toConstantVal CL_nonemptyA).levelParams /\
       cvN.type = (CL_ConstantInfo_toConstantVal CL_nonemptyA).type) /\
    (?(cvNi:CL_ConstantVal) (TT:CL_Name).
       CL_Env_findQ env CL_nonemptyIntroName = SOME (CL_ConstantInfo_ctorInfo cvNi 1 1 TT) /\
       cvNi.levelParams = (CL_ConstantInfo_toConstantVal CL_nonemptyIntroA).levelParams /\
       cvNi.type = (CL_ConstantInfo_toConstantVal CL_nonemptyIntroA).type) /\
    (?(cvNr:CL_ConstantVal) (mI:num) (rP:num) (isK:bool) (rules:CL_RecRule list).
       CL_Env_findQ env CL_nonemptyRecName = SOME (CL_ConstantInfo_recInfo cvNr mI rP isK rules) /\
       cvNr.levelParams = (CL_ConstantInfo_toConstantVal CL_nonemptyRecA).levelParams /\
       cvNr.type = (CL_ConstantInfo_toConstantVal CL_nonemptyRecA).type) /\
    CL_ConstantVal_matchesPin cv CL_choiceA
Proof
  rpt gen_tac >> strip_tac >> strip_tac >>
  fs [CL_stdAxiomOk_def, std_pin_names_distinct] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >- (Cases_on `CL_Env_findQ env CL_nonemptyName` >> gvs [] >>
      Cases_on `x` >> gvs [CL_ConstantVal_matchesPin_def])
  >- (Cases_on `CL_Env_findQ env CL_nonemptyIntroName` >> gvs [] >>
      Cases_on `x` >> gvs [] >>
      qpat_x_assum `num_CASE _ _ _` mp_tac >>
      rpt (CASE_TAC >> fs []) >> simp [ADD1, CL_ConstantVal_matchesPin_def])
  >- (Cases_on `CL_Env_findQ env CL_nonemptyRecName` >> gvs [] >>
      Cases_on `x` >> gvs [] >>
      qpat_x_assum `num_CASE _ _ _` mp_tac >>
      rpt (CASE_TAC >> fs []) >> simp [CL_ConstantVal_matchesPin_def])
QED
