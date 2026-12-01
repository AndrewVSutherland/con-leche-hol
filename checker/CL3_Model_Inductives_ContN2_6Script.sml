Theory CL3_Model_Inductives_ContN2_6
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL_Semantics_Tower_TowerKit_1 CL_Verify_Shift_1 CLT_Prelude CLT_Term_Syntax CLT_Kernel_Expr CLT_Kernel_CoreDefs
  CL_Model_Reading_Levels_2 CLT_Kernel_Name CL_Verify_Denote_IndFrame_1 CLT3_Kernel_Inductives_Positivity
  CLT_Kernel_ExprOps CL_Verify_Denote_ErasedEq_1 CLT_Semantics_Tower_TowerKit CL_Verify_InstLevels_1
  CLT_Kernel_Level CL_Model_OpenedCtx_1 CLT_Kernel_Env CLT_SetTheory_Core CL_Kernel_ExprOps_1
  CLT_Model_Env_EnvModel CLT_Verify_Shift CL_Verify_Denote_Lemmas_1 CL_Verify_Subst_1 CLT_Verify_Level
  CLT_Verify_Denote_Lemmas CLT_Verify_Denote CL3_Kernel_Inductives_Positivity_1 CL3_Verify_SubstFvars_1
  CL3_Verify_SubstFvars_2 CL3_Verify_SubstFvars_3 CL3_Model_Env_CanonCrest_1 CL3_Model_Env_CanonCrest_2
  CL3_Model_Inductives_StructRecKit_1 CL3_Model_Inductives_StructRecKit_2 CL3_Model_Reading_SubstFvars_1
  CL3_Semantics_SubstAV_1 CL3_Semantics_SubstAV_2 CL3_Model_Inductives_ContSubst_1
  CL3_Model_Inductives_BlockHoleRead_1 CL3_Model_Inductives_BlockHoleRead_2 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Verify_Inductives_ReplaceApps_1 CL3_Verify_Inductives_ReplaceApps_2 CL3_Verify_Inductives_ReplaceApps_3
  CL3_Verify_Inductives_ReplaceApps_4 CL3_Model_Inductives_ContN2_1 CL3_Model_Inductives_ContN2_2
  CL3_Model_Inductives_ContN2_3 CL3_Model_Inductives_ContN2_4 CL3_Model_Inductives_ContN2_5
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem instTele_getD_mem[local]:
  !ds i d. i < LENGTH ds ==> MEM (CL_List_getD ds i d) ds
Proof
  simp [CL_List_getD_def, oEL_THM, CL_Option_getD_def, MEM_EL] >>
  metis_tac []
QED

Theorem instTele_canon_mem[local]:
  !n x. MEM x (CL_Model_canonParams n) ==>
    ?i. i < n /\ x = CL_Expr_fvar i (CL_Expr_sort CL_Level_zero)
Proof
  rw [CL_Model_canonParams_def, CL_nestPhs_def, MEM_MAP, MEM_COUNT_LIST] >>
  metis_tac []
QED

Theorem instTele_canon_sub[local]:
  !ds hi.
    MAP (CL_Expr_substFvars (LENGTH ds) hi
         (\i. CL_List_getD ds i CL_instInhabitedExpr))
        (CL_Model_canonParams (LENGTH ds)) = ds
Proof
  rw [LIST_EQ_REWRITE, CL_Model_canonParams_def, CL_nestPhs_def,
      EL_MAP, EL_COUNT_LIST, LENGTH_COUNT_LIST, CL_Expr_substFvars_fvar_lt,
      CL_List_getD_def, oEL_THM, CL_Option_getD_def]
QED

Theorem instTele_canon_levels[local]:
  !ks us n. MAP (\x. CL_Expr_instantiateLevelParams ks us x) (CL_Model_canonParams n) =
              CL_Model_canonParams n
Proof
  simp [CL_Model_canonParams_def, CL_Expr_nestPhs_instantiateLevelParams]
QED

(* Lean: ConLeche.Model.instTele_read  Model_Inductives_ContN2.lean:415 *)
Theorem CL_Model_instTele_read:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(ty:CL_Expr).
          ~CL_Expr_hasFvar ty ==>
          (!(lps:CL_Name list) (hi:num) (us:CL_Level list) (ds:CL_Expr list).
             (!(x:CL_Expr). MEM x ds ==> CL_Expr_WScoped hi x /\ CL_Expr_looseBVarsBounded 0 x) ==>
             (!(dsa:CL_Term_Term list).
                CL_Verify_DenoteSpine (FST mp) env phi hi ds dsa ==>
                (!(ab:CL_Term_Term list) (u:num).
                   CL_Verify_denote (FST mp) env (CL_Level_substFn phi lps us) 0 ty =
                     SOME (CL_Semantics_mkPisAV ab (CL_Term_Term_sort u)) ==>
                   LENGTH ds <= LENGTH ab ==>
                   IS_SOME (CL_Expr_stripPis (LENGTH ds) ty) ==>
                   (!(cty:CL_Expr).
                      CL_instPisWith ds (CL_Expr_instantiateLevelParams lps us ty) = SOME cty ==>
                      CL_Verify_denote (FST mp) env phi hi cty =
                        SOME
                          (CL_Semantics_mkPisAV
                             (CL_Term_Term_substTele
                                (CL_Model_substTau (LENGTH ds) hi
                                   (\(i:num). CL_List_getD dsa i CL_Term_instInhabitedTerm))
                                0
                                (DROP (LENGTH ds) ab))
                             (CL_Term_Term_sort u))))))))
Proof
  rpt strip_tac >> PairCases_on ‘mp’ >> fs [] >>
  drule_then (qspec_then ‘0’ strip_assume_tac)
    CL_Model_openPisAtFvars_of_stripPis_isSome >>
  drule CL_Model_instPisWith_of_openPis >> strip_tac >>
  ‘CL_Model_Expr_ErasedEqL fvs (CL_Model_canonParams (LENGTH ds))’ by
    (mp_tac (Q.SPECL [‘fvs’, ‘CL_Model_canonParams (LENGTH (ds:CL_Expr list))’, ‘0’]
       CL_Model_erasedEqL_of_fvarIdx) >>
     ‘!i x. oEL i fvs = SOME x ==> ?t. x = CL_Expr_fvar i t’ by
       (drule CL_openPisAtFvars_index >> simp []) >>
     ‘!i x. oEL i (CL_Model_canonParams (LENGTH ds)) = SOME x ==>
             ?t. x = CL_Expr_fvar i t’ by
       metis_tac [CL_Model_canonParams_getElemQ] >>
     ‘LENGTH fvs = LENGTH ds’ by metis_tac [CL_Verify_openPisAtFvars_length] >>
     simp [CL_Model_canonParams_length]) >>
  mp_tac (Q.SPECL [‘fvs’, ‘CL_Model_canonParams (LENGTH (ds:CL_Expr list))’, ‘ty’, ‘ty’, ‘oo’]
    CL_Model_instPisWith_erasedEq) >>
  simp [CL_Expr_ErasedEq_rfl] >> strip_tac >>
  rename1 ‘CL_instPisWith (CL_Model_canonParams (LENGTH ds)) ty = SOME aa’ >>
  drule_all CL_Model_denote_openPis >>
  simp [CL_Model_stripPisAV_mkPisAV_take] >> strip_tac >>
  ‘CL_Verify_denote mp0 env (CL_Level_substFn phi lps us) (LENGTH ds) aa =
     SOME (CL_Semantics_mkPisAV (DROP (LENGTH ds) ab) (CL_Term_Term_sort u))’ by
    (mp_tac (Q.SPECL [‘mp0’, ‘env’, ‘CL_Level_substFn phi lps us’, ‘oo’, ‘aa’]
          CL_Verify_denote_erasedEq) >>
     simp [] >> disch_then (qspec_then ‘LENGTH ds’ (fn th => ONCE_REWRITE_TAC [GSYM th])) >> simp []) >>
  ‘CL_Expr_WScoped (LENGTH ds) aa’ by
    (mp_tac (Q.SPECL [‘LENGTH (ds:CL_Expr list)’, ‘CL_Model_canonParams (LENGTH (ds:CL_Expr list))’,
                      ‘ty’, ‘aa’] CL_wscoped_instPisWith) >>
     ‘!x. MEM x (CL_Model_canonParams (LENGTH ds)) ==> CL_Expr_WScoped (LENGTH ds) x’ by
       (rpt strip_tac >> drule instTele_canon_mem >> strip_tac >>
        gvs [CL_Expr_WScoped_def]) >>
     simp [CL_Expr_WScoped_of_not_hasFvar]) >>
  ‘!a. MEM a (CL_Model_canonParams (LENGTH ds)) ==> ?i t. a = CL_Expr_fvar i t’ by
    (rpt strip_tac >> drule instTele_canon_mem >> metis_tac []) >>
  mp_tac (Q.SPECL [‘lps’, ‘us’, ‘CL_Model_canonParams (LENGTH (ds:CL_Expr list))’, ‘ty’, ‘aa’]
    CL_Expr_instPisWith_instantiateLevelParams) >>
  simp [instTele_canon_levels] >> disch_tac >>
  ‘!i. i < LENGTH ds ==>
       CL_Expr_WScoped hi (CL_List_getD ds i CL_instInhabitedExpr) /\
       CL_Expr_looseBVarsBounded 0 (CL_List_getD ds i CL_instInhabitedExpr) /\
       CL_Verify_denote mp0 env phi hi (CL_List_getD ds i CL_instInhabitedExpr) =
       SOME (CL_List_getD dsa i CL_Term_instInhabitedTerm)’ by
    (rpt strip_tac >> metis_tac [instTele_getD_mem, CL_Verify_DenoteSpine_getD]) >>
  ‘!i. i < LENGTH ds ==>
       CL_Expr_looseBVarsBounded 0 (CL_List_getD ds i CL_instInhabitedExpr)’ by
    metis_tac [] >>
  mp_tac (Q.SPECL [‘CL_Model_canonParams (LENGTH (ds:CL_Expr list))’,
                   ‘CL_Expr_instantiateLevelParams lps us ty’,
                   ‘CL_Expr_instantiateLevelParams lps us aa’]
     (UNDISCH (BETA_RULE (Q.SPECL [‘LENGTH (ds:CL_Expr list)’, ‘hi’,
                      ‘\i. CL_List_getD ds i CL_instInhabitedExpr’]
              CL_Expr_substFvars_instPisWith)))) >>
  simp [instTele_canon_sub, CL_Model_substFvars_of_not_hasFvar,
        CL_Expr_hasFvar_instantiateLevelParams] >> disch_tac >>
  ‘CL_Expr_fvarsBelow (LENGTH ds) (CL_Expr_instantiateLevelParams lps us aa)’ by
    metis_tac [CL_Model_fvarsBelow_instantiateLevelParams, CL_Expr_WScoped_fvarsBelow] >>
  qpat_x_assum ‘cty = _’ SUBST1_TAC >>
  let
    val th = UNDISCH (Q.SPEC ‘(L:'V CL_SetTheory_ops)’ CL_Model_denote_substFvars)
    val th = UNDISCH (Q.SPECL [‘env’, ‘phi’, ‘mp0’] th)
    val th = UNDISCH (BETA_RULE (Q.SPECL [‘LENGTH (ds:CL_Expr list)’, ‘hi’,
                     ‘\i. CL_List_getD ds i CL_instInhabitedExpr’,
                     ‘\i. CL_List_getD dsa i CL_Term_instInhabitedTerm’] th))
    val hlevels = Q.SPECL [‘L’, ‘env’, ‘mp0’, ‘phi’, ‘lps’, ‘us’,
                          ‘LENGTH (ds:CL_Expr list)’, ‘aa’] CL_Model_denotePInstLevels
    val hlevels = UNDISCH_ALL (INST_TYPE [alpha |-> mk_vartype "'V"] hlevels)
  in
    mp_tac (Q.SPECL [‘CL_Expr_instantiateLevelParams lps us aa’, ‘0’] th) >>
    simp [hlevels, CL_Term_Term_substAV_mkPisAV, CL_Term_Term_substAV_def]
  end
QED
