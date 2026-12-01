Theory CL3_Model_BasisEmpty_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_CoreDefs CLT3_Kernel_TrustAxioms CLT_Kernel_PropWhen CLT_Kernel_Env CLT_Kernel_Basis_Names
  CLT_Kernel_Basis_Empty CLT_Term_Syntax CLT_Verify_EnvPreds CLT_Kernel_Expr CLT_Kernel_Name
  CLT_Kernel_CoreDefs CLT_Semantics_Interp CLT3_Kernel_Inductives_StructParts CLT_Verify_Denote_Pinned
  CLT_Semantics_Tower_TowerKit CLT_SetTheory_Derive_Sigma CL_Verify_Denote_1 CLT_Kernel_Level
  CLT_Kernel_ExprOps CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_SetTheory_Derive_Empty CLT_Verify_EnvWF
  CLT_Model_Currency CLT_Verify_Denote CL3_Kernel_Inductives_Positivity_1 CL3_Model_BasisStep_1
  CL3_Model_BasisStep_2 CL3_Model_Cover_1 CL3_Model_Cover_2 CL3_Model_Cover_3 CL3_Model_Cover_4
  CL3_Model_Cover_5 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3
  CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7
  CL3_Model_Env_BlockLfp_8 CL3_Semantics_BasisOk_1 CL3_Semantics_BasisOk_2 CL3_Semantics_BasisOk_3
  CL3_Model_BasisTypeOk_1 CL3_Model_BasisLfp_1 CL3_Model_BasisLfp_2 CL3_Model_BasisLfp_3 CL3_Model_BasisLfp_4
  CL3_Model_BasisLfp_5 CL3_Model_BasisLfp_6 CL3_Model_BasisLfp_7 CL3_Model_BasisLfp_8 CL3_Model_BasisLfp_9
  CL3_Model_BasisLfp_10 CL3_Model_BasisLfp_11 CL3_Model_BasisLfp_12 CL3_Model_BasisLfp_13 CL3_Model_BasisLfp_14
  CL3_Model_BasisLfp_15 CL3_Model_BasisLfp_16 CL3_Model_Install_1 CL3_Model_Install_2 CL3_Model_Install_3
  CL3_Model_Install_4 CL3_Model_Install_5 CL3_Model_Install_6 CL3_Semantics_BasisType_1
  CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3 CL3_Verify_Denote_Install_1
  CL3_Verify_Denote_Install_2 CL3_Model_BasisEmpty_1
  CLT_Prelude CLT_Verify_Denote_VClosed CLT_SetModel_Value CLT_Semantics_WellDenoted CLT_Kernel_Basis_Builder
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem extendEmpty_info[local]:
  CL_emptyI = CL_ConstantInfo_indInfo
    <| name := CL_emptyName; levelParams := []; type := CL_Expr_sort (CL_Level_succ CL_Level_zero) |>
    <| eta := F; all := [CL_emptyName]; nparams := 0; nIdx := 0; ctors := []; neverZero := T |>
Proof
  simp [CL_emptyI_def, CL_emptyA_def, CL_ConstantInfo_toConstantVal_def, CL_BasisDSL_type1_def]
QED

Theorem extendEmpty_name[local]:
  CL_ConstantInfo_name CL_emptyI = CL_emptyName
Proof
  simp [CL_emptyI_def, CL_emptyA_def, CL_ConstantInfo_name_def,
        CL_ConstantInfo_toConstantVal_def]
QED

Theorem extendEmpty_find[local]:
  !env. CL_Env_findQ <| consts := CL_emptyI :: env.consts; tables := env.tables |> CL_emptyName = SOME CL_emptyI
Proof
  simp [GSYM extendEmpty_name, CL_Env_findQ_cons_self]
QED

Theorem extendEmpty_head[local]:
  !env. CL_EnvWF <| consts := CL_emptyI :: env.consts; tables := env.tables |> ==>
    CL_Model_ConsHead env CL_emptyI (\psi. CL_Term_Term_const CL_Term_BConst_empty [1])
Proof
  rpt strip_tac >> irule CL_Model_ConsHead_ofBasis >>
  simp [extendEmpty_name, CL_Term_Term_Closed_def, CL_Term_Term_bvarsBelow_def] >>
  simp [CL_emptyI_def, CL_pinnedInfo_def, CL_Verify_pinnedStructT_def] >>
  EVAL_TAC >> simp []
QED

Theorem extendEmpty_pending[local]:
  !L env mp.
    CL_SetTheory L /\ CL_Model_EnvModel L env (FST mp) /\
    CL_Model_EnvModelM L env (FST mp) (SND mp) /\
    CL_Env_findQ env CL_emptyName = NONE /\
    CL_EnvWF <| consts := CL_emptyI :: env.consts; tables := env.tables |> ==>
    ?mp'.
      (CL_Model_EnvModel L <| consts := CL_emptyI :: env.consts; tables := env.tables |> (FST mp') /\
       CL_Model_EnvModelM L <| consts := CL_emptyI :: env.consts; tables := env.tables |> (FST mp') (SND mp')) /\
      FST mp' = CL_Verify_acvalWith (FST mp) CL_emptyName (\psi. CL_Term_Term_const CL_Term_BConst_empty [1]) /\
      CL_Model_CoverRel L env <| consts := CL_emptyI :: env.consts; tables := env.tables |> (FST mp) (FST mp') /\
      (CL_Model_LfpCover L env (SND mp) [] ==>
       CL_Model_LfpCover L <| consts := CL_emptyI :: env.consts; tables := env.tables |> (SND mp') [CL_emptyName])
Proof
  rpt strip_tac >>
  qpat_assum ‘CL_SetTheory L’ (fn hL =>
    qpat_assum ‘CL_Model_EnvModel L env (FST mp)’ (fn h1 =>
      qpat_assum ‘CL_Model_EnvModelM L env (FST mp) (SND mp)’ (fn h2 =>
        let val spec = fn th => MP (Q.SPECL [‘env’, ‘mp’] (MATCH_MP th hL)) (CONJ h1 h2)
        in
          mp_tac (Q.SPECL [‘CL_emptyI’, ‘\psi. CL_Term_Term_const CL_Term_BConst_empty [1]’, ‘[]’]
                   (spec CL_Model_coverA_pend)) >>
          mp_tac (Q.SPECL [‘CL_emptyI’, ‘\psi. CL_Term_Term_const CL_Term_BConst_empty [1]’]
                   (spec CL_Model_declStep_preserves_of_basis_cons))
        end))) >>
  simp [extendEmpty_name, CL_Model_denote_emptyA_type, extendEmpty_head,
        CL_Semantics_WellDenoted_def] >>
  simp [CL_emptyI_def, CL_Model_WellDenotedTy_bconst_type,
        CL_Semantics_interp_def, CL_Semantics_bval_mem_type] >>
  ‘~CL_natOpName CL_emptyName /\ CL_emptyName <> CL_natName /\
    CL_emptyName <> CL_natZeroName /\ CL_emptyName <> CL_natSuccName /\
    CL_eqName <> CL_emptyName’ by EVAL_TAC >>
  simp []
QED

val emptyCv = ‘(<| name := CL_emptyName; levelParams := [];
                  type := CL_Expr_sort (CL_Level_succ CL_Level_zero) |> : CL_ConstantVal)’;
val emptyCaps = ‘(<| eta := F; all := [CL_emptyName]; nparams := 0;
                    nIdx := 0; ctors := []; neverZero := T |> : CL_IndCaps)’;
Theorem extendEmpty_stored[local]:
  !L env. CL_SetTheory L ==>
    CL_Model_LfpStored L <| consts := CL_emptyI :: env.consts; tables := env.tables |>
      (CL_Model_emptyLfp L CL_emptyName 1)
Proof
  rpt strip_tac >>
  qpat_assum ‘CL_SetTheory L’ (fn hL =>
    mp_tac (Q.SPECL [‘env’, emptyCv, emptyCaps, ‘\psi. 1’, ‘\x. CL_SetTheory_empty L’,
              ‘\j xs. CL_SetTheory_unitAt L 1’, ‘\j. CL_emptyName’, ‘\j. []’]
              (MATCH_MP CL_Model_lfp0_stored hL))) >>
  simp [GSYM extendEmpty_info, CL_Model_emptyLfp_def]
QED

Theorem extendEmpty_reads[local]:
  !L env acval. CL_SetTheory L ==>
    CL_Model_LfpReads L acval <| consts := CL_emptyI :: env.consts; tables := env.tables |>
      (CL_Model_emptyLfp L CL_emptyName 1)
Proof
  rpt strip_tac >>
  qpat_assum ‘CL_SetTheory L’ (fn hL =>
    mp_tac (Q.SPECL [‘acval’, ‘<| consts := CL_emptyI :: env.consts; tables := env.tables |>’,
              emptyCv, emptyCaps, ‘CL_emptyName’, ‘\psi. 1’, ‘\x. CL_SetTheory_empty L’,
              ‘\j xs. CL_SetTheory_unitAt L 1’, ‘0’, ‘\j. CL_emptyName’, ‘\j. []’]
              (MATCH_MP CL_Model_lfp0_reads hL))) >>
  simp [GSYM extendEmpty_info, extendEmpty_find, CL_Model_emptyLfp_def,
        CL_Verify_denote_sort, CL_Level_eval_def]
QED

Theorem extendEmpty_caps[local]:
  !L env. CL_SetTheory L ==>
    CL_Model_LfpCaps L <| consts := CL_emptyI :: env.consts; tables := env.tables |>
      (CL_Model_emptyLfp L CL_emptyName 1)
Proof
  rpt strip_tac >>
  qpat_assum ‘CL_SetTheory L’ (fn hL =>
    mp_tac (Q.SPECL [‘<| consts := CL_emptyI :: env.consts; tables := env.tables |>’,
              emptyCv, emptyCaps, ‘CL_emptyName’, ‘\psi. 1’, ‘\x. CL_SetTheory_empty L’,
              ‘\j xs. CL_SetTheory_unitAt L 1’, ‘0’, ‘\j. CL_emptyName’, ‘\j. []’]
              (MATCH_MP CL_Model_lfp0_caps hL))) >>
  simp [GSYM extendEmpty_info, extendEmpty_find, CL_Model_emptyLfp_def]
QED

Theorem extendEmpty_own[local]:
  !L env. CL_Model_LfpOwn <| consts := CL_emptyI :: env.consts; tables := env.tables |>
    (CL_Model_emptyLfp L CL_emptyName 1)
Proof
  rpt gen_tac >>
  (fn g as (_,w) =>
    mp_tac (ISPEC (rand w)
      (SIMP_RULE (srw_ss()) [GSYM extendEmpty_info]
        (Q.SPECL [‘env’, ‘CL_emptyI’, emptyCv, emptyCaps] CL_Model_lfpOwn_former0))) g) >>
  simp [extendEmpty_name, CL_Model_emptyLfp_def, CL_Model_lfp0_def,
        CL_Model_LfpDatum_member_def, CL_List_getD_def, CL_Option_getD_def, oEL_def]
QED

(* Lean: ConLeche.Model.extendEmpty  Model_BasisEmpty.lean:52 *)
Theorem CL_Model_extendEmpty:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       CL_Env_findQ env CL_emptyName = NONE ==>
       CL_EnvWF <| consts := (CL_emptyI :: env.consts) ; tables := env.tables |> ==>
       CL_Model_CoverStep L env mp <| consts := (CL_emptyI :: env.consts) ; tables := env.tables |>)
Proof
  rw [CL_Model_CoverStep_def] >>
  qpat_assum ‘CL_SetTheory L’ (fn hL =>
    qpat_assum ‘CL_Model_EnvModel L env (FST mp)’ (fn h1 =>
      qpat_assum ‘CL_Model_EnvModelM L env (FST mp) (SND mp)’ (fn h2 =>
        let
          val th = MP (Q.SPECL [‘env’, ‘<| consts := CL_emptyI :: env.consts; tables := env.tables |>’, ‘mp’]
                         (MATCH_MP CL_Model_coverTo_addLfp hL)) (CONJ h1 h2)
          val m = rand (rand (concl h1))
          val th = Q.SPECL [‘[]’, ‘[CL_emptyName]’, ‘[]’,
            ‘CL_Verify_acvalWith (FST ^m) CL_emptyName (\psi. CL_Term_Term_const CL_Term_BConst_empty [1])’] th
        in
          irule (DISCH_ALL (Q.SPEC ‘CL_Model_emptyLfp L CL_emptyName 1’ (UNDISCH th)))
        end))) >>
  rpt conj_tac >>
  TRY (irule extendEmpty_pending >> simp [] >> NO_TAC) >>
  TRY (irule CL_Model_emptyLfp_clause >>
       simp [CL_Verify_acvalWith_def, CL_Semantics_interp_def, CL_SetModel_bval_def] >> NO_TAC) >>
  TRY (simp [CL_Model_emptyLfp_def, CL_Model_lfp0_def,
             CL_Model_LfpDatum_member_def, CL_List_getD_def, CL_Option_getD_def] >> NO_TAC) >>
  simp [extendEmpty_stored] >>
  TRY (simp [CL_Model_emptyLfp_def] >> irule CL_Model_lfp0_ctorReads >> simp [] >> NO_TAC) >>
  simp [extendEmpty_reads, extendEmpty_caps, extendEmpty_own] >>
  simp [CL_Model_emptyLfp_def, CL_Model_lfp0_def, CL_Model_LfpDatum_member_def,
        CL_List_getD_def, CL_Option_getD_def, oEL_def, DECIDE “!n:num. n < 1 <=> n = 0”] >>
  rpt strip_tac >> gvs [oEL_def, extendEmpty_find] >> gvs [extendEmpty_info]
QED
