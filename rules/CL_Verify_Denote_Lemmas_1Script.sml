Theory CL_Verify_Denote_Lemmas_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Kernel_Basis CLT_Kernel_Basis_And CLT_Kernel_Basis_Builder CLT_Kernel_Basis_Empty CLT_Kernel_Basis_Eq
  CLT_Kernel_Basis_False CLT_Kernel_Basis_Names CLT_Kernel_Basis_Nat CLT_Kernel_Basis_Quot CLT_Kernel_CoreDefs
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Inductives_IotaEq CLT_Kernel_Level
  CLT_Kernel_MixHash CLT_Kernel_Name CLT_Kernel_NatHash CLT_Kernel_PropRead CLT_Kernel_PropWhen
  CLT_Model_Currency CLT_Model_Env_EnvModel CLT_Model_Env_Laws CLT_Model_Rules_IORel CLT_Model_Rules_Inputs
  CLT_Model_Rules_Motive CLT_Prelude CLT_Rules_Rel CLT_Semantics_Interp CLT_Semantics_Sat
  CLT_Semantics_Tower_TowerKit CLT_Semantics_WellDenoted CLT_SetModel_Ops CLT_SetModel_Tower
  CLT_SetModel_TupleTower CLT_SetModel_Value CLT_SetTheory_Basic CLT_SetTheory_Core CLT_SetTheory_Derive_Choice
  CLT_SetTheory_Derive_Empty CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_LfpFam
  CLT_SetTheory_Derive_LfpTuple CLT_SetTheory_Derive_Natrec CLT_SetTheory_Derive_Omega
  CLT_SetTheory_Derive_Pair CLT_SetTheory_Derive_Pt CLT_SetTheory_Derive_Quot CLT_SetTheory_Derive_Sep
  CLT_SetTheory_Derive_Sigma CLT_SetTheory_Derive_Tg CLT_SetTheory_Derive_TypeU CLT_SetTheory_Derive_Univ
  CLT_Term_Const CLT_Term_Subst CLT_Term_Syntax CLT_Verify_Denote CLT_Verify_Denote_Lemmas
  CLT_Verify_Denote_OpenVars CLT_Verify_Denote_Pinned CLT_Verify_Denote_VClosed CLT_Verify_EnvPreds
  CLT_Verify_EnvWF CLT_Verify_Inductives_NestedRead CLT_Verify_InferLeaves CLT_Verify_Level CLT_Verify_ProjTele
  CLT_Verify_Shift CL_EvalLemmas CL_Kernel_Name_1 CL_Term_Syntax_1 CL_Kernel_Expr_1 CL_Kernel_Expr_2
  CL_Kernel_PropWhen_1 CL_Term_Subst_1 CL_Term_Subst_2 CL_Kernel_ExprOps_1 CL_Verify_Level_1 CL_Verify_Level_2
  CL_Kernel_CoreDefs_1 CL_Verify_Denote_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Verify.denote_app_inv  Verify_Denote_Lemmas.lean:30 *)
Theorem CL_Verify_denote_app_inv:
  CL_Verify_denote acval env phi d (CL_Expr_app f a) = SOME ea ==>
  ?fa aa. CL_Verify_denote acval env phi d f = SOME fa /\
          CL_Verify_denote acval env phi d a = SOME aa /\
          ea = CL_Term_Term_app fa aa
Proof
  simp [CL_Verify_denote_def] >> BasicProvers.EVERY_CASE_TAC >> simp []
QED

(* Lean: ConLeche.Verify.denote_proj_inv  Verify_Denote_Lemmas.lean:44 *)
Theorem CL_Verify_denote_proj_inv:
  CL_Verify_denote acval env phi d (CL_Expr_proj s i e) = SOME ea ==>
  ?ia entry. CL_Verify_denote acval env phi d e = SOME ia /\
             CL_Env_findProjQ env s i = SOME entry /\
             ea = CL_Verify_projNV (i + 1) ia
Proof
  simp [CL_Verify_denote_def] >> BasicProvers.EVERY_CASE_TAC >> simp []
QED

(* Lean: ConLeche.Verify.denote_forallE_inv  Verify_Denote_Lemmas.lean:67 *)
Theorem CL_Verify_denote_forallE_inv:
  CL_Verify_denote acval env phi d (CL_Expr_forallE ty bd) = SOME ea ==>
  ?ta ba. CL_Verify_denote acval env phi d ty = SOME ta /\
          CL_Verify_denote acval env phi (d + 1)
            (CL_Expr_instantiate1 bd (CL_Expr_fvar d ty) 0) = SOME ba /\
          ea = CL_Term_Term_pi ta ba
Proof
  simp [CL_Verify_denote_def] >> BasicProvers.EVERY_CASE_TAC >> simp []
QED

(* Lean: ConLeche.Verify.denote_lam_inv  Verify_Denote_Lemmas.lean:85 *)
Theorem CL_Verify_denote_lam_inv:
  CL_Verify_denote acval env phi d (CL_Expr_lam ty bd) = SOME ea ==>
  ?ta ba. CL_Verify_denote acval env phi d ty = SOME ta /\
          CL_Verify_denote acval env phi (d + 1)
            (CL_Expr_instantiate1 bd (CL_Expr_fvar d ty) 0) = SOME ba /\
          ea = CL_Term_Term_lam ta ba
Proof
  simp [CL_Verify_denote_def] >> BasicProvers.EVERY_CASE_TAC >> simp []
QED

(* Lean: ConLeche.Verify.denote_letE_inv  Verify_Denote_Lemmas.lean:103 *)
Theorem CL_Verify_denote_letE_inv:
  CL_Verify_denote acval env phi d (CL_Expr_letE ty v bd) = SOME ea ==>
  ?ta va ba. CL_Verify_denote acval env phi d ty = SOME ta /\
             CL_Verify_denote acval env phi d v = SOME va /\
             CL_Verify_denote acval env phi (d + 1)
               (CL_Expr_instantiate1 bd (CL_Expr_fvar d ty) 0) = SOME ba /\
             ea = CL_Term_Term_letE va ba
Proof
  simp [CL_Verify_denote_def] >> BasicProvers.EVERY_CASE_TAC >> simp []
QED

(* Lean: ConLeche.Verify.denote_natLit_inv  Verify_Denote_Lemmas.lean:124 *)
Theorem CL_Verify_denote_natLit_inv:
  CL_Verify_denote acval env phi d (CL_Expr_lit (CL_Literal_natVal n)) = SOME ea ==>
  CL_natLitSupported env /\
  ea = CL_Verify_natLitT (acval CL_natZeroName (CL_Level_substFn phi [] []))
                         (acval CL_natSuccName (CL_Level_substFn phi [] [])) n
Proof
  simp [CL_Verify_denote_def] >> IF_CASES_TAC >> simp []
QED

(* Lean: ConLeche.Verify.DenoteSpine.length  Verify_Denote_Lemmas.lean:150 *)
Theorem CL_Verify_DenoteSpine_length:
  CL_Verify_DenoteSpine acval env phi d ass vs ==> LENGTH ass = LENGTH vs
Proof
  qid_spec_tac `vs` >> qid_spec_tac `ass` >>
  ho_match_mp_tac CL_Verify_DenoteSpine_ind >> simp []
QED

(* Lean: ConLeche.Verify.denote_mkAppN_inv  Verify_Denote_Lemmas.lean:158 *)
Theorem CL_Verify_denote_mkAppN_inv:
  CL_Verify_denote acval env phi d (CL_Expr_mkAppN f ass) = SOME ea ==>
  ?fa vs. CL_Verify_denote acval env phi d f = SOME fa /\
          CL_Verify_DenoteSpine acval env phi d ass vs /\
          ea = CL_Term_Term_mkAppN fa vs
Proof
  qid_spec_tac `ea` >> qid_spec_tac `f` >> Induct_on `ass` >>
  simp [CL_Expr_mkAppN_def, CL_Term_Term_mkAppN_def,
        CL_Verify_DenoteSpine_nil] >>
  rpt gen_tac >> strip_tac
  >- (qexists_tac `[]` >>
      simp [CL_Term_Term_mkAppN_def, CL_Verify_DenoteSpine_nil]) >>
  first_x_assum (qspecl_then [`CL_Expr_app f h`, `ea`] mp_tac) >>
  simp [] >> rpt strip_tac >>
  drule CL_Verify_denote_app_inv >> rpt strip_tac >>
  qexistsl_tac [`fa'`, `aa::vs`] >>
  simp [CL_Term_Term_mkAppN_def, CL_Verify_DenoteSpine_cons]
QED

(* Lean: ConLeche.Verify.DenoteSpine.take  Verify_Denote_Lemmas.lean:175 *)
Theorem CL_Verify_DenoteSpine_take:
  CL_Verify_DenoteSpine acval env phi d ass vs ==>
  !n. CL_Verify_DenoteSpine acval env phi d (TAKE n ass) (TAKE n vs)
Proof
  qid_spec_tac `vs` >> qid_spec_tac `ass` >>
  ho_match_mp_tac CL_Verify_DenoteSpine_ind >>
  simp [TAKE_nil, CL_Verify_DenoteSpine_nil] >>
  rpt strip_tac >> Cases_on `n` >>
  simp [TAKE, CL_Verify_DenoteSpine_rules]
QED

(* Lean: ConLeche.Verify.DenoteSpine.drop  Verify_Denote_Lemmas.lean:187 *)
Theorem CL_Verify_DenoteSpine_drop:
  CL_Verify_DenoteSpine acval env phi d ass vs ==>
  !n. CL_Verify_DenoteSpine acval env phi d (DROP n ass) (DROP n vs)
Proof
  qid_spec_tac `vs` >> qid_spec_tac `ass` >>
  ho_match_mp_tac CL_Verify_DenoteSpine_strongind >>
  simp [DROP_nil, CL_Verify_DenoteSpine_nil] >>
  rpt strip_tac >> Cases_on `n` >>
  simp [DROP, CL_Verify_DenoteSpine_rules]
QED

(* Lean: ConLeche.Verify.DenoteSpine.append  Verify_Denote_Lemmas.lean:199 *)
Theorem CL_Verify_DenoteSpine_append:
  CL_Verify_DenoteSpine acval env phi d ass vs ==>
  CL_Verify_DenoteSpine acval env phi d bs ws ==>
  CL_Verify_DenoteSpine acval env phi d (ass ++ bs) (vs ++ ws)
Proof
  qid_spec_tac `vs` >> qid_spec_tac `ass` >>
  ho_match_mp_tac CL_Verify_DenoteSpine_ind >>
  simp [] >> metis_tac [CL_Verify_DenoteSpine_cons]
QED

(* Lean: ConLeche.Verify.DenoteSpine.map_list  Verify_Denote_Lemmas.lean:208 *)
Theorem CL_Verify_DenoteSpine_map_list:
  !env phi acval d g GG l.
    (!j. MEM j l ==> CL_Verify_denote acval env phi d (g j) = SOME (GG j)) ==>
    CL_Verify_DenoteSpine acval env phi d (MAP g l) (MAP GG l)
Proof
  rpt gen_tac >> Induct_on `l` >>
  simp [CL_Verify_DenoteSpine_nil] >>
  metis_tac [CL_Verify_DenoteSpine_cons]
QED

(* Lean: ConLeche.Verify.denote_mkAppN  Verify_Denote_Lemmas.lean:221 *)
Theorem CL_Verify_denote_mkAppN:
  CL_Verify_DenoteSpine acval env phi d ass vs ==>
  !f fa. CL_Verify_denote acval env phi d f = SOME fa ==>
         CL_Verify_denote acval env phi d (CL_Expr_mkAppN f ass) =
         SOME (CL_Term_Term_mkAppN fa vs)
Proof
  qid_spec_tac `vs` >> qid_spec_tac `ass` >>
  ho_match_mp_tac CL_Verify_DenoteSpine_ind >>
  simp [CL_Expr_mkAppN_def, CL_Term_Term_mkAppN_def] >>
  rpt strip_tac >> first_x_assum irule >> simp [CL_Verify_denote_def]
QED

(* Lean: ConLeche.Verify.DenoteSpine.getD  Verify_Denote_Lemmas.lean:235 *)
Theorem CL_Verify_DenoteSpine_getD:
  CL_Verify_DenoteSpine acval env phi d ass vs ==>
  !dflt i. i < LENGTH ass ==>
           CL_Verify_denote acval env phi d (CL_List_getD ass i dflt) =
           SOME (CL_List_getD vs i CL_Term_instInhabitedTerm)
Proof
  qid_spec_tac `vs` >> qid_spec_tac `ass` >>
  ho_match_mp_tac CL_Verify_DenoteSpine_ind >> simp [] >>
  rpt strip_tac >> Cases_on `i` >>
  gvs [CL_List_getD_def, CL_Option_getD_def, oEL_def]
QED
