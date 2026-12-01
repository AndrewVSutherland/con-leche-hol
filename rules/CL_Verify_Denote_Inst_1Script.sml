Theory CL_Verify_Denote_Inst_1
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
  CL_Verify_Shift_1 CL_Verify_Shift_2 CL_Kernel_CoreDefs_1 CL_Verify_Subst_1 CL_Verify_Subst_2
  CL_Verify_Denote_1 CL_Verify_Denote_Depth_1 CL_Verify_Denote_Depth_2 CL_Verify_Denote_Depth_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Term.Term.liftN_zero  Verify_Denote_Inst.lean:51 *)
Theorem CL_Term_Term_liftN_zero:
  !e k. CL_Term_Term_liftN 0 e k = e
Proof
  Induct >> simp [CL_Term_Term_liftN_def]
QED

(* Lean: ConLeche.Term.Term.liftN_liftN  Verify_Denote_Inst.lean:67 *)
Theorem CL_Term_Term_liftN_liftN:
  !e n m k. CL_Term_Term_liftN n (CL_Term_Term_liftN m e k) k =
            CL_Term_Term_liftN (n + m) e k
Proof
  Induct >> simp [CL_Term_Term_liftN_def] >> rpt gen_tac >>
  IF_CASES_TAC >> simp [CL_Term_Term_liftN_def] >>
  IF_CASES_TAC >> fs [] >> decide_tac
QED

(* Lean: ConLeche.Verify.natLitT_inst  Verify_Denote_Inst.lean:110 *)
Theorem CL_Verify_natLitT_inst:
  !za sa y k.
    CL_Term_Term_inst za y k = za ==>
    CL_Term_Term_inst sa y k = sa ==>
    !n. CL_Term_Term_inst (CL_Verify_natLitT za sa n) y k =
        CL_Verify_natLitT za sa n
Proof
  rpt strip_tac >> Induct_on `n` >>
  simp [CL_Verify_natLitT_def, CL_Term_Term_inst_def]
QED

(* Lean: ConLeche.Verify.charListT_inst  Verify_Denote_Inst.lean:123 *)
Theorem CL_Verify_charListT_inst:
  !nilA consA ofNatA za sa y k.
    CL_Term_Term_inst nilA y k = nilA ==>
    CL_Term_Term_inst consA y k = consA ==>
    CL_Term_Term_inst ofNatA y k = ofNatA ==>
    CL_Term_Term_inst za y k = za ==>
    CL_Term_Term_inst sa y k = sa ==>
    !cs. CL_Term_Term_inst (CL_Verify_charListT nilA consA ofNatA za sa cs) y k =
         CL_Verify_charListT nilA consA ofNatA za sa cs
Proof
  rpt gen_tac >> rpt disch_tac >>
  `!n. CL_Term_Term_inst (CL_Verify_natLitT za sa n) y k =
       CL_Verify_natLitT za sa n` by metis_tac [CL_Verify_natLitT_inst] >>
  Induct >> simp [CL_Verify_charListT_def, CL_Term_Term_inst_def]
QED

(* Lean: ConLeche.Verify.denote_lift  Verify_Denote_Inst.lean:140 *)
Theorem CL_Verify_denote_lift:
  !env phi acval.
    (!n psi k. CL_Term_Term_liftN 1 (acval n psi) k = acval n psi) ==>
    !p e. CL_Expr_WScoped p e ==>
    !D. p <= D ==>
      CL_Verify_denote acval env phi D e =
      OPTION_MAP (\x. CL_Term_Term_liftN (D - p) x 0) (CL_Verify_denote acval env phi p e)
Proof
  rpt gen_tac >> disch_tac >> rpt gen_tac >> disch_tac >>
  Induct_on `D` >> rpt strip_tac
  >- (fs [] >> Cases_on `CL_Verify_denote acval env phi 0 e` >>
      simp [CL_Term_Term_liftN_zero]) >>
  Cases_on `p = SUC D`
  >- (gvs [] >> Cases_on `CL_Verify_denote acval env phi (SUC D) e` >>
      simp [CL_Term_Term_liftN_zero]) >>
  `p <= D` by decide_tac >>
  `CL_Expr_WScoped D e` by metis_tac [CL_Expr_WScoped_mono] >>
  `CL_Verify_denote acval env phi (SUC D) e =
     OPTION_MAP (\x. CL_Term_Term_liftN 1 x 0)
       (CL_Verify_denote acval env phi D e)` by
    (mp_tac (Q.SPECL [`env`, `phi`, `acval`] CL_Verify_denote_weaken_top) >>
     simp [] >> disch_then (qspecl_then [`D`, `e`] mp_tac) >> simp [ADD1]) >>
  `1 + (D - p) = SUC D - p` by decide_tac >>
  `CL_Verify_denote acval env phi D e =
     OPTION_MAP (\x. CL_Term_Term_liftN (D - p) x 0)
       (CL_Verify_denote acval env phi p e)` by fs [] >>
  asm_rewrite_tac [] >> Cases_on `CL_Verify_denote acval env phi p e` >>
  simp [CL_Term_Term_liftN_liftN]
QED
