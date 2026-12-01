Theory CL_Verify_Denote_Inst_2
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
  CL_Verify_Denote_Inst_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

local
  fun use_IH ee dd =
    qpat_assum ‘!ee. CL_Expr_sizeB ee < CL_Expr_sizeB _ ==> _’
      (fn ih =>
        let val sth = Q.SPEC ee ih in
          SUBGOAL_THEN (lhand (concl sth))
            (fn h => assume_tac (Q.SPEC dd (MP sth h)))
          >- (simp [CL_Expr_sizeB_def, CLT_sizeB_instantiate1] >>
              intLib.ARITH_TAC)
        end) >>
    qpat_x_assum ‘_ <= _ ==> CL_Expr_fvarsBelow _ _ ==> _’
      (fn th =>
        SUBGOAL_THEN (lhand (concl th))
          (fn h =>
            let val th' = MP th h in
              SUBGOAL_THEN (lhand (concl th'))
                (fn h' => assume_tac (MP th' h'))
            end)
        >- (simp [] >> intLib.ARITH_TAC)
        >- (asm_simp_tac (srw_ss()) [] >>
            irule CL_Expr_fvarsBelow_instantiate1 >> first_assum ACCEPT_TAC))
  val open_body =
    asm_simp_tac bool_ss [GSYM CL_Expr_substFvarAt_instantiate1] >>
    use_IH ‘CL_Expr_instantiate1 body (CL_Expr_fvar (D + 1) ty) 0’ ‘D + 1’ >>
    ‘D + 1 - p = D - p + 1’ by intLib.ARITH_TAC >>
    qpat_x_assum ‘D + 1 - p = D - p + 1’ (fn h =>
      qpat_x_assum
        ‘CL_Verify_denote _ _ _ (D + 1) _ = OPTION_MAP _ _’
        (assume_tac o ONCE_REWRITE_RULE [h]))
  fun split_options readings =
    MAP_EVERY (fn q => Cases_on q >> fs []) readings >>
    BasicProvers.EVERY_CASE_TAC >>
    fs [CL_Term_Term_inst_def, CL_Verify_projNV_inst]
  val ty_reading = ‘CL_Verify_denote acval env phi (D + 1) ty’
  val body_reading =
    ‘CL_Verify_denote acval env phi ((D + 1) + 1)
       (CL_Expr_instantiate1 body (CL_Expr_fvar (D + 1) ty) 0)’
in

(* Lean: ConLeche.Verify.denote_substFvarAt  Verify_Denote_Inst.lean:178 *)
Theorem CL_Verify_denote_substFvarAt:
  !env phi acval.
    (!n psi k. CL_Term_Term_liftN 1 (acval n psi) k = acval n psi) ==>
    (!n psi y k. CL_Term_Term_inst (acval n psi) y k = acval n psi) ==>
    !p a x.
      CL_Expr_WScoped p a ==>
      CL_Expr_looseBVarsBounded 0 a ==>
      CL_Verify_denote acval env phi p a = SOME x ==>
      !e D. p <= D ==>
        CL_Expr_fvarsBelow (D + 1) e ==>
        CL_Verify_denote acval env phi D (CL_Expr_substFvarAt p a e) =
        OPTION_MAP (\x1. CL_Term_Term_inst x1 x (D - p))
          (CL_Verify_denote acval env phi (D + 1) e)
Proof
  rpt gen_tac >> disch_tac >> disch_tac >> rpt gen_tac >>
  rpt disch_tac >> numLib.measureInduct_on ‘CL_Expr_sizeB e’ >>
  Cases_on ‘e’ >> simp [CL_Expr_fvarsBelow_def] >> rpt strip_tac
  >~ [‘CL_Expr_substFvarAt p a (CL_Expr_fvar idx ty)’] >-
    (Cases_on ‘idx = p’
     >- (
         ‘CL_Verify_denote acval env phi D a =
          SOME (CL_Term_Term_liftN (D - p) x 0)’ by
           (qspecl_then [‘env’, ‘phi’, ‘acval’] mp_tac CL_Verify_denote_lift >>
            asm_simp_tac bool_ss [] >>
            disch_then (qspecl_then [‘p’, ‘a’] mp_tac) >>
            asm_simp_tac bool_ss [] >>
            disch_then (qspec_then ‘D’ mp_tac) >> simp []) >>
         simp [CL_Expr_substFvarAt_def, CL_Verify_denote_def, CL_Term_Term_inst_def]) >>
     Cases_on ‘p < idx’
     >- (‘D - idx < D - p’ by intLib.ARITH_TAC >>
         simp [CL_Expr_substFvarAt_def, CL_Verify_denote_def, CL_Term_Term_inst_def] >>
         intLib.ARITH_TAC) >>
     ‘~(D - idx < D - p) /\ D - idx <> D - p’ by intLib.ARITH_TAC >>
     simp [CL_Expr_substFvarAt_def, CL_Verify_denote_def, CL_Term_Term_inst_def] >>
     intLib.ARITH_TAC)
  >~ [‘CL_Expr_substFvarAt p a (CL_Expr_app fe b)’] >-
    (use_IH ‘fe’ ‘D’ >> use_IH ‘b’ ‘D’ >>
     simp [CL_Expr_substFvarAt_def, CL_Verify_denote_def] >>
     split_options [‘CL_Verify_denote acval env phi (D + 1) fe’,
                    ‘CL_Verify_denote acval env phi (D + 1) b’])
  >~ [‘CL_Expr_substFvarAt p a (CL_Expr_lam ty body)’] >-
    (use_IH ‘ty’ ‘D’ >>
     simp [CL_Expr_substFvarAt_def, CL_Verify_denote_def] >>
     open_body >> split_options [ty_reading, body_reading])
  >~ [‘CL_Expr_substFvarAt p a (CL_Expr_forallE ty body)’] >-
    (use_IH ‘ty’ ‘D’ >>
     simp [CL_Expr_substFvarAt_def, CL_Verify_denote_def] >>
     open_body >> split_options [ty_reading, body_reading])
  >~ [‘CL_Expr_substFvarAt p a (CL_Expr_letE ty vall body)’] >-
    (use_IH ‘ty’ ‘D’ >> use_IH ‘vall’ ‘D’ >>
     simp [CL_Expr_substFvarAt_def, CL_Verify_denote_def] >>
     open_body >>
     split_options [ty_reading, ‘CL_Verify_denote acval env phi (D + 1) vall’,
                    body_reading])
  >~ [‘CL_Expr_substFvarAt p a (CL_Expr_proj sn i b)’] >-
    (use_IH ‘b’ ‘D’ >>
     simp [CL_Expr_substFvarAt_def, CL_Verify_denote_def] >>
     split_options [‘CL_Verify_denote acval env phi (D + 1) b’])
  >~ [‘CL_Expr_substFvarAt p a (CL_Expr_lit l)’] >-
    (Cases_on ‘l’ >>
     simp [CL_Expr_substFvarAt_def, CL_Verify_denote_def] >>
     IF_CASES_TAC >>
     simp [CL_Term_Term_inst_def, CL_Verify_charListT_inst, CL_Verify_natLitT_inst])
  >> simp [CL_Expr_substFvarAt_def, CL_Verify_denote_def,
           CL_Term_Term_inst_def] >> split_options []
QED

end
