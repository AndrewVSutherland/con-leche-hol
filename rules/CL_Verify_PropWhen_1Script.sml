Theory CL_Verify_PropWhen_1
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
  CLT_Verify_Shift CL_EvalLemmas CL_Kernel_Name_1 CL_Kernel_Expr_1 CL_Kernel_Expr_2 CL_Kernel_PropWhen_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.PropWhen.beq_zero_and  Verify_PropWhen.lean:30 *)
Theorem CL_PropWhen_beq_zero_and:
  !x y : num. (x = 0 /\ y = 0) = (MAX x y = 0)
Proof
  rw [MAX_DEF] >> decide_tac
QED

(* Lean: ConLeche.PropWhen.zeronessOf_sound  Verify_PropWhen.lean:34 *)
Theorem CL_PropWhen_zeronessOf_sound:
  !phi l. CL_PropWhen_holds phi (CL_Level_zeronessOf l) = (CL_Level_eval phi l = 0)
Proof
  gen_tac >> Induct_on `l` >>
  simp [CL_Level_zeronessOf_def, CL_Level_eval_def, CL_PropWhen_holds_def,
        CL_PropWhen_holds_inter, GSYM CL_PropWhen_beq_zero_and] >>
  IF_CASES_TAC >> simp []
QED

(* Lean: ConLeche.Level.zeroWhereZero_sound  Verify_PropWhen.lean:60 *)
Theorem CL_Level_zeroWhereZero_sound:
  !s u. CL_Level_zeroWhereZero s u ==> !phi. CL_Level_eval phi s = 0 ==> CL_Level_eval phi u = 0
Proof
  rpt gen_tac >>
  simp [CL_Level_zeroWhereZero_def, GSYM CL_PropWhen_zeronessOf_sound] >>
  Cases_on `CL_Level_zeronessOf s` >> Cases_on `CL_Level_zeronessOf u` >>
  simp [CL_PropWhen_holds_def, EVERY_MEM] >> metis_tac []
QED

(* Lean: ConLeche.Level.zeronessOf_subst  Verify_PropWhen.lean:103 *)
Theorem CL_Level_zeronessOf_subst:
  !ks vs l. CL_Level_zeronessOf (CL_Level_subst ks vs l) = CL_Level_substPW ks vs (CL_Level_zeronessOf l)
Proof
  rpt (gen_tac ORELSE NO_TAC) >>
  qid_spec_tac `l` >> Induct >>
  simp [CL_Level_subst_def, CL_Level_zeronessOf_def, CL_Level_substPW_def,
        CL_PropWhen_bindZ_def, CL_PropWhen_bindZ_go_def,
        CL_PropWhen_bindZ_inter, CL_PropWhen_inter_nil]
QED

(* Lean: ConLeche.Level.subst_go_map  Verify_PropWhen.lean:120 *)
Theorem CL_Level_subst_go_map:
  !sigma ps vs n. MEM n ps ==> LENGTH vs = LENGTH ps ==>
    CL_Level_subst_go ps (MAP sigma vs) n = sigma (CL_Level_subst_go ps vs n)
Proof
  gen_tac >> Induct_on `ps` >> simp [] >>
  gen_tac >> Cases_on `vs` >> simp [CL_Level_subst_go_def] >>
  rw [] >> fs []
QED

(* Lean: ConLeche.Level.substPW_comp  Verify_PropWhen.lean:142 *)
Theorem CL_Level_substPW_comp:
  !ks us ps vs pw. LENGTH vs = LENGTH ps ==> CL_PropWhen_paramsDefined ps pw ==>
    CL_Level_substPW ks us (CL_Level_substPW ps vs pw) =
    CL_Level_substPW ps (MAP (CL_Level_subst ks us) vs) pw
Proof
  rpt gen_tac >> strip_tac >> Cases_on `pw` >>
  simp [CL_Level_substPW_def, CL_PropWhen_bindZ_def, CL_PropWhen_paramsDefined_def] >>
  rename1 `EVERY _ pws ==> _` >> Induct_on `pws` >>
  simp [CL_PropWhen_bindZ_go_def, CL_PropWhen_bindZ_def, CL_PropWhen_bindZ_inter] >>
  rw [] >>
  simp [GSYM CL_Level_substPW_def, GSYM CL_Level_zeronessOf_subst,
        CL_Level_subst_go_map]
QED

(* Lean: ConLeche.Level.zeronessOf_paramsDefined  Verify_PropWhen.lean:177 *)
Theorem CL_Level_zeronessOf_paramsDefined:
  !ps' l. CL_Level_allParamsDefined ps' l ==> CL_PropWhen_paramsDefined ps' (CL_Level_zeronessOf l)
Proof
  gen_tac >> Induct_on `l` >>
  simp [CL_Level_allParamsDefined_def, CL_Level_zeronessOf_def,
        CL_PropWhen_paramsDefined_def] >>
  metis_tac [CL_PropWhen_paramsDefined_inter_of]
QED
