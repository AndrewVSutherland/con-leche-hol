Theory CL_Kernel_ExprOps_1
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
  CLT_Verify_Shift CL_EvalLemmas CL_Kernel_Name_1 CL_Kernel_Expr_1 CL_Kernel_Expr_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Expr.bvarBound  Kernel_ExprOps.lean:78 *)
Definition CL_Expr_bvarBound_def:
  CL_Expr_bvarBound (CL_Expr_bvar i) = i + 1 /\
  CL_Expr_bvarBound (CL_Expr_fvar _ _) = 0 /\
  CL_Expr_bvarBound (CL_Expr_sort _) = 0 /\
  CL_Expr_bvarBound (CL_Expr_const _ _) = 0 /\
  CL_Expr_bvarBound (CL_Expr_lit _) = 0 /\
  CL_Expr_bvarBound (CL_Expr_app f a) = MAX (CL_Expr_bvarBound f) (CL_Expr_bvarBound a) /\
  CL_Expr_bvarBound (CL_Expr_lam ty body) = MAX (CL_Expr_bvarBound ty) (CL_Expr_bvarBound body - 1) /\
  CL_Expr_bvarBound (CL_Expr_forallE ty body) = MAX (CL_Expr_bvarBound ty) (CL_Expr_bvarBound body - 1) /\
  CL_Expr_bvarBound (CL_Expr_letE ty vall body) =
    MAX (MAX (CL_Expr_bvarBound ty) (CL_Expr_bvarBound vall)) (CL_Expr_bvarBound body - 1) /\
  CL_Expr_bvarBound (CL_Expr_proj _ _ e) = CL_Expr_bvarBound e
End

(* Lean: ConLeche.Expr.bvarBRaw_exact  Kernel_ExprOps.lean:238 *)
Theorem CL_Expr_bvarBRaw_exact:
  !e. CL_Expr_bvarBRaw e < CL_satRange ==> CL_Expr_bvarBRaw e = CL_Expr_bvarBound e
Proof
  Induct >>
  simp [CL_Expr_bvarBound_def, CL_Expr_bvarBRaw_bvar,
        CL_Expr_bvarBRaw_fvar, CL_Expr_bvarBRaw_sort, CL_Expr_bvarBRaw_const,
        CL_Expr_bvarBRaw_lit, CL_Expr_bvarBRaw_app, CL_Expr_bvarBRaw_lam,
        CL_Expr_bvarBRaw_forallE, CL_Expr_bvarBRaw_letE, CL_Expr_bvarBRaw_proj,
        MAX_LT] >>
  TRY (rw [MIN_DEF] >> NO_TAC) >>
  rw [] >> fs [MAX_LT] >>
  TRY (rename1 ‘CL_Expr_bvarBRaw b - 1’ >>
       qspec_then ‘b’ mp_tac CL_Expr_bvarBRaw_lt >>
       simp [CL_satRange_def] >> strip_tac >>
       ‘CL_Expr_bvarBRaw b < CL_satRange’ by
         (fs [CL_satRange_def] >> decide_tac)) >>
  fs []
QED

(* Lean: ConLeche.Expr.MemoBInv  Kernel_ExprOps.lean:280 *)
Definition CL_Expr_MemoBInv_def:
  CL_Expr_MemoBInv memo <=> !e r. FLOOKUP memo e = SOME r ==> r = CL_Expr_bvarBound e
End

(* Lean: ConLeche.Expr.MemoBInv.empty  Kernel_ExprOps.lean:284 *)
Theorem CL_Expr_MemoBInv_empty:
  CL_Expr_MemoBInv FEMPTY
Proof
  simp [CL_Expr_MemoBInv_def]
QED

(* Lean: ConLeche.Expr.MemoBInv.insert  Kernel_ExprOps.lean:287 *)
Theorem CL_Expr_MemoBInv_insert:
  !memo. CL_Expr_MemoBInv memo ==> !e r. r = CL_Expr_bvarBound e ==> CL_Expr_MemoBInv (memo |+ (e,r))
Proof
  rw [CL_Expr_MemoBInv_def, FLOOKUP_UPDATE] >>
  fs [AllCaseEqs()] >> metis_tac []
QED

(* Lean: ConLeche.Expr.bvarBoundGo_spec  Kernel_ExprOps.lean:299 *)
Theorem CL_Expr_bvarBoundGo_spec:
  !e memo. CL_Expr_MemoBInv memo ==>
    FST (CL_Expr_bvarBoundGo memo e) = CL_Expr_bvarBound e /\
    CL_Expr_MemoBInv (SND (CL_Expr_bvarBoundGo memo e))
Proof
  Induct >> rpt gen_tac >> strip_tac >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [CL_Expr_bvarBoundGo_def]) THENC
            RAND_CONV (ONCE_REWRITE_CONV [CL_Expr_bvarBoundGo_def])) >>
  gvs [CL_Expr_bvarBound_def, pairTheory.UNCURRY_VAR] >>
  CASE_TAC >> gvs [] >>
  TRY (qpat_x_assum ‘CL_Expr_MemoBInv memo’
         (strip_assume_tac o REWRITE_RULE [CL_Expr_MemoBInv_def]) >>
       first_x_assum drule >> simp [CL_Expr_bvarBound_def] >> NO_TAC) >>
  fs [CL_Expr_MemoBInv_insert, CL_Expr_bvarBound_def]
QED

(* Lean: ConLeche.Expr.bvarBoundMemo_eq  Kernel_ExprOps.lean:355 *)
Theorem CL_Expr_bvarBoundMemo_eq:
  !e. CL_Expr_bvarBoundMemo e = CL_Expr_bvarBound e
Proof
  simp [CL_Expr_bvarBoundMemo_def, CL_Expr_bvarBoundGo_spec, CL_Expr_MemoBInv_empty]
QED

(* Lean: ConLeche.Expr.bvarB_eq  Kernel_ExprOps.lean:360 *)
Theorem CL_Expr_bvarB_eq:
  !e. CL_Expr_bvarB e = CL_Expr_bvarBound e
Proof
  rw [CL_Expr_bvarB_def, CL_Expr_bvarBoundMemo_eq] >>
  irule CL_Expr_bvarBRaw_exact >>
  rename1 ‘CL_Expr_bvarBRaw e’ >>
  qspec_then ‘e’ mp_tac CL_Expr_bvarBRaw_lt >>
  fs [CL_satRange_def] >> decide_tac
QED

(* Lean: ConLeche.Expr.instantiate1_eq_self  Kernel_ExprOps.lean:517 *)
Theorem CL_Expr_instantiate1_eq_self:
  !v e k. CL_Expr_looseBVarsBounded k e ==> CL_Expr_instantiate1 e v k = e
Proof
  gen_tac >> Induct >> rw [CL_Expr_looseBVarsBounded_def, CL_Expr_instantiate1_def] >>
  decide_tac
QED

(* Lean: ConLeche.Expr.instantiateList_nil  Kernel_ExprOps.lean:601 *)
Theorem CL_Expr_instantiateList_nil:
  !e d. CL_Expr_instantiateList e [] d = e
Proof
  Induct >> rw [CL_Expr_instantiateList_def]
QED

(* Lean: ConLeche.Expr.instantiateList_cons  Kernel_ExprOps.lean:607 *)
Theorem CL_Expr_instantiateList_cons:
  !vs e v d. CL_Expr_instantiateList e (v::vs) d =
    CL_Expr_instantiate1 (CL_Expr_instantiateList e vs (d + 1)) v d
Proof
  gen_tac >> completeInduct_on ‘LENGTH vs’ >> gen_tac >> disch_tac >> gvs [] >> Induct >>
  rpt strip_tac >>
  TRY (simp [CL_Expr_instantiateList_def, CL_Expr_instantiate1_def] >> NO_TAC) >>
  rename1 ‘CL_Expr_instantiateList (CL_Expr_bvar j) (v::vs) d’ >>
  Cases_on ‘j < d’
  >- (‘j < d + 1 /\ j <> d /\ ~(d < j)’ by decide_tac >>
      simp [CL_Expr_instantiateList_def, CL_Expr_instantiate1_def]) >>
  Cases_on ‘j = d’
  >- gvs [CL_Expr_instantiateList_def, CL_Expr_instantiate1_def, CL_Expr_instantiateList_nil] >>
  ‘?i. j = d + 1 + i’ by (qexists_tac ‘j - d - 1’ >> decide_tac) >>
  PURE_REWRITE_TAC [CL_Expr_instantiateList_def] >>
  ‘j - d = SUC i’ by decide_tac >> pop_assum SUBST1_TAC >>
  ‘j - (d + 1) = i’ by decide_tac >> pop_assum SUBST1_TAC >>
  ‘~(j < d + 1)’ by decide_tac >>
  asm_simp_tac bool_ss [LENGTH, LESS_MONO_EQ, EL, TAKE_cons] >>
  Cases_on ‘i < LENGTH vs’
  >- (qpat_x_assum ‘!m. _ < _ ==> _’
        (drule_then (qspec_then ‘TAKE i vs’ mp_tac)) >>
      simp []) >>
  ‘j - LENGTH vs <> d /\ d < j - LENGTH vs /\
   j - SUC (LENGTH vs) = j - LENGTH vs - 1’ by decide_tac >>
  fs [CL_Expr_instantiate1_def]
QED

(* Lean: ConLeche.Expr.sizeB_instantiate1  Kernel_ExprOps.lean:726 *)
Theorem CL_Expr_sizeB_instantiate1:
  !v. CL_Expr_sizeB v = 1 ==> !e d. CL_Expr_sizeB (CL_Expr_instantiate1 e v d) = CL_Expr_sizeB e
Proof
  gen_tac >> strip_tac >> Induct >>
  rw [CL_Expr_instantiate1_def, CL_Expr_sizeB_def]
QED

(* Lean: ConLeche.Expr.instPisAt  Kernel_ExprOps.lean:893 *)
Definition CL_Expr_instPisAt_def:
  CL_Expr_instPisAt [] e = SOME ([],e) /\
  CL_Expr_instPisAt (a::ass) (CL_Expr_forallE dom body) =
    OPTION_MAP (\(ds,rest). (dom::ds,rest))
      (CL_Expr_instPisAt ass (CL_Expr_instantiate1 body a 0)) /\
  CL_Expr_instPisAt (_::_) _ = NONE
Termination
  WF_REL_TAC ‘measure (LENGTH o FST)’ >> simp []
End

(* Lean: ConLeche.Expr.fvarTypeD  Kernel_ExprOps.lean:911 *)
Definition CL_Expr_fvarTypeD_def:
  CL_Expr_fvarTypeD (CL_Expr_fvar _ ty) = ty /\
  CL_Expr_fvarTypeD e = e
End
