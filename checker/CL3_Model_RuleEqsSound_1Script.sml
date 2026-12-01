Theory CL3_Model_RuleEqsSound_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT3_IsModel
  CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_Env CLT_SetTheory_Core CLT_Term_Syntax CL_Verify_Denote_Lemmas_1
  CLT_Model_Env_Laws CLT_Semantics_Interp CLT_Kernel_ExprOps CLT_Verify_Denote_VClosed CLT_Verify_Shift
  CL_Verify_Abstract_1 CL_Verify_Shift_1 CLT_Verify_Denote CLT_Kernel_Level CL_Verify_Level_1 CLT_Verify_Level
  CLT3_Kernel_Inductives_IotaRead CLT_Kernel_CoreDefs CLT_Kernel_Basis_Names CLT_SetTheory_Derive_Univ
  CLT_SetTheory_Derive_Graphs CLT_SetModel_Ops CL3_Denotes_1 CL3_Verify_Close_1 CL3_Model_Denotes_1
  CL3_Model_Denotes_2 CL3_Model_IndTele_1 CL3_Verify_Level_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.Fits  Model_RuleEqsSound.lean:47 *)
Inductive CL_Model_Fits:
[CL_Model_Fits_nil:]
  (!(rho:num -> 'V) (TT:CL_Expr). CL_Model_Fits L cval env phi rho TT [] rho TT)
[CL_Model_Fits_cons:]
  (!(rho:num -> 'V) (rho':num -> 'V) (A:CL_Expr) (B:CL_Expr) (R:CL_Expr) (A':'V) (x:'V) (xs:'V list).
     CL_Denotes L cval env phi rho A A' /\
     L.Mem x A' /\
     CL_Model_Fits L cval env phi (CL_push x rho) B xs rho' R ==>
     CL_Model_Fits L cval env phi rho (CL_Expr_forallE A B) (x :: xs) rho' R)
End

(* Lean: ConLeche.Model.teleFit_of_Fits  Model_RuleEqsSound.lean:59 *)
Theorem CL_Model_teleFit_of_Fits:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       (!(n:CL_Name) (psi:CL_Name -> num). CL_Term_Term_Closed (acval n psi)) ==>
       (!(env:CL_Env) (phi:CL_Name -> num) (xs:'V list) (d:num) (e:CL_Expr) (ta:CL_Term_Term) (rho:num -> 'V) (rho':num -> 'V) (R:CL_Expr).
          CL_Verify_denote acval env phi d e = SOME ta ==>
          CL_Expr_fvarsBelow d e ==>
          CL_Expr_looseBVarsBounded 0 e ==>
          CL_Model_Fits L (CL_Model_cvalOf L acval) env phi rho (CL_Expr_closeN d e 0) xs rho' R ==>
          (?(rest:'V). CL_Model_TeleFit L rho ta xs rest)))
Proof
  ntac 4 strip_tac >> ntac 2 gen_tac >> Induct
  >- metis_tac [CL_Model_TeleFit_nil] >>
  rpt gen_tac >> Cases_on `e` >>
  simp [CL_Expr_closeN_def, CL_Expr_fvarsBelow_def, CL_Expr_looseBVarsBounded_def] >>
  rpt strip_tac >>
  qpat_x_assum `CL_Model_Fits _ _ _ _ _ _ (_::_) _ _`
    (mp_tac o ONCE_REWRITE_RULE [CL_Model_Fits_cases]) >>
  simp [] >> strip_tac >> gvs [] >>
  drule CL_Verify_denote_forallE_inv >> strip_tac >> gvs [] >>
  rename1 `CL_Verify_denote acval env phi d ty = SOME tA` >>
  rename1 `CL_Verify_denote acval env phi (d + 1) (CL_Expr_instantiate1 bd (CL_Expr_fvar d ty) 0) = SOME bA` >>
  rename1 `L.Mem h AA` >>
  `CL_Denotes L (CL_Model_cvalOf L acval) env phi rho (CL_Expr_closeN d ty 0)
     (CL_Semantics_interp L rho tA)` by
     (irule CL_Model_Denotes_of_denote >> simp [] >> metis_tac []) >>
  `AA = CL_Semantics_interp L rho tA` by metis_tac [CL_Denotes_functional] >>
  gvs [] >>
  `CL_Expr_closeN (d + 1) (CL_Expr_instantiate1 bd (CL_Expr_fvar d ty) 0) 0 = CL_Expr_closeN d bd 1`
    by (irule (SIMP_RULE (srw_ss()) [] (Q.SPECL [`d`, `ty`, `bd`, `0`] CL_Expr_closeN_instantiate1)) >> simp []) 
  >>
  `?rest. CL_Model_TeleFit L (CL_push h rho) bA xs rest` by
    (qpat_x_assum `!d e ta rho rho' R. _`
      (qspecl_then [`d + 1`, `CL_Expr_instantiate1 bd (CL_Expr_fvar d ty) 0`, `bA`, `CL_push h rho`, `rho'`, `R`] mp_tac) >>
     simp [] >> disch_then irule >>
     conj_tac >- (irule CL_Expr_fvarsBelow_instantiate1 >> simp []) >>
     mp_tac (Q.SPECL [`d`, `ty`, `bd`, `0`] CL_looseBVarsBounded_instantiate1) >> simp []) >>
  qexists_tac `rest` >> irule CL_Model_TeleFit_cons >>
  simp [GSYM CL_Model_push_eq_cons]
QED

(* Lean: ConLeche.Model.PiTeleAV.bvarsBelow_rest  Model_RuleEqsSound.lean:88 *)
Theorem CL_Model_PiTeleAV_bvarsBelow_rest:
  !(n:num) (TT:CL_Term_Term) (Gamma:CL_Term_Term list) (R:CL_Term_Term).
    CL_Model_PiTeleAV n TT Gamma R ==>
    (!(k:num). CL_Term_Term_bvarsBelow k TT ==> CL_Term_Term_bvarsBelow (k + n) R)
Proof
  ho_match_mp_tac CL_Model_PiTeleAV_ind >> conj_tac >- simp [] >>
  simp [CL_Term_Term_bvarsBelow_def] >> rpt strip_tac >>
  first_x_assum (qspec_then `k + 1` mp_tac) >>
  simp [] >> `k + 1 + n = k + (n + 1)` by intLib.ARITH_TAC >> simp []
QED

(* Lean: ConLeche.Model.teleSkipFit_of_piTele  Model_RuleEqsSound.lean:96 *)
Theorem CL_Model_teleSkipFit_of_piTele:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(n:num) (TT:CL_Term_Term) (Gamma:CL_Term_Term list) (R:CL_Term_Term).
       CL_Model_PiTeleAV n TT Gamma R ==>
       (!(ps:'V list) (fs:'V list) (rho:num -> 'V) (rest:'V).
          LENGTH ps = n ==>
          CL_Model_TeleFit L (CL_Model_consN ps rho) R fs rest ==>
          CL_Model_TeleSkipFit L rho TT ps fs rest))
Proof
  ntac 2 strip_tac >> ho_match_mp_tac CL_Model_PiTeleAV_ind >> conj_tac
  >- (simp [CL_Model_consN_def, CL_Model_TeleSkipFit_fit]) >>
  rpt gen_tac >> strip_tac >> Cases_on `ps` >>
  simp [CL_Model_consN_def, GSYM ADD1] >> rpt strip_tac >>
  irule CL_Model_TeleSkipFit_skip >> first_x_assum irule >> simp []
QED

(* Lean: ConLeche.Model.substFn_map_subst_self  Model_RuleEqsSound.lean:107 *)
Theorem CL_Model_substFn_map_subst_self:
  !(phi:CL_Name -> num) (lps:CL_Name list) (ks:CL_Name list) (vs:CL_Level list).
    CL_Level_substFn phi ks (MAP (CL_Level_subst lps (MAP CL_Level_param lps)) vs) =
      CL_Level_substFn phi ks vs
Proof
  gen_tac >> gen_tac >> Induct >> Cases_on `vs` >>
  simp [FUN_EQ_THM, CL_Level_substFn_def, CL_Level_eval_subst,
        CL_Level_substFn_param_self] >> metis_tac []
QED

(* Lean: ConLeche.Model.substFn_ctorLevels  Model_RuleEqsSound.lean:119 *)
Theorem CL_Model_substFn_ctorLevels:
  !(phi:CL_Name -> num) (rl:CL_RecRule) (cnP:num) (lps:CL_Name list) (cvjLps:CL_Name list) (rP:num).
    CL_Level_substFn phi cvjLps (CL_RecRule_ctorLevels rl cvjLps) =
      CL_Level_substFn phi cvjLps
        (FST (CL_recFireComparands rl cnP lps (MAP CL_Level_param lps) cvjLps [] rP))
Proof
  rpt gen_tac >> Cases_on `rl.fire` >>
  simp [CL_RecRule_ctorLevels_def, CL_recFireComparands_def,
        CL_Model_substFn_map_subst_self] >>
  `MAP (\p. CL_Level_subst lps (MAP CL_Level_param lps) (CL_Level_param p)) cvjLps =
   MAP (CL_Level_subst lps (MAP CL_Level_param lps)) (MAP CL_Level_param cvjLps)`
    by simp [MAP_MAP_o, combinTheory.o_DEF] >>
  simp [CL_Model_substFn_map_subst_self]
QED

(* Lean: ConLeche.Model.map_interp_bvars  Model_RuleEqsSound.lean:134 *)
Theorem CL_Model_map_interp_bvars:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(sigma:num -> 'V) (oo:num) (zs:'V list).
       (!(i:num). i < LENGTH zs ==> sigma (oo + i) = EL i zs) ==>
       MAP (CL_Semantics_interp L sigma)
         (MAP (\(i:num). CL_Term_Term_bvar (oo + i)) (COUNT_LIST (LENGTH zs))) =
         zs)
Proof
  rpt strip_tac >>
  simp [LIST_EQ_REWRITE, LENGTH_COUNT_LIST, EL_MAP, EL_COUNT_LIST,
        CL_Semantics_interp_def]
QED

(* Lean: ConLeche.Model.skipAt  Model_RuleEqsSound.lean:143 *)
Definition CL_Model_skipAt_def:
  (CL_Model_skipAt : num -> num -> (num -> 'V) -> num -> 'V) (c:num) (k:num) (rho:num -> 'V) (i:num) =
    if i < c then rho i else rho (i + k)
End

(* Lean: ConLeche.Model.push_skipAt  Model_RuleEqsSound.lean:147 *)
Theorem CL_Model_push_skipAt:
  !(x:'V) (c:num) (k:num) (rho:num -> 'V).
    CL_push x (CL_Model_skipAt c k rho) = CL_Model_skipAt (c + 1) k (CL_push x rho)
Proof
  rw [FUN_EQ_THM] >> Cases_on `x'` >>
  simp [CL_push_def, CL_Model_skipAt_def, GSYM ADD1, ADD_CLAUSES]
QED

(* Lean: ConLeche.Model.strLitToConstructor_looseBVarsBounded  Model_RuleEqsSound.lean:159 *)
Theorem CL_Model_strLitToConstructor_looseBVarsBounded:
  !(s:CL_String) (c:num). CL_Expr_looseBVarsBounded c (CL_strLitToConstructor s)
Proof
  simp [CL_strLitToConstructor_def, CL_Expr_looseBVarsBounded_def] >>
  Induct >> simp [CL_Expr_looseBVarsBounded_def]
QED

(* Lean: ConLeche.Model.natLitToConstructor_looseBVarsBounded'  Model_RuleEqsSound.lean:167 *)
Theorem CL_Model_natLitToConstructor_looseBVarsBounded':
  !(n:num) (c:num). CL_Expr_looseBVarsBounded c (CL_natLitToConstructor n)
Proof
  Cases >> simp [CL_natLitToConstructor_def, CL_Expr_looseBVarsBounded_def]
QED

(* Lean: ConLeche.Model.insAt  Model_RuleEqsSound.lean:171 *)
Definition CL_Model_insAt_def:
  (CL_Model_insAt : num -> 'V list -> (num -> 'V) -> num -> 'V) (d:num) (Ys:'V list) (rho:num -> 'V) (i:num) =
    if i < d then rho i else if i - d < LENGTH Ys then EL (i - d) Ys else rho (i - LENGTH Ys)
End

(* Lean: ConLeche.Model.push_insAt  Model_RuleEqsSound.lean:177 *)
Theorem CL_Model_push_insAt:
  !(x:'V) (d:num) (Ys:'V list) (rho:num -> 'V).
    CL_push x (CL_Model_insAt d Ys rho) = CL_Model_insAt (d + 1) Ys (CL_push x rho)
Proof
  rw [FUN_EQ_THM] >> Cases_on `x'` >>
  simp [CL_push_def, CL_Model_insAt_def, GSYM ADD1, SUB_MONO_EQ] >>
  rpt (COND_CASES_TAC >> fs [CL_push_def]) >>
  `SUC n - LENGTH Ys = SUC (n - LENGTH Ys)` by intLib.ARITH_TAC >>
  simp [CL_push_def]
QED

(* Lean: ConLeche.Model.Denotes_congr_below  Model_RuleEqsSound.lean:199 *)
Theorem CL_Model_Denotes_congr_below:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(cval:CL_Name -> (CL_Name -> num) -> 'V) (env:CL_Env) (phi:CL_Name -> num) (rho:num -> 'V) (e:CL_Expr) (X:'V).
       CL_Denotes L cval env phi rho e X ==>
       (!(k:num) (rho':num -> 'V).
          CL_Expr_looseBVarsBounded k e ==>
          (!(i:num). i < k ==> rho i = rho' i) ==>
          CL_Denotes L cval env phi rho' e X))
Proof
  ntac 2 strip_tac >> ntac 3 gen_tac >>
  `!rho rho' k (x:'V). (!i. i < k ==> rho i = rho' i) ==>
     !i. i < k + 1 ==> CL_push x rho i = CL_push x rho' i` by
     (rpt gen_tac >> disch_tac >> Cases >> simp [CL_push_def, GSYM ADD1]) >>
  ho_match_mp_tac CL_Denotes_ind >>
  simp [CL_Expr_looseBVarsBounded_def, CL_Denotes_bvar, CL_Denotes_sort] >> rpt conj_tac
  >- metis_tac [CL_Denotes_const]
  >- metis_tac [CL_Denotes_app]
  >- (rpt strip_tac >> irule CL_Denotes_lam >> conj_tac
      >- (rpt strip_tac >> first_x_assum irule >> simp [] >> qexists_tac `k + 1` >> simp [] >> metis_tac []) >>
      metis_tac [])
  >- (rpt strip_tac >> irule CL_Denotes_pi >> conj_tac
      >- (rpt strip_tac >> first_x_assum irule >> simp [] >> qexists_tac `k + 1` >> simp [] >> metis_tac []) >>
      metis_tac [])
  >- (rpt strip_tac >> irule CL_Denotes_letE >> qexists_tac `X` >> conj_tac >>
      first_x_assum irule >> FIRST [qexists_tac `k` >> simp [] >> NO_TAC,
                                    qexists_tac `k + 1` >> simp [] >> metis_tac []])
  >- metis_tac [CL_Denotes_proj_table]
  >- (rpt strip_tac >> irule CL_Denotes_natLit >> first_x_assum irule >>
      qexists_tac `0` >> simp [CL_Model_natLitToConstructor_looseBVarsBounded'])
  >- (rpt strip_tac >> irule CL_Denotes_strLit >> first_x_assum irule >>
      qexists_tac `0` >> simp [CL_Model_strLitToConstructor_looseBVarsBounded])
QED

(* Lean: ConLeche.Model.Denotes_lit_any  Model_RuleEqsSound.lean:252 *)
Theorem CL_Model_Denotes_lit_any:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(cval:CL_Name -> (CL_Name -> num) -> 'V) (env:CL_Env) (phi:CL_Name -> num) (rho:num -> 'V) (rho':num -> 'V) (l:CL_Literal) (X:'V).
       CL_Denotes L cval env phi rho (CL_Expr_lit l) X ==> CL_Denotes L cval env phi rho' (CL_Expr_lit l) X)
Proof
  rpt strip_tac >>
  qpat_x_assum `CL_Denotes _ _ _ _ _ _ _` (fn h =>
    qpat_x_assum `CL_SetTheory L` (fn hL =>
      mp_tac (MATCH_MP (MATCH_MP CL_Model_Denotes_congr_below hL) h))) >>
  disch_then (qspecl_then [`0`, `rho'`] mp_tac) >>
  simp [CL_Expr_looseBVarsBounded_def]
QED

(* Lean: ConLeche.Model.Denotes_liftLooseBVars_inv  Model_RuleEqsSound.lean:257 *)
Theorem CL_Model_Denotes_liftLooseBVars_inv:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(cval:CL_Name -> (CL_Name -> num) -> 'V) (env:CL_Env) (phi:CL_Name -> num) (k:num) (e:CL_Expr) (c:num) (rho:num -> 'V) (X:'V).
       CL_Denotes L cval env phi rho (CL_Expr_liftLooseBVars k c e) X ==>
       CL_Denotes L cval env phi (CL_Model_skipAt c k rho) e X)
Proof
  ntac 2 strip_tac >> ntac 4 gen_tac >> Induct >>
  simp [CL_Expr_liftLooseBVars_def] >> rpt gen_tac >>
  TRY (strip_tac >> irule CL_Model_Denotes_lit_any >> simp [] >> qexists_tac `rho` >> simp [] >> NO_TAC) >>
  TRY (COND_CASES_TAC >> fs []) >>
  disch_then (mp_tac o ONCE_REWRITE_RULE [CL_Denotes_cases]) >>
  simp [] >> rpt strip_tac >> gvs [] >>
  TRY (simp [Once CL_Denotes_cases, CL_Model_skipAt_def, GREATER_EQ, NOT_LESS, ADD_COMM] >> NO_TAC) >>
  TRY (irule CL_Denotes_sort >> NO_TAC) >>
  TRY (irule CL_Denotes_const >> metis_tac [] >> NO_TAC) >>
  TRY (irule CL_Denotes_app >> metis_tac [] >> NO_TAC) >>
  TRY (irule CL_Denotes_proj_table >> metis_tac [] >> NO_TAC) >>
  TRY (irule CL_Denotes_lam >> simp [CL_Model_push_skipAt] >> metis_tac [] >> NO_TAC) >>
  TRY (irule CL_Denotes_pi >> simp [CL_Model_push_skipAt] >> metis_tac [] >> NO_TAC) >>
  TRY (irule CL_Denotes_letE >> simp [CL_Model_push_skipAt] >> metis_tac [])
QED
