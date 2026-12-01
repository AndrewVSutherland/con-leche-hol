Theory CL3_Verify_Inductives_NestCallSyn_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Kernel_Name CLT_Prelude CL_Verify_Subst_1 CLT_Kernel_ExprOps CL_Kernel_ExprOps_1 CL_Verify_Shift_2
  CL_Verify_Abstract_1 CLT_Verify_Shift CL3_Kernel_Inductives_Positivity_1 CL3_Kernel_Inductives_RecCheck_1
  CL3_Verify_SubstFvars_1 CL3_Verify_SubstFvars_2 CL3_Verify_SubstFvars_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Expr.eraseFVarTys_eq_iff  Verify_Inductives_NestCallSyn.lean:33 *)
Theorem CL_Expr_eraseFVarTys_eq_iff:
  !(a:CL_Expr) (b:CL_Expr). CL_Expr_eraseFVarTys a = CL_Expr_eraseFVarTys b <=> CL_Expr_ErasedEq a b
Proof
  Induct_on `a` >> Cases_on `b` >>
  fs [CL_Expr_eraseFVarTys_def, CL_Expr_replaceFVars_def, CL_Option_getD_def,
      CL_Expr_ErasedEq_def]
QED

(* Lean: ConLeche.Expr.replaceFVars_abstract1_instantiate1  Verify_Inductives_NestCallSyn.lean:41 *)
Theorem CL_Expr_replaceFVars_abstract1_instantiate1:
  !(f:num -> CL_Expr option) (v:num).
    f v = NONE ==>
    (!(i:num) (y:CL_Expr). f i = SOME y ==> CL_Expr_looseBVarsBounded 0 y) ==>
    (!(x:CL_Expr) (TT:CL_Expr) (k:num).
       CL_Expr_looseBVarsBounded k TT ==>
       CL_Expr_instantiate1 (CL_Expr_replaceFVars f (CL_Expr_abstract1 TT v k)) x k =
         CL_Expr_replaceFVars (\(i:num). if i = v then SOME x else f i) TT)
Proof
  rpt gen_tac >> rpt disch_tac >> gen_tac >> Induct_on `TT` >>
  rw [CL_Expr_abstract1_def, CL_Expr_replaceFVars_def, CL_Expr_instantiate1_def,
      CL_Expr_looseBVarsBounded_def] >>
  Cases_on `f n` >> simp [CL_Option_getD_def, CL_Expr_instantiate1_def] >>
  irule CL_Expr_instantiate1_eq_self >>
  metis_tac [CL_Expr_looseBVarsBounded_mono, ZERO_LESS_EQ]
QED

(* Lean: ConLeche.closeTelescope_wscoped  Verify_Inductives_NestCallSyn.lean:94 *)
Theorem CL_closeTelescope_wscoped:
  !(nds:CL_Expr list) (i:num) (body:CL_Expr).
    (!(k:num) (nd:CL_Expr). oEL k nds = SOME nd ==> CL_Expr_WScoped (i + k) nd) ==>
    CL_Expr_WScoped (i + LENGTH nds) body ==>
    CL_Expr_WScoped i (CL_closeTelescope nds i body)
Proof
  Induct_on `nds` >> simp [CL_closeTelescope_def, CL_Expr_WScoped_def] >>
  rpt strip_tac
  >- (first_x_assum (qspecl_then [`0`,`h`] mp_tac) >> simp [oEL_def]) >>
  irule CL_WScoped_abstract1 >>
  qpat_x_assum `!j b. _ ==> _ ==> CL_Expr_WScoped j (CL_closeTelescope nds j b)`
    (qspecl_then [`i + 1`,`body`] mp_tac) >> impl_tac
  >- (rpt strip_tac >>
      qpat_x_assum `!k nd. _ ==> _` (qspecl_then [`SUC k`,`nd`] mp_tac) >>
      simp [oEL_def, ADD1, AC ADD_ASSOC ADD_COMM]) >>
  fs [ADD1, AC ADD_ASSOC ADD_COMM]
QED

(* Lean: ConLeche.closeTelescope_bounded  Verify_Inductives_NestCallSyn.lean:114 *)
Theorem CL_closeTelescope_bounded:
  !(nds:CL_Expr list) (hi:num) (cur:CL_Expr).
    (!(nd:CL_Expr). MEM nd nds ==> CL_Expr_looseBVarsBounded 0 nd) ==>
    CL_Expr_looseBVarsBounded 0 cur ==>
    CL_Expr_looseBVarsBounded 0 (CL_closeTelescope nds hi cur)
Proof
  Induct_on `nds` >> simp [CL_closeTelescope_def, CL_Expr_looseBVarsBounded_def] >>
  rpt strip_tac >> fs [] >>
  qspecl_then [`hi`, `CL_closeTelescope nds (hi + 1) cur`, `0`]
    mp_tac CL_looseBVarsBounded_abstract1 >> simp []
QED

(* Lean: ConLeche.extendF  Verify_Inductives_NestCallSyn.lean:126 *)
Definition CL_extendF_def:
  (CL_extendF : (num -> CL_Expr option) -> num -> CL_Expr list -> num -> CL_Expr option)
    (f:num -> CL_Expr option)
    (hi:num)
    (xs:CL_Expr list)
    (i:num) =
    if hi <= i /\ i < hi + LENGTH xs then oEL (i - hi) xs else f i
End

(* Lean: ConLeche.targetPiDomsWith_length  Verify_Inductives_NestCallSyn.lean:132 *)
Theorem CL_targetPiDomsWith_length:
  !(xs:CL_Expr list) (e:CL_Expr) (doms:CL_Expr list).
    CL_targetPiDomsWith xs e = SOME doms ==> LENGTH doms = LENGTH xs
Proof
  Induct_on `xs` >> simp [CL_targetPiDomsWith_def] >>
  gen_tac >> Cases_on `e` >> simp [CL_targetPiDomsWith_def] >>
  rpt strip_tac >> fs [] >> metis_tac []
QED

Theorem CL_NestCallSyn_extendF_nil[local]:
  !f hi. CL_extendF f hi [] = f
Proof
  simp [FUN_EQ_THM, CL_extendF_def] >> intLib.ARITH_TAC
QED


Theorem CL_NestCallSyn_extendF_cons[local]:
  !f hi x ys. CL_extendF f hi (x::ys) =
    CL_extendF (\i. if i = hi then SOME x else f i) (hi + 1) ys
Proof
  rpt gen_tac >> simp [FUN_EQ_THM, CL_extendF_def] >> qx_gen_tac `i` >>
  Cases_on `i = hi`
  >- (`hi < hi + SUC (LENGTH ys) /\ ~(hi + 1 <= hi)` by intLib.ARITH_TAC >>
      fs [oEL_def]) >>
  `((hi <= i /\ i < hi + SUC (LENGTH ys)) <=>
    (hi + 1 <= i /\ i < hi + 1 + LENGTH ys))` by intLib.ARITH_TAC >>
  simp [] >> IF_CASES_TAC >> simp [] >>
  `i - hi <> 0 /\ i - hi - 1 = i - (hi + 1)` by intLib.ARITH_TAC >>
  simp [oEL_def]
QED

(* Lean: ConLeche.targetPiDomsWith_close  Verify_Inductives_NestCallSyn.lean:143 *)
Theorem CL_targetPiDomsWith_close:
  !(nds:CL_Expr list) (hi:num) (cur:CL_Expr) (f:num -> CL_Expr option) (fvs:CL_Expr list) (doms:CL_Expr list).
    (!(i:num). hi <= i ==> f i = NONE) ==>
    (!(i:num) (y:CL_Expr). f i = SOME y ==> CL_Expr_looseBVarsBounded 0 y) ==>
    (!(x:CL_Expr). MEM x fvs ==> CL_Expr_looseBVarsBounded 0 x) ==>
    (!(nd:CL_Expr). MEM nd nds ==> CL_Expr_looseBVarsBounded 0 nd) ==>
    CL_Expr_looseBVarsBounded 0 cur ==>
    LENGTH fvs <= LENGTH nds ==>
    CL_targetPiDomsWith fvs (CL_Expr_replaceFVars f (CL_closeTelescope nds hi cur)) = SOME doms ==>
    (!(l:num) (d:CL_Expr).
       oEL l doms = SOME d ==>
       (?(nd:CL_Expr). oEL l nds = SOME nd /\ d = CL_Expr_replaceFVars (CL_extendF f hi (TAKE l fvs)) nd))
Proof
  Induct_on `nds` >> rpt gen_tac >> Cases_on `fvs`
  >| [rw [CL_targetPiDomsWith_def] >> fs [oEL_def], simp [],
      rw [CL_targetPiDomsWith_def] >> fs [oEL_def], ALL_TAC] >>
  simp [] >>
  rename1 `CL_closeTelescope (nd::rest) hi cur` >>
  rename1 `CL_targetPiDomsWith (x::xs) _ = SOME doms` >>
  rpt disch_tac >>
  `CL_Expr_looseBVarsBounded 0 (CL_closeTelescope rest (hi + 1) cur)` by
    (irule CL_closeTelescope_bounded >> fs [] >> metis_tac []) >>
  `CL_Expr_instantiate1
    (CL_Expr_replaceFVars f (CL_Expr_abstract1 (CL_closeTelescope rest (hi + 1) cur) hi 0)) x 0 =
    CL_Expr_replaceFVars (\i. if i = hi then SOME x else f i)
      (CL_closeTelescope rest (hi + 1) cur)` by
    (qspecl_then [`f`,`hi`] mp_tac CL_Expr_replaceFVars_abstract1_instantiate1 >>
     impl_tac >- (first_x_assum irule >> simp []) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspecl_then [`x`, `CL_closeTelescope rest (hi + 1) cur`, `0`] mp_tac) >> simp []) >>
  gvs [CL_closeTelescope_def, CL_Expr_replaceFVars_def, CL_targetPiDomsWith_def] >>
  rename1 `CL_targetPiDomsWith xs _ = SOME ds` >>
  Cases_on `l`
  >- (simp [oEL_def, TAKE_def, CL_NestCallSyn_extendF_nil] >> rpt strip_tac >> gvs []) >>
  simp [oEL_def, TAKE_def, CL_NestCallSyn_extendF_cons] >>
  qpat_x_assum `!hi cur f fvs doms. _` (qspecl_then
    [`hi + 1`, `cur`, `\i. if i = hi then SOME x else f i`, `xs`, `ds`] mp_tac) >>
  impl_tac >- (rpt strip_tac >> `i <> hi /\ hi <= i` by intLib.ARITH_TAC >> simp []) >>
  impl_tac >- (rw [] >> fs [] >> metis_tac []) >>
  impl_tac >- (rpt strip_tac >> metis_tac []) >>
  simp []
QED

(* Lean: ConLeche.Expr.replaceFVars_erasedEq_substFvars  Verify_Inductives_NestCallSyn.lean:214 *)
Theorem CL_Expr_replaceFVars_erasedEq_substFvars:
  !(g:num -> CL_Expr option) (b:num) (D:num) (s:num -> CL_Expr).
    (!(v:num). v < b ==> (!(ty:CL_Expr). CL_Expr_ErasedEq (CL_Option_getD (g v) (CL_Expr_fvar v ty)) (s v))) ==>
    (!(X:CL_Expr).
       CL_Expr_fvarsBelow b X ==> CL_Expr_ErasedEq (CL_Expr_replaceFVars g X) (CL_Expr_substFvars b D s X))
Proof
  rpt gen_tac >> disch_tac >> Induct_on `X` >>
  rw [CL_Expr_replaceFVars_def, CL_Expr_substFvars_def, CL_Expr_fvarsBelow_def,
      CL_Expr_ErasedEq_def]
QED
