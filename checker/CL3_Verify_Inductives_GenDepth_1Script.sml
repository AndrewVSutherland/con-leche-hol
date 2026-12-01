Theory CL3_Verify_Inductives_GenDepth_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CLT3_Kernel_ExprOps
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CL_Verify_Shift_1 CLT_Kernel_CoreDefs CLT_Kernel_Name CLT_Kernel_ExprOps CLT3_Kernel_Inductives_GenRec
  CLT3_Kernel_Inductives_RecCheck CL3_Kernel_Inductives_RecCheck_1 CL3_Verify_Shift_1 CL3_Verify_Shift_2
  CL3_Kernel_Inductives_Positivity_1 CL3_Kernel_Inductives_GenRec_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.shiftFrom_getD  Verify_Inductives_GenDepth.lean:40 *)
Theorem CL_shiftFrom_getD:
  !(p:num) (l:CL_Expr list) (i:num).
    CL_List_getD (MAP (CL_Expr_shiftFrom p) l) i CL_instInhabitedExpr =
      CL_Expr_shiftFrom p (CL_List_getD l i CL_instInhabitedExpr)
Proof
  simp [CL_List_getD_def, oEL_THM] >> rpt gen_tac >> IF_CASES_TAC >>
  simp [EL_MAP, CL_Option_getD_def, CL_instInhabitedExpr_def,
        CL_Expr_shiftFrom_def]
QED

(* Lean: ConLeche.openPisAtFvars_shiftFrom  Verify_Inductives_GenDepth.lean:45 *)
Theorem CL_openPisAtFvars_shiftFrom:
  !(p:num) (n:num) (e:CL_Expr) (d:num) (fvs:CL_Expr list) (oo:CL_Expr).
    p <= d ==>
    CL_openPisAtFvars n e d = SOME (fvs, oo) ==>
    CL_openPisAtFvars n (CL_Expr_shiftFrom p e) (d + 1) =
      SOME (MAP (CL_Expr_shiftFrom p) fvs, CL_Expr_shiftFrom p oo)
Proof
  gen_tac >> Induct_on `n` >- simp [CL_openPisAtFvars_def] >>
  Cases_on `e` >>
  simp [CL_openPisAtFvars_def, CL_Expr_shiftFrom_def] >>
  TRY (IF_CASES_TAC >> simp [CL_openPisAtFvars_def] >> NO_TAC) >>
  rpt gen_tac >> strip_tac >> simp [AllCaseEqs()] >> strip_tac >>
  `p <= d + 1` by decide_tac >>
  gvs [CL_Expr_shiftFrom_def] >>
  qmatch_asmsub_rename_tac `CL_Expr_instantiate1 body (CL_Expr_fvar d dom) 0` >>
  first_x_assum (qspecl_then
    [`CL_Expr_instantiate1 body (CL_Expr_fvar d dom) 0`, `d + 1`, `fvs'`, `oo`]
    mp_tac) >>
  simp [CL_Expr_shiftFrom_instantiate1]
QED

(* Lean: ConLeche.targetPiDomsWith_shiftFrom  Verify_Inductives_GenDepth.lean:72 *)
Theorem CL_targetPiDomsWith_shiftFrom:
  !(p:num) (fvs:CL_Expr list) (TT:CL_Expr) (ws:CL_Expr list).
    CL_targetPiDomsWith fvs TT = SOME ws ==>
    CL_targetPiDomsWith (MAP (CL_Expr_shiftFrom p) fvs) (CL_Expr_shiftFrom p TT) =
      SOME (MAP (CL_Expr_shiftFrom p) ws)
Proof
  gen_tac >> Induct_on `fvs` >- simp [CL_targetPiDomsWith_def] >>
  Cases_on `TT` >>
  simp [CL_targetPiDomsWith_def, CL_Expr_shiftFrom_def] >>
  TRY (IF_CASES_TAC >> simp [CL_targetPiDomsWith_def] >> NO_TAC) >>
  rpt gen_tac >> simp [AllCaseEqs()] >> strip_tac >>
  first_x_assum (drule_then mp_tac) >>
  simp [CL_Expr_shiftFrom_instantiate1_gen]
QED

(* Lean: ConLeche.closeTelescope_shiftFrom  Verify_Inductives_GenDepth.lean:91 *)
Theorem CL_closeTelescope_shiftFrom:
  !(p:num) (bs:CL_Expr list) (d:num) (body:CL_Expr).
    p <= d ==>
    CL_Expr_shiftFrom p (CL_closeTelescope bs d body) =
      CL_closeTelescope (MAP (CL_Expr_shiftFrom p) bs) (d + 1) (CL_Expr_shiftFrom p body)
Proof
  gen_tac >> Induct_on `bs` >- simp [CL_closeTelescope_def] >>
  rpt strip_tac >> `p <= d + 1` by decide_tac >>
  simp [CL_closeTelescope_def, CL_Expr_shiftFrom_def,
        CL_Expr_shiftFrom_abstract1]
QED

(* Lean: ConLeche.shiftFrom_fvar_ge  Verify_Inductives_GenDepth.lean:101 *)
Theorem CL_ConLeche__shiftFrom_fvar_ge:
  !(p:num) (d:num).
    p <= d ==>
    (!(ty:CL_Expr). CL_Expr_shiftFrom p (CL_Expr_fvar d ty) = CL_Expr_fvar (d + 1) (CL_Expr_shiftFrom p ty))
Proof
  simp [CL_Expr_shiftFrom_def]
QED

(* Lean: ConLeche.shiftFrom_fvar_lt  Verify_Inductives_GenDepth.lean:107 *)
Theorem CL_shiftFrom_fvar_lt:
  !(p:num) (i:num). i < p ==> (!(ty:CL_Expr). CL_Expr_shiftFrom p (CL_Expr_fvar i ty) = CL_Expr_fvar i ty)
Proof
  simp [CL_Expr_shiftFrom_def, NOT_LESS_EQUAL]
QED

(* Lean: ConLeche.ClassGen.ihParts_shiftFrom  Verify_Inductives_GenDepth.lean:114 *)
Theorem CL_ClassGen_ihParts_shiftFrom:
  !(g:CL_ClassGen) (p:num) (t:num) (tele:num) (d:num) (w:CL_Expr) (xs:CL_Expr list) (idx:CL_Expr list).
    p <= d ==>
    CL_ClassGen_ihParts g t tele w d = SOME (xs, idx) ==>
    CL_ClassGen_ihParts g t tele (CL_Expr_shiftFrom p w) (d + 1) =
      SOME (MAP (CL_Expr_shiftFrom p) xs, MAP (CL_Expr_shiftFrom p) idx)
Proof
  rpt gen_tac >> strip_tac >> simp [CL_ClassGen_ihParts_def] >>
  Cases_on `CL_openPisAtFvars tele w d` >> simp [] >>
  PairCases_on `x` >> simp [] >>
  `CL_openPisAtFvars tele (CL_Expr_shiftFrom p w) (d + 1) =
     SOME (MAP (CL_Expr_shiftFrom p) x0, CL_Expr_shiftFrom p x1)` by
    (irule CL_openPisAtFvars_shiftFrom >> simp []) >>
  rw [CL_Expr_getAppArgs_shiftFrom] >> simp [MAP_DROP]
QED

(* Lean: ConLeche.ClassGen.binder_shiftFrom  Verify_Inductives_GenDepth.lean:126 *)
Theorem CL_ClassGen_binder_shiftFrom:
  !(g:CL_ClassGen) (p:num) (x:CL_Expr).
    (!(i:num) (ty:CL_Expr). x = CL_Expr_fvar i ty ==> p <= i) ==>
    CL_ClassGen_binder g (CL_Expr_shiftFrom p x) = CL_Expr_shiftFrom p (CL_ClassGen_binder g x)
Proof
  rpt gen_tac >> Cases_on `x` >>
  simp [CL_ClassGen_binder_def, CL_Expr_fvarTypeD_def, CL_Expr_shiftFrom_def] >>
  IF_CASES_TAC >> gvs [CL_Expr_fvarTypeD_def]
QED

(* Lean: ConLeche.option_mapM_rel  Verify_Inductives_GenDepth.lean:141 *)
Theorem CL_option_mapM_rel:
  !(l:'alpha list) (f:'alpha -> 'beta option) (f':'alpha -> 'gamma option) (tau:'beta -> 'gamma) (r:'beta list).
    CL_List_mapM_opt f l = SOME r ==>
    (!(a:'alpha). MEM a l ==> (!(b:'beta). f a = SOME b ==> f' a = SOME (tau b))) ==>
    CL_List_mapM_opt f' l = SOME (MAP tau r)
Proof
  Induct_on `l` >- simp [CL_List_mapM_opt_def] >>
  rpt gen_tac >> rename1 `MEM _ (a::l)` >>
  Cases_on `f a` >> simp [CL_List_mapM_opt_def] >>
  Cases_on `CL_List_mapM_opt f l` >> simp [] >> rw [] >>
  qmatch_asmsub_rename_tac `f a = SOME b` >>
  qmatch_asmsub_rename_tac `CL_List_mapM_opt f l = SOME bs` >>
  `f' a = SOME (tau b)` by metis_tac [] >>
  `CL_List_mapM_opt f' l = SOME (MAP tau bs)` by
    (first_x_assum (qspecl_then [`f`, `f'`, `tau`, `bs`] mp_tac) >>
     simp [] >> metis_tac []) >>
  simp []
QED
