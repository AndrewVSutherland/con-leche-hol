Theory CL3_Model_Inductives_BlockRuleRun_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Verify_Shift CLT_Kernel_CoreDefs CL_Verify_Denote_IndFrame_1 CL_Verify_Denote_IndFrame_2 CLT_Kernel_Name
  CLT_Kernel_ExprOps CL_Kernel_ExprOps_1 CLT_Kernel_Env CL3_Model_Inductives_BlockRecRule_1
  CL3_Model_Inductives_BlockRecOpenerRead_1 CL3_Verify_Denote_ConstsBound_1 CL3_Verify_Denote_ConstsBound_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.fvarList_nil  Model_Inductives_BlockRuleRun.lean:36 *)
Theorem CL_Model_fvarList_nil:
  CL_Model_FvarList 0 []
Proof
  simp [CL_Model_FvarList_def]
QED

(* Lean: ConLeche.Model.fvarList_of_open  Model_Inductives_BlockRuleRun.lean:41 *)
Theorem CL_Model_fvarList_of_open:
  !(E:num) (n:num) (L:CL_Expr list) (e:CL_Expr) (fvs:CL_Expr list) (oo:CL_Expr).
    CL_Model_FvarList E L ==>
    CL_openPisAtFvars n e E = SOME (fvs, oo) ==>
    CL_Expr_WScoped E e ==>
    CL_Model_FvarList (E + n) (REVERSE fvs ++ L)
Proof
  rpt strip_tac >>
  `LENGTH fvs = n` by (drule CL_Verify_openPisAtFvars_length >> simp []) >>
  `!j x. oEL j fvs = SOME x ==> ?ty. x = CL_Expr_fvar (E + j) ty` by
    (drule CL_openPisAtFvars_index >> simp []) >>
  `!j x. oEL j fvs = SOME x ==>
       CL_Expr_WScoped (E + j) (CL_Expr_fvarTypeD x)` by
    (drule CL_openPisAtFvars_typeWScoped >> simp []) >>
  `CL_Model_FvarList (E + n) (REVERSE (TAKE n fvs) ++ L)` by
    (irule CL_Model_FvarList_openerExtend >> simp []) >>
  `TAKE n fvs = fvs` by (simp [TAKE_LENGTH_ID_rwt2] >> decide_tac) >>
  pop_assum (fn th => fs [th])
QED

(* Lean: ConLeche.Model.constsBound_instPisAt  Model_Inductives_BlockRuleRun.lean:63 *)
Theorem CL_Model_constsBound_instPisAt:
  !(env:CL_Env) (sp:CL_Expr list) (e:CL_Expr) (ds:CL_Expr list) (r:CL_Expr).
    CL_Expr_instPisAt sp e = SOME (ds, r) ==>
    CL_Verify_ConstsBound env e ==>
    (!(a:CL_Expr). MEM a sp ==> CL_Verify_ConstsBound env a) ==>
    CL_Verify_ConstsBound env r
Proof
  gen_tac >> Induct_on `sp`
  >- (simp [CL_Expr_instPisAt_def] >> rpt strip_tac >> gvs []) >>
  gen_tac >> Cases_on `e` >> simp [CL_Expr_instPisAt_def] >>
  rename1 `CL_Expr_instPisAt sp (CL_Expr_instantiate1 body a 0)` >>
  Cases_on `CL_Expr_instPisAt sp (CL_Expr_instantiate1 body a 0)` >> simp [] >>
  PairCases_on `x` >> simp [] >> rpt strip_tac >>
  gvs [CL_Verify_constsBound_forallE] >>
  `CL_Verify_ConstsBound env a` by metis_tac [] >>
  `CL_Verify_ConstsBound env (CL_Expr_instantiate1 body a 0)` by
    (irule CL_Verify_ConstsBound_instantiate1 >> simp []) >>
  qpat_x_assum `!e ds r. CL_Expr_instPisAt sp e = SOME (ds,r) ==> _`
    (drule_then irule) >> simp [] >> metis_tac []
QED
