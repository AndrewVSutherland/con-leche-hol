Theory CL3_Model_Inductives_BlockHoleRead_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Prelude CLT3_Prelude
  CL_Verify_Subst_1 CLT_Kernel_Name CL_Verify_Shift_1 CLT_Kernel_ExprOps CLT3_Kernel_Inductives_Positivity
  CLT_Kernel_CoreDefs CL_Kernel_Name_1 CL_Verify_InferLemmas_1 CL3_Kernel_Inductives_Positivity_1
  CL3_Verify_Inductives_DirectGen_1 CL3_Verify_Inductives_DirectGen_2 CL3_Verify_Inductives_ReplaceApps_1
  CL3_Verify_Inductives_ReplaceApps_2 CL3_Verify_Inductives_ReplaceApps_3 CL3_Verify_Inductives_ReplaceApps_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.Expr.ErasedEqL  Model_Inductives_BlockHoleRead.lean:44 *)
Definition CL_Model_Expr_ErasedEqL_def:
  ((CL_Model_Expr_ErasedEqL : CL_Expr list -> CL_Expr list -> bool) [] [] <=> T) /\
  ((CL_Model_Expr_ErasedEqL : CL_Expr list -> CL_Expr list -> bool) ((a:CL_Expr) :: (ass:CL_Expr list))
     ((b:CL_Expr) :: (bs:CL_Expr list)) <=>
     CL_Expr_ErasedEq a b /\ CL_Model_Expr_ErasedEqL ass bs) /\
  ((CL_Model_Expr_ErasedEqL : CL_Expr list -> CL_Expr list -> bool) _ _ <=> F)
End

(* Lean: ConLeche.Model.erasedEqL_of_getElem  Model_Inductives_BlockHoleRead.lean:50 *)
Theorem CL_Model_erasedEqL_of_getElem:
  !(ass:CL_Expr list) (bs:CL_Expr list).
    LENGTH ass = LENGTH bs ==>
    (!(q:num) (a:CL_Expr) (b:CL_Expr). oEL q ass = SOME a ==> oEL q bs = SOME b ==> CL_Expr_ErasedEq a b) ==>
    CL_Model_Expr_ErasedEqL ass bs
Proof
  Induct_on `ass` >> Cases_on `bs` >>
  simp [CL_Model_Expr_ErasedEqL_def] >> rpt strip_tac
  >- (rename1 `CL_Expr_ErasedEq x y` >>
      qpat_x_assum `!q a b. oEL q (_::_) = _ ==> _`
        (qspecl_then [`0`,`x`,`y`] mp_tac) >> simp [oEL_def]) >>
  qpat_x_assum `!bs. _` irule >> simp [] >> rpt strip_tac >>
  qpat_x_assum `!q a b. oEL q (_::_) = _ ==> _`
    (qspecl_then [`SUC q`,`a`,`b`] mp_tac) >> simp [oEL_def]
QED

(* Lean: ConLeche.Model.erasedEqL_of_fvarIdx  Model_Inductives_BlockHoleRead.lean:61 *)
Theorem CL_Model_erasedEqL_of_fvarIdx:
  !(ass:CL_Expr list) (bs:CL_Expr list) (oo:num).
    (!(i:num) (x:CL_Expr). oEL i ass = SOME x ==> (?(ty:CL_Expr). x = CL_Expr_fvar (oo + i) ty)) ==>
    (!(i:num) (x:CL_Expr). oEL i bs = SOME x ==> (?(ty:CL_Expr). x = CL_Expr_fvar (oo + i) ty)) ==>
    LENGTH ass = LENGTH bs ==>
    CL_Model_Expr_ErasedEqL ass bs
Proof
  rpt strip_tac >> irule CL_Model_erasedEqL_of_getElem >> simp [] >>
  rpt strip_tac >>
  `?ty. a = CL_Expr_fvar (oo + q) ty` by metis_tac [] >>
  `?ty. b = CL_Expr_fvar (oo + q) ty` by metis_tac [] >>
  simp [CL_Expr_ErasedEq_def]
QED

(* Lean: ConLeche.Model.replaceFVars_erasedEq_idx  Model_Inductives_BlockHoleRead.lean:81 *)
Theorem CL_Model_replaceFVars_erasedEq_idx:
  !(g:num -> CL_Expr option).
    (!(i:num) (a:CL_Expr). g i = SOME a ==> (?(ty:CL_Expr). a = CL_Expr_fvar i ty)) ==>
    (!(e:CL_Expr). CL_Expr_ErasedEq (CL_Expr_replaceFVars g e) e)
Proof
  gen_tac >> strip_tac >> Induct >>
  simp [CL_Expr_replaceFVars_def, CL_Expr_ErasedEq_def] >>
  rpt gen_tac >> rename1 `CL_Option_getD (g i) _` >>
  Cases_on `g i` >> simp [CL_Option_getD_def, CL_Expr_ErasedEq_def] >>
  `?ty. x = CL_Expr_fvar i ty` by metis_tac [] >> simp [CL_Expr_ErasedEq_def]
QED

(* Lean: ConLeche.Model.Expr.shiftFromN_forallE  Model_Inductives_BlockHoleRead.lean:107 *)
Theorem CL_Model_Expr_shiftFromN_forallE:
  !(p:num) (n:num) (a:CL_Expr) (b:CL_Expr).
    CL_Expr_shiftFromN p n (CL_Expr_forallE a b) =
      CL_Expr_forallE (CL_Expr_shiftFromN p n a) (CL_Expr_shiftFromN p n b)
Proof
  gen_tac >> Induct >> simp [CL_Expr_shiftFromN_def, CL_Expr_shiftFrom_def]
QED

(* Lean: ConLeche.Model.Expr.shiftFromN_app  Model_Inductives_BlockHoleRead.lean:116 *)
Theorem CL_Model_Expr_shiftFromN_app:
  !(p:num) (n:num) (a:CL_Expr) (b:CL_Expr).
    CL_Expr_shiftFromN p n (CL_Expr_app a b) =
      CL_Expr_app (CL_Expr_shiftFromN p n a) (CL_Expr_shiftFromN p n b)
Proof
  gen_tac >> Induct >> simp [CL_Expr_shiftFromN_def, CL_Expr_shiftFrom_def]
QED

(* Lean: ConLeche.Model.Expr.shiftFromN_mkAppN  Model_Inductives_BlockHoleRead.lean:124 *)
Theorem CL_Model_Expr_shiftFromN_mkAppN:
  !(p:num) (n:num) (ass:CL_Expr list) (f:CL_Expr).
    CL_Expr_shiftFromN p n (CL_Expr_mkAppN f ass) =
      CL_Expr_mkAppN (CL_Expr_shiftFromN p n f) (MAP (CL_Expr_shiftFromN p n) ass)
Proof
  ntac 2 gen_tac >> Induct_on `ass` >>
  simp [CL_Expr_mkAppN_def, CL_Model_Expr_shiftFromN_app]
QED

(* Lean: ConLeche.Model.Expr.shiftFromN_const  Model_Inductives_BlockHoleRead.lean:134 *)
Theorem CL_Model_Expr_shiftFromN_const:
  !(p:num) (n:num) (c:CL_Name) (us:CL_Level list).
    CL_Expr_shiftFromN p n (CL_Expr_const c us) = CL_Expr_const c us
Proof
  gen_tac >> Induct >> simp [CL_Expr_shiftFromN_def, CL_Expr_shiftFrom_def]
QED

(* Lean: ConLeche.Model.Expr.shiftFromN_instantiate1  Model_Inductives_BlockHoleRead.lean:141 *)
Theorem CL_Model_Expr_shiftFromN_instantiate1:
  !(p:num) (d:num).
    p <= d ==>
    (!(ty:CL_Expr) (n:num) (e:CL_Expr) (k:num).
       CL_Expr_shiftFromN p n (CL_Expr_instantiate1 e (CL_Expr_fvar d ty) k) =
         CL_Expr_instantiate1 (CL_Expr_shiftFromN p n e) (CL_Expr_fvar (d + n) (CL_Expr_shiftFromN p n ty))
           k)
Proof
  rpt gen_tac >> strip_tac >> gen_tac >> Induct
  >- simp [CL_Expr_shiftFromN_def] >>
  rpt gen_tac >> REWRITE_TAC [CL_Expr_shiftFromN_def] >>
  qpat_x_assum `!e k. _` (qspecl_then [`e`,`k`] SUBST1_TAC) >>
  `p <= d + n` by (irule LESS_EQ_TRANS >> qexists_tac `d` >> simp [LESS_EQ_ADD]) >>
  ASM_SIMP_TAC bool_ss [CL_Expr_shiftFrom_instantiate1, GSYM ADD1, ADD_CLAUSES]
QED

(* Lean: ConLeche.Model.holeAbs  Model_Inductives_BlockHoleRead.lean:154 *)
Definition CL_Model_holeAbs_def:
  (CL_Model_holeAbs : CL_NestCtx -> CL_Expr -> CL_Expr) (ctx:CL_NestCtx) (e:CL_Expr) =
    CL_Expr_replaceApps (CL_nestCanonSub ctx.names (MAP CL_Level_param ctx.lps) ctx.nP) 0 ctx.nP
      (CL_Expr_shiftFromN ctx.nP (LENGTH ctx.names) e)
End

(* Lean: ConLeche.Model.nestCanonSub_closed  Model_Inductives_BlockHoleRead.lean:161 *)
Theorem CL_Model_nestCanonSub_closed:
  !(names:CL_Name list) (us:CL_Level list) (n:num) (c:CL_Name) (v:CL_Level list) (h:CL_Expr).
    CL_nestCanonSub names us n c v = SOME h ==> CL_Expr_looseBVarsBounded 0 h
Proof
  rpt gen_tac >> Cases_on `v = us` >> simp [CL_nestCanonSub_def] >>
  Cases_on `CL_List_findIdxQ (\x. x = c) names` >>
  simp [CL_Expr_looseBVarsBounded_def]
QED

(* Lean: ConLeche.Model.holeAbs_instantiate1  Model_Inductives_BlockHoleRead.lean:167 *)
Theorem CL_Model_holeAbs_instantiate1:
  !(ctx:CL_NestCtx) (j:num) (ty:CL_Expr) (e:CL_Expr) (k:num).
    CL_Model_holeAbs ctx (CL_Expr_instantiate1 e (CL_Expr_fvar (ctx.nP + j) ty) k) =
      CL_Expr_instantiate1 (CL_Model_holeAbs ctx e)
        (CL_Expr_fvar (ctx.nP + j + LENGTH ctx.names) (CL_Expr_shiftFromN ctx.nP (LENGTH ctx.names) ty))
        k
Proof
  rpt gen_tac >>
  `ctx.nP <= ctx.nP + j` by simp [LESS_EQ_ADD] >>
  simp [CL_Model_holeAbs_def, CL_Model_Expr_shiftFromN_instantiate1] >>
  irule CL_Expr_replaceApps_instantiate1_fvar >>
  simp [DECIDE ``!a b c:num. ~(a + b + c < a)``] >>
  metis_tac [CL_Model_nestCanonSub_closed]
QED

(* Lean: ConLeche.Model.holeAbs_forallE  Model_Inductives_BlockHoleRead.lean:179 *)
Theorem CL_Model_holeAbs_forallE:
  !(ctx:CL_NestCtx) (ty:CL_Expr) (body:CL_Expr).
    CL_Model_holeAbs ctx (CL_Expr_forallE ty body) =
      CL_Expr_forallE (CL_Model_holeAbs ctx ty) (CL_Model_holeAbs ctx body)
Proof
  simp [CL_Model_holeAbs_def, CL_Model_Expr_shiftFromN_forallE,
        CL_Expr_replaceApps_def]
QED

(* Lean: ConLeche.Model.openPisAtFvars_holeAbs  Model_Inductives_BlockHoleRead.lean:187 *)
Theorem CL_Model_openPisAtFvars_holeAbs:
  !(ctx:CL_NestCtx) (n:num) (e:CL_Expr) (j:num) (xs:CL_Expr list) (rest:CL_Expr) (e':CL_Expr).
    CL_openPisAtFvars n e (ctx.nP + j) = SOME (xs, rest) ==>
    CL_Expr_ErasedEq e' (CL_Model_holeAbs ctx e) ==>
    (?(xs':CL_Expr list) (rest':CL_Expr).
       CL_openPisAtFvars n e' (ctx.nP + LENGTH ctx.names + j) = SOME (xs', rest') /\
       CL_Expr_ErasedEq rest' (CL_Model_holeAbs ctx rest))
Proof
  gen_tac >> Induct_on `n` >- simp [CL_openPisAtFvars_def] >>
  Cases_on `e` >> simp [CL_openPisAtFvars_def, LET_THM, AllCaseEqs()] >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `_ = (_,_)` SUBST_ALL_TAC >>
  rename1 `CL_openPisAtFvars n
    (CL_Expr_instantiate1 body (CL_Expr_fvar _ dom) 0) _ =
    SOME (concrete, residual)` >>
  simp [CL_Model_holeAbs_forallE] >> Cases_on `e'` >>
  simp [CL_Expr_ErasedEq_def, CL_openPisAtFvars_def, LET_THM] >>
  rename1 `CL_Expr_ErasedEq body' (CL_Model_holeAbs ctx body)` >>
  rename1 `CL_Expr_ErasedEq dom' (CL_Model_holeAbs ctx dom)` >>
  strip_tac >>
  `CL_Expr_ErasedEq
    (CL_Expr_instantiate1 body' (CL_Expr_fvar (ctx.nP + LENGTH ctx.names + j) dom') 0)
    (CL_Model_holeAbs ctx
      (CL_Expr_instantiate1 body (CL_Expr_fvar (ctx.nP + j) dom) 0))` by
    (PURE_REWRITE_TAC [CL_Model_holeAbs_instantiate1] >>
     irule CL_Expr_ErasedEq_instantiate1 >> simp [CL_Expr_ErasedEq_def]) >>
  qpat_x_assum `!e j xs rest ee. _` (qspecl_then
    [`CL_Expr_instantiate1 body (CL_Expr_fvar (ctx.nP + j) dom) 0`,
     `j + 1`, `concrete`, `residual`,
     `CL_Expr_instantiate1 body' (CL_Expr_fvar (ctx.nP + LENGTH ctx.names + j) dom') 0`]
    mp_tac) >>
  simp [] >>
  disch_then (qx_choose_then `opened` (qx_choose_then `result` strip_assume_tac)) >>
  qexistsl_tac [`CL_Expr_fvar (ctx.nP + LENGTH ctx.names + j) dom' :: opened`, `result`] >>
  simp []
QED

(* Lean: ConLeche.Model.findIdx?_beq_of_nodup  Model_Inductives_BlockHoleRead.lean:230 *)
Theorem CL_Model_findIdxQ_beq_of_nodup:
  !(names:CL_Name list).
    ALL_DISTINCT names ==>
    (!(t:num).
       t < LENGTH names ==>
       CL_List_findIdxQ (\(x:CL_Name). x = CL_List_getD names t CL_Name_anonymous) names = SOME t)
Proof
  `!names t i. ALL_DISTINCT names /\ t < LENGTH names ==>
      CL_List_findIdxQ_go (\x:CL_Name. x = EL t names) names i = SOME (i + t)` by
    (Induct_on `names` >> Cases_on `t` >> simp [CL_List_findIdxQ_go_def, EL] >>
     rpt strip_tac >> `h <> EL n names` by metis_tac [EL_MEM] >>
     simp [ADD1]) >>
  rpt strip_tac >>
  simp [CL_List_getD_def, CL_List_findIdxQ_def, oEL_THM, CL_Option_getD_def]
QED

Theorem blockHoleRead_mkAppN_snoc:
  !args f y. CL_Expr_mkAppN f (SNOC y args) =
             CL_Expr_app (CL_Expr_mkAppN f args) y
Proof
  Induct >> simp [SNOC, CL_Expr_mkAppN_def]
QED

(* Lean: ConLeche.Model.phApp?_mkAppN_params  Model_Inductives_BlockHoleRead.lean:240 *)
Theorem CL_Model_phAppQ_mkAppN_params:
  !(b:num) (c:CL_Name) (v:CL_Level list) (n:num) (args:CL_Expr list).
    LENGTH args = n ==>
    (!(p:num) (x:CL_Expr). oEL p args = SOME x ==> (?(ty:CL_Expr). x = CL_Expr_fvar (b + p) ty)) ==>
    CL_Expr_phAppQ b (CL_Expr_mkAppN (CL_Expr_const c v) args) n = SOME (c, v)
Proof
  rpt gen_tac >> strip_tac >> gvs [] >>
  qid_spec_tac `args` >> ho_match_mp_tac SNOC_INDUCT >>
  simp [CL_Expr_mkAppN_def, CL_Expr_phAppQ_def] >>
  rpt strip_tac >>
  rename1 `CL_Expr_mkAppN _ (SNOC y pre)` >>
  `oEL (LENGTH pre) (SNOC y pre) = SOME y` by
    simp [oEL_THM, SNOC_APPEND, EL_LENGTH_APPEND] >>
  `?ty. y = CL_Expr_fvar (b + LENGTH pre) ty` by metis_tac [] >>
  simp [blockHoleRead_mkAppN_snoc, CL_Expr_phAppQ_def] >>
  first_x_assum irule >> rpt strip_tac >> first_x_assum irule >>
  fs [oEL_EQ_EL, SNOC_APPEND, EL_APPEND1]
QED
