Theory CL3_Model_Inductives_GenRuleFree_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Kernel_CoreDefs CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_ExprOps CL_Kernel_ExprOps_1
  CLT3_Kernel_Inductives_GenRec CLT3_Kernel_Inductives_RecCheck CLT_Kernel_Env CL_Verify_Subst_1
  CL3_Kernel_Inductives_RecCheck_1 CL3_Verify_Inductives_ClassGenMinorSyn_1 CL3_Kernel_Inductives_GenRec_1
  CL3_Verify_Inductives_NestScope_1 CL3_Verify_Inductives_NestScope_2 CL3_Kernel_Inductives_Positivity_1
  CL3_Verify_Inductives_NestCallSyn_1 CL3_Verify_Inductives_NestCallSyn_2 CL3_Verify_Denote_ConstsBound_1
  CL3_Verify_Denote_ConstsBound_2 CL3_Model_Inductives_GenRuleFree_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem eraseFVars_fvar_local:
  !i ty. CL_Model_eraseFVars (CL_Expr_fvar i ty) = CL_Model_F0
Proof
  simp [CL_Model_eraseFVars_def, CL_Expr_replaceFVars_def, CL_Option_getD_def]
QED

(* Lean: ConLeche.Model.openPis_erase  Model_Inductives_GenRuleFree.lean:262 *)
Theorem CL_Model_openPis_erase:
  !(n:num) (e:CL_Expr) (e':CL_Expr) (d:num) (d':num) (fvs:CL_Expr list) (fvs':CL_Expr list) (b:CL_Expr) (b':CL_Expr).
    CL_Model_eraseFVars e = CL_Model_eraseFVars e' ==>
    CL_openPisAtFvars n e d = SOME (fvs, b) ==>
    CL_openPisAtFvars n e' d' = SOME (fvs', b') ==>
    CL_Model_eraseFVars b = CL_Model_eraseFVars b' /\
    MAP (\(x:CL_Expr). CL_Model_eraseFVars (CL_Expr_fvarTypeD x)) fvs =
      MAP (\(x:CL_Expr). CL_Model_eraseFVars (CL_Expr_fvarTypeD x)) fvs'
Proof
  Induct_on `n`
  >- (simp [CL_openPisAtFvars_def] >> metis_tac []) >>
  Cases_on `e` >> simp [CL_openPisAtFvars_def] >>
  Cases_on `e'` >> simp [CL_openPisAtFvars_def, CL_Model_eraseFVars_forallE] >>
  rpt gen_tac >> ntac 3 strip_tac >> gvs [AllCaseEqs(), CL_Expr_fvarTypeD_def] >>
  qpat_x_assum `!e e' d d' fvs fvs' b b'. _`
    (qspecl_then [`CL_Expr_instantiate1 C0 (CL_Expr_fvar d C) 0`,
                 `CL_Expr_instantiate1 C0' (CL_Expr_fvar d' C') 0`, `d + 1`, `d' + 1`] mp_tac) >>
  simp [CL_Model_eraseFVars_instantiate1, eraseFVars_fvar_local] >>
  metis_tac []
QED

(* Lean: ConLeche.Model.targetPiDomsWith_erase  Model_Inductives_GenRuleFree.lean:315 *)
Theorem CL_Model_targetPiDomsWith_erase:
  !(xs:CL_Expr list) (xs':CL_Expr list) (t:CL_Expr) (t':CL_Expr) (ws:CL_Expr list) (ws':CL_Expr list).
    (!(x:CL_Expr). MEM x xs ==> (?(i:num) (TT:CL_Expr). x = CL_Expr_fvar i TT)) ==>
    (!(x:CL_Expr). MEM x xs' ==> (?(i:num) (TT:CL_Expr). x = CL_Expr_fvar i TT)) ==>
    LENGTH xs = LENGTH xs' ==>
    CL_Model_eraseFVars t = CL_Model_eraseFVars t' ==>
    CL_targetPiDomsWith xs t = SOME ws ==>
    CL_targetPiDomsWith xs' t' = SOME ws' ==>
    MAP CL_Model_eraseFVars ws = MAP CL_Model_eraseFVars ws'
Proof
  Induct_on `xs` >> rpt gen_tac >> Cases_on `xs'` >> simp [CL_targetPiDomsWith_def] >>
  Cases_on `t` >> simp [CL_targetPiDomsWith_def] >>
  Cases_on `t'` >> simp [CL_targetPiDomsWith_def, CL_Model_eraseFVars_forallE] >>
  simp [DISJ_IMP_THM, FORALL_AND_THM, OPTION_MAP_EQ_SOME] >>
  rpt strip_tac >> gvs [] >>
  qpat_x_assum `!xs' t t' ws ws'. _`
    (qspecl_then [`t''`, `CL_Expr_instantiate1 C0 (CL_Expr_fvar i TT) 0`,
                         `CL_Expr_instantiate1 C0' (CL_Expr_fvar i' TT') 0`, `x1`, `x1'`] mp_tac) >>
  simp [CL_Model_eraseFVars_instantiate1, eraseFVars_fvar_local]
QED

(* Lean: ConLeche.Model.filterMap_eq_recs  Model_Inductives_GenRuleFree.lean:370 *)
Theorem CL_Model_filterMap_eq_recs:
  !(x:CL_ClassCtor) (f:num -> (num # (num # num)) option).
    (!(i:num).
       f i =
         (case CL_List_getD x.kinds i CL_ClassField_ordinary of
            CL_ClassField_recursive t tele => SOME (i, (t, tele))
          | CL_ClassField_ordinary => NONE)) ==>
    CL_List_filterMap f (COUNT_LIST x.nF) = CL_ClassCtor_recs x
Proof
  rpt strip_tac >> simp [CL_ClassCtor_recs_def] >>
  AP_THM_TAC >> AP_TERM_TAC >> simp [FUN_EQ_THM]
QED

(* Lean: ConLeche.Model.minorTy_spec'  Model_Inductives_GenRuleFree.lean:381 *)
Theorem CL_Model_minorTy_spec':
  !(g:CL_ClassGen) (c:num) (x:CL_ClassCtor) (d:num) (TT:CL_Expr).
    CL_ClassGen_minorTy g c x d = SOME TT ==>
    (?(fvs:CL_Expr list) (res:CL_Expr) (ws:CL_Expr list) (ihs:CL_Expr list) (concl:CL_Expr).
       CL_openPisAtFvars x.nF x.tyD d = SOME (fvs, res) /\
       CL_targetPiDomsWith fvs x.tyN = SOME ws /\
       TT = CL_closeTelescope (MAP (CL_ClassGen_binder g) fvs ++ ihs) d concl /\
       LENGTH ihs = LENGTH (CL_ClassCtor_recs x) /\
       (!(l:num) (q:num # (num # num)).
          oEL l (CL_ClassCtor_recs x) = SOME q ==>
          (?(xs:CL_Expr list) (idx:CL_Expr list).
             CL_ClassGen_ihParts g (FST (SND q)) (SND (SND q))
               (CL_List_getD ws (FST q) CL_instInhabitedExpr)
               (d + x.nF + l) =
               SOME (xs, idx) /\
             oEL l ihs =
               SOME
                 (CL_closeTelescope (MAP (CL_ClassGen_binder g) xs) (d + x.nF + l)
                    (CL_Expr_mkAppN (CL_ClassGen_motVar g (FST (SND q)))
                       (idx ++ [CL_Expr_mkAppN (CL_List_getD fvs (FST q) CL_instInhabitedExpr) xs]))))))
Proof
  rpt gen_tac >>
  simp [CL_ClassGen_minorTy_def, CL_Model_filterMap_eq_recs] >>
  strip_tac >> gvs [AllCaseEqs()] >> PairCases_on `xx` >>
  gvs [AllCaseEqs()] >>
  qexistsl_tac [`ihs`,
    `CL_Expr_mkAppN (CL_ClassGen_motVar g c)
      (DROP (CL_List_getD g.cls c CL_instInhabitedTargetMajor).nPc (CL_Expr_getAppArgs xx1) ++
       [CL_Expr_mkAppN (CL_Expr_const x.cv.name (CL_List_getD g.cls c CL_instInhabitedTargetMajor).lvls)
         ((CL_List_getD g.cls c CL_instInhabitedTargetMajor).ds ++ xx0)])`] >>
  simp [] >> conj_tac
  >- (drule CL_option_mapM_length >> simp [LENGTH_COUNT_LIST]) >>
  rpt gen_tac >> strip_tac >>
  `oEL l (COUNT_LIST (LENGTH (CL_ClassCtor_recs x))) = SOME l` by
    (fs [oEL_EQ_EL] >> simp [EL_COUNT_LIST, LENGTH_COUNT_LIST]) >>
  drule CL_option_mapM_getElemQ >>
  disch_then (qspecl_then [`l`, `l`] mp_tac) >> simp [] >>
  `CL_List_getD (CL_ClassCtor_recs x) l (0,(0,0)) = q` by
    simp [CL_List_getD_def, CL_Option_getD_def] >>
  PairCases_on `q` >> simp [] >> strip_tac >> gvs [AllCaseEqs(), UNCURRY] >>
  qexistsl_tac [`FST xx1'`, `SND xx1'`] >> simp []
QED

(* Lean: ConLeche.Model.eraseFVarTys_idem  Model_Inductives_GenRuleFree.lean:417 *)
Theorem CL_Model_eraseFVarTys_idem:
  !(e:CL_Expr). CL_Expr_eraseFVarTys (CL_Expr_eraseFVarTys e) = CL_Expr_eraseFVarTys e
Proof
  Induct >> fs [CL_Expr_eraseFVarTys_def, CL_Expr_replaceFVars_def, CL_Option_getD_def]
QED

(* Lean: ConLeche.Model.erasedEq_eraseFVarTys  Model_Inductives_GenRuleFree.lean:421 *)
Theorem CL_Model_erasedEq_eraseFVarTys:
  !(e:CL_Expr). CL_Expr_ErasedEq e (CL_Expr_eraseFVarTys e)
Proof
  simp [GSYM CL_Expr_eraseFVarTys_eq_iff, CL_Model_eraseFVarTys_idem]
QED

(* Lean: ConLeche.Model.constsBound_eraseFVarTys_of_CBNF  Model_Inductives_GenRuleFree.lean:424 *)
Theorem CL_Model_constsBound_eraseFVarTys_of_CBNF:
  !(env:CL_Env) (e:CL_Expr). CL_Model_CBNF env e ==> CL_Verify_ConstsBound env (CL_Expr_eraseFVarTys e)
Proof
  gen_tac >> Induct >>
  fs [CL_Model_CBNF_def, CL_Model_eraseFVars_def, CL_Expr_eraseFVarTys_def,
      CL_Expr_replaceFVars_def, CL_Option_getD_def, CL_Verify_constsBound_fvar,
      CL_Verify_constsBound_sort, CL_Verify_constsBound_app, CL_Verify_constsBound_lam,
      CL_Verify_constsBound_forallE, CL_Verify_constsBound_letE, CL_Verify_constsBound_proj]
QED

(* Lean: ConLeche.Model.CBNF_of_erasedEq  Model_Inductives_GenRuleFree.lean:456 *)
Theorem CL_Model_CBNF_of_erasedEq:
  !(env:CL_Env) (a:CL_Expr) (b:CL_Expr).
    CL_Expr_ErasedEq a b ==> (CL_Model_CBNF env a <=> CL_Model_CBNF env b)
Proof
  rw [CL_Model_CBNF_def] >> imp_res_tac CL_Model_eraseFVars_of_erasedEq >> simp []
QED

(* Lean: ConLeche.Model.ihParts_erase  Model_Inductives_GenRuleFree.lean:460 *)
Theorem CL_Model_ihParts_erase:
  !(g:CL_ClassGen) (t:num) (tele:num) (w:CL_Expr) (w':CL_Expr) (d:num) (d':num) (xs:CL_Expr list) (idx:CL_Expr list) (xs':CL_Expr list) (idx':CL_Expr list).
    CL_Model_eraseFVars w = CL_Model_eraseFVars w' ==>
    CL_ClassGen_ihParts g t tele w d = SOME (xs, idx) ==>
    CL_ClassGen_ihParts g t tele w' d' = SOME (xs', idx') ==>
    MAP (\(x:CL_Expr). CL_Model_eraseFVars (CL_Expr_fvarTypeD x)) xs =
      MAP (\(x:CL_Expr). CL_Model_eraseFVars (CL_Expr_fvarTypeD x)) xs' /\
    MAP CL_Model_eraseFVars idx = MAP CL_Model_eraseFVars idx'
Proof
  rw [CL_ClassGen_ihParts_def] >> gvs [AllCaseEqs()] >>
  PairCases_on `xx` >> PairCases_on `xx'` >> gvs [] >>
  drule_all CL_Model_openPis_erase >> strip_tac >>
  simp [MAP_DROP, GSYM CL_Model_eraseFVars_getAppArgs]
QED
