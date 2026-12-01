Theory CL3_Verify_Inductives_ClassGenMinorSyn_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Prelude CLT_Kernel_Expr
  CLT_Kernel_Name CLT_Kernel_ExprOps CLT_Verify_Shift CLT3_Kernel_Inductives_GenRec
  CLT3_Kernel_Inductives_ClassRead CLT_Kernel_Env CL3_Kernel_Inductives_GenRec_1
  CL3_Verify_Inductives_ClassGenScope_1 CL3_Verify_Inductives_ClassGenScope_2
  CL3_Verify_Inductives_ClassGenScope_3 CL3_Verify_Inductives_ClassGenScope_4 CL3_Verify_Inductives_NestScope_1
  CL3_Verify_Inductives_NestScope_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.WScoped.of_leaves_below  Verify_Inductives_ClassGenMinorSyn.lean:46 *)
Theorem CL_WScoped_of_leaves_below:
  !(lo:num) (e:CL_Expr) (d:num).
    CL_Expr_WScoped d e ==>
    (!(l:num # CL_Expr). MEM l (CL_Expr_fvarLeaves e) ==> FST l < lo) ==>
    CL_Expr_WScoped lo e
Proof
  gen_tac >> Induct_on `e` >>
  simp [CL_Expr_WScoped_def, CL_Expr_fvarLeaves_def, MEM_APPEND, DISJ_IMP_THM, FORALL_AND_THM] >>
  rpt strip_tac >> metis_tac []
QED

(* Lean: ConLeche.ClassCtor.recs  Verify_Inductives_ClassGenMinorSyn.lean:85 *)
Definition CL_ClassCtor_recs_def:
  (CL_ClassCtor_recs : CL_ClassCtor -> (num # (num # num)) list) (x:CL_ClassCtor) =
    CL_List_filterMap
      (\(i:num).
         case CL_List_getD x.kinds i CL_ClassField_ordinary of
           CL_ClassField_recursive t tele => SOME (i, (t, tele))
         | CL_ClassField_ordinary => NONE)
      (COUNT_LIST x.nF)
End

Theorem classgen_minor_oEL_append[local]:
  ! (xs:'a list) ys i. oEL (LENGTH xs + i) (xs ++ ys) = oEL i ys
Proof
  rpt gen_tac >>
  `oEL i (DROP (LENGTH xs) (xs ++ ys)) =
   oEL (LENGTH xs + i) (xs ++ ys)` by (MATCH_ACCEPT_TAC oEL_DROP) >>
  fs [DROP_LENGTH_APPEND]
QED

(* Lean: ConLeche.ClassGen.prefixBinders_minor  Verify_Inductives_ClassGenMinorSyn.lean:93 *)
Theorem CL_ClassGen_prefixBinders_minor:
  !(g:CL_ClassGen).
    CL_ClassGenScoped g ==>
    (!(s:num) (c:num) (CC:CL_Name) (ihs0:(num # num) list).
       oEL s g.slots = SOME (CL_ClassSlot_minor c CC ihs0) ==>
       (?(x:CL_ClassCtor) (TT:CL_Expr).
          FIND (\(x1:CL_ClassCtor). x1.cv.name = CC) (CL_List_getD g.ctors c []) = SOME x /\
          CL_ClassGen_minorTy g c x (g.nP + s) = SOME TT /\
          oEL (g.nP + s) g.pre = SOME TT))
Proof
  rpt gen_tac >> disch_tac >> rpt gen_tac >> disch_tac >>
  fs [CL_ClassGenScoped_def] >>
  `oEL s (COUNT_LIST (LENGTH g.slots)) = SOME s` by
    (fs [oEL_EQ_EL] >> simp [LENGTH_COUNT_LIST, EL_COUNT_LIST]) >>
  qpat_x_assum `CL_ClassGen_prefixBinders g = SOME g.pre` mp_tac >>
  simp [CL_ClassGen_prefixBinders_def, AllCaseEqs()] >>
  strip_tac >>
  drule CL_option_mapM_getElemQ >>
  disch_then (qspecl_then [`s`, `s`] mp_tac) >>
  simp [CL_List_getD_def, CL_Option_getD_def, AllCaseEqs()] >>
  strip_tac >>
  qexistsl_tac [`x`, `y`] >>
  conj_tac >- metis_tac [CL_List_getD_def] >>
  conj_tac >- metis_tac [ADD_COMM] >>
  `oEL (LENGTH (MAP (CL_ClassGen_binder g) g.params) + s)
        (MAP (CL_ClassGen_binder g) g.params ++ slotBs) = SOME y` by
    (PURE_REWRITE_TAC [classgen_minor_oEL_append] >> simp []) >>
  qpat_x_assum `oEL (LENGTH (MAP _ _) + _) _ = SOME y` mp_tac >>
  qpat_x_assum `MAP _ _ ++ _ = g.pre` (fn th => PURE_REWRITE_TAC [th]) >>
  qpat_x_assum `LENGTH g.params = g.nP` (fn th => PURE_REWRITE_TAC [LENGTH_MAP, th]) >>
  simp [AC ADD_ASSOC ADD_COMM]
QED
