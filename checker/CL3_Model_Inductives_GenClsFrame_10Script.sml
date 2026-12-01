Theory CL3_Model_Inductives_GenClsFrame_10
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Prelude CLT_Kernel_Expr CLT_Kernel_Name CL_Verify_Denote_ErasedEq_1 CLT_Kernel_Env CL_Kernel_ExprOps_1
  CL_Verify_Subst_1 CLT_Verify_Denote CLT_Verify_Denote_Lemmas CLT_Kernel_CoreDefs
  CLT3_Kernel_Inductives_GenRec CLT3_Kernel_Inductives_ClassRead CLT_Kernel_ExprOps CLT3_Kernel_Env
  CL3_Model_Inductives_BlockRecData_1 CL3_Model_Inductives_BlockRecData_2 CL3_Model_Inductives_BlockRecData_3
  CL3_Model_Inductives_BlockRecData_4 CL3_Model_Inductives_BlockRecData_5 CL3_Model_Inductives_BlockRecData_6
  CL3_Model_Inductives_BlockRecData_7 CL3_Model_Inductives_BlockRecData_8 CL3_Model_Inductives_BlockRecData_9
  CL3_Model_Inductives_BlockRecData_10 CL3_Model_Inductives_BlockRecData_11
  CL3_Model_Inductives_BlockRecData_12 CL3_Model_Inductives_BlockRecData_13
  CL3_Model_Inductives_BlockRecData_14 CL3_Model_Inductives_BlockRecData_15
  CL3_Model_Inductives_BlockRecData_16 CL3_Model_Inductives_BlockRecData_17
  CL3_Model_Inductives_BlockRecData_18 CL3_Model_Inductives_ClassRecKit_1 CL3_Model_Inductives_ClassRecKit_2
  CL3_Model_Inductives_ClassRecKit_3 CL3_Model_Inductives_ClassRecKit_4 CL3_Model_Inductives_ClassRecKit_5
  CL3_Kernel_Inductives_GenRec_1 CL3_Model_Inductives_GenRecAssembly_1 CL3_Kernel_Inductives_RecCheck_1
  CL3_Verify_Inductives_ClassGenMinorSyn_1 CL3_Model_Inductives_GenClsFrame_1
  CL3_Model_Inductives_GenClsFrame_2 CL3_Model_Inductives_GenClsFrame_3 CL3_Model_Inductives_GenClsFrame_7
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.readOpenedDoms_congr_erasedEq  Model_Inductives_GenClsFrame.lean:986 *)
Theorem CL_Model_readOpenedDoms_congr_erasedEq:
  !(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (env:CL_Env) (psi:CL_Name -> num) (d:num) (zs:CL_Expr list) (xs:CL_Expr list).
    LENGTH zs = LENGTH xs ==>
    (!(k:num) (z:CL_Expr) (x:CL_Expr).
       oEL k zs = SOME z ==>
       oEL k xs = SOME x ==>
       CL_Expr_ErasedEq (CL_Expr_fvarTypeD z) (CL_Expr_fvarTypeD x)) ==>
    CL_Model_readOpenedDoms acval env psi d zs = CL_Model_readOpenedDoms acval env psi d xs
Proof
  rpt gen_tac >> qid_spec_tac `xs` >> qid_spec_tac `d` >>
  Induct_on `zs` >> rpt gen_tac >> Cases_on `xs` >>
  simp [CL_Model_readOpenedDoms_def] >> rpt strip_tac
  >- (sg `CL_Expr_ErasedEq (CL_Expr_fvarTypeD h) (CL_Expr_fvarTypeD h')`
      >- (qpat_x_assum `!k z x. oEL k (_::_) = _ ==> _`
            (qspecl_then [`0`,`h`,`h'`] mp_tac) >> simp [oEL_def]) >>
      AP_THM_TAC >> AP_TERM_TAC >> metis_tac [CL_Verify_denote_erasedEq])
  >> first_x_assum irule >> simp [] >> rpt strip_tac >>
  qpat_x_assum `!k z x. oEL k (_::_) = _ ==> _`
    (qspecl_then [`SUC k`,`z`,`x`] mp_tac) >> simp [oEL_def]
QED

(* Lean: ConLeche.Model.denoteSpine_of_some  Model_Inductives_GenClsFrame.lean:1001 *)
Theorem CL_Model_denoteSpine_of_some:
  !(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (env:CL_Env) (phi:CL_Name -> num) (d:num) (ass:CL_Expr list).
    (!(a:CL_Expr). MEM a ass ==> (?(v:CL_Term_Term). CL_Verify_denote acval env phi d a = SOME v)) ==>
    CL_Verify_DenoteSpine acval env phi d ass
      (MAP (\(a:CL_Expr). CL_Option_getD (CL_Verify_denote acval env phi d a) CL_Term_instInhabitedTerm) ass)
Proof
  rpt gen_tac >> Induct_on `ass` >>
  simp [CL_Verify_DenoteSpine_nil] >> rpt strip_tac >>
  rename1 `CL_Verify_DenoteSpine acval env phi d (hh::tt) _` >>
  `?v. CL_Verify_denote acval env phi d hh = SOME v` by metis_tac [] >>
  gvs [CL_Option_getD_def] >> irule CL_Verify_DenoteSpine_cons >>
  metis_tac []
QED

(* Lean: ConLeche.Model.genIhdAV_length'  Model_Inductives_GenClsFrame.lean:1011 *)
Theorem CL_Model_genIhdAV_length':
  !(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (env:CL_Env) (g:CL_ClassGen) (rd:CL_ClassRead) (psi:CL_Name -> num) (c:num) (j:num).
    LENGTH (CL_Model_genIhdAV acval env g rd psi c j) =
      LENGTH (CL_ClassCtor_recs (CL_Model_genCtorAt g rd c j))
Proof
  simp [CL_Model_genIhdAV_def]
QED

Theorem genClsFrame_find_some[local]:
  !P (xs:'a list) x. FIND P xs = SOME x ==> MEM x xs /\ P x
Proof
  gen_tac >> Induct >> rw [FIND_thm] >> metis_tac []
QED

Theorem genClsFrame_find_none[local]:
  !P (xs:'a list). FIND P xs = NONE <=> ~(?x. MEM x xs /\ P x)
Proof
  gen_tac >> Induct >> rw [FIND_thm] >> metis_tac []
QED

(* Lean: ConLeche.Model.genRecIdx_cls  Model_Inductives_GenClsFrame.lean:1016 *)
Theorem CL_Model_genRecIdx_cls:
  !(rd:CL_ClassRead) (cvGs:CL_ConstantVal list) (t:num) (n:CL_Name).
    LENGTH cvGs <= LENGTH rd.recCls ==>
    CL_classRecOf rd.recCls cvGs t = SOME n ==>
    CL_Model_genClsOf rd (CL_Model_genRecIdx rd t) = t
Proof
  rw [CL_classRecOf_def, CL_Model_genRecIdx_def, CL_Model_genClsOf_def] >>
  qabbrev_tac `P = \r. CL_List_getD rd.recCls r 0 = t` >>
  Cases_on `FIND P (COUNT_LIST (LENGTH cvGs))` >> gvs [] >>
  imp_res_tac genClsFrame_find_some >>
  `?r. MEM r (COUNT_LIST (LENGTH rd.recCls)) /\ P r` by
    metis_tac [MEM_COUNT_LIST, LESS_LESS_EQ_TRANS] >>
  Cases_on `FIND P (COUNT_LIST (LENGTH rd.recCls))` >>
  fs [genClsFrame_find_none, CL_Option_getD_def] >>
  imp_res_tac genClsFrame_find_some >> fs [Abbr `P`]
QED
