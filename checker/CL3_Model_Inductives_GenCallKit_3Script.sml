Theory CL3_Model_Inductives_GenCallKit_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Kernel_CoreDefs CL_Kernel_ExprOps_1 CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_ExprOps CLT_Kernel_Env
  CL_Verify_Subst_1 CLT_SetTheory_Derive_Pt CLT_Semantics_Interp CLT_SetTheory_Derive_Graphs CL_Verify_Denote_1
  CL_Semantics_Interp_1 CLT_SetTheory_Core CLT_Verify_Denote CLT3_Kernel_Inductives_GenRec
  CLT3_Kernel_Inductives_ClassRead CLT3_Kernel_Env CL3_Model_Inductives_TargetNodeRead_1
  CL3_Model_Inductives_BlockRecData_1 CL3_Model_Inductives_BlockRecData_2 CL3_Model_Inductives_BlockRecData_3
  CL3_Model_Inductives_BlockRecData_4 CL3_Model_Inductives_BlockRecData_5 CL3_Model_Inductives_BlockRecData_7
  CL3_Model_Inductives_BlockRecData_8 CL3_Model_Inductives_BlockRecData_9 CL3_Model_Inductives_BlockRecData_10
  CL3_Model_Inductives_BlockRecData_11 CL3_Model_Inductives_BlockRecData_12
  CL3_Model_Inductives_BlockRecData_13 CL3_Model_Inductives_BlockRecData_14
  CL3_Model_Inductives_BlockRecData_15 CL3_Model_Inductives_BlockRecData_16
  CL3_Model_Inductives_BlockRecData_17 CL3_Model_Inductives_TargetRecRead_1
  CL3_Model_Inductives_TargetRecRead_2 CL3_Model_Inductives_TargetRecRead_3 CL3_Model_Inductives_ClassGenRead_1
  CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3
  CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6
  CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9
  CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12
  CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14 CL3_Model_Inductives_GenRecAssembly_1
  CL3_Model_Inductives_GenCallKit_1 CL3_Model_Inductives_GenCallKit_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.openPis_stripPis_locOpen  Model_Inductives_GenCallKit.lean:144 *)
Theorem CL_Model_openPis_stripPis_locOpen:
  !(n:num) (D:num) (w:CL_Expr) (xsO:CL_Expr list) (leafO:CL_Expr).
    CL_openPisAtFvars n w D = SOME (xsO, leafO) ==>
    (?(tele:CL_Expr list) (leaf:CL_Expr).
       CL_Expr_stripPis n w = SOME (tele, leaf) /\
       LENGTH xsO = n /\
       (!(l:num). l < n ==> (?(ty:CL_Expr). oEL l xsO = SOME (CL_Expr_fvar (D + l) ty))) /\
       CL_Expr_ErasedEq leafO (CL_Expr_instantiateList leaf (CL_Model_locOpen D n) 0) /\
       (!(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (env:CL_Env) (psi:CL_Name -> num) (doms:CL_Term_Term list).
          CL_Model_teleDoms acval env psi D [] tele = SOME doms ==>
          CL_Model_readOpenedDoms acval env psi D xsO = doms))
Proof
  rpt gen_tac >> disch_tac >>
  mp_tac (Q.SPECL [`D`, `n`, `w`, `[]`, `xsO`, `leafO`]
    CL_Model_gc_openPis_gen) >>
  simp [CL_Model_LocList_nil, CL_Expr_instantiateList_nil]
QED

Theorem gc_getD_append_left:
  !xs ys j (d:'a). j < LENGTH xs ==>
    CL_List_getD (xs ++ ys) j d = CL_List_getD xs j d
Proof
  rpt strip_tac >>
  `j < LENGTH xs + LENGTH ys` by decide_tac >>
  simp [CL_List_getD_def, oEL_THM, EL_APPEND_EQN]
QED

Theorem gc_getD_append_right:
  !xs ys j (d:'a). LENGTH xs <= j ==>
    CL_List_getD (xs ++ ys) j d = CL_List_getD ys (j - LENGTH xs) d
Proof
  rpt strip_tac >>
  `~(j < LENGTH xs)` by decide_tac >>
  Cases_on `j < LENGTH xs + LENGTH ys` >-
    (`j - LENGTH xs < LENGTH ys` by decide_tac >>
     simp [CL_List_getD_def, oEL_THM, EL_APPEND_EQN]) >>
  `~(j - LENGTH xs < LENGTH ys)` by decide_tac >>
  simp [CL_List_getD_def, oEL_THM]
QED

(* Lean: ConLeche.Model.genFap_read  Model_Inductives_GenCallKit.lean:160 *)
Theorem CL_Model_genFap_read:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (env:CL_Env) (psi:CL_Name -> num) (rP:num) (nF:num) (m:num) (i:num) (f:CL_Expr) (xsO:CL_Expr list).
       i < nF ==>
       (?(ty:CL_Expr). f = CL_Expr_fvar (rP + i) ty) ==>
       (!(l:num). l < m ==> (?(ty:CL_Expr). oEL l xsO = SOME (CL_Expr_fvar (rP + nF + l) ty))) ==>
       LENGTH xsO = m ==>
       (!(xs:'V list) (fs:'V list) (bs:'V list).
          LENGTH xs = rP ==>
          LENGTH fs = nF ==>
          LENGTH bs = m ==>
          (!(rho:num -> 'V).
             CL_Semantics_interp L (CL_Semantics_consList bs (CL_Semantics_consList (xs ++ fs) rho))
               (CL_Option_getD (CL_Verify_denote acval env psi (rP + nF + m) (CL_Expr_mkAppN f xsO))
                  CL_Term_instInhabitedTerm) =
               FOLDL (CL_SetTheory_app L) (CL_List_getD fs i (CL_SetTheory_pt L)) bs)))
Proof
  gen_tac >> disch_tac >> rpt gen_tac >> rpt disch_tac >>
  rpt gen_tac >> rpt disch_tac >> gen_tac >>
  qpat_x_assum `?ty. f = _` (qx_choose_then `ty` SUBST_ALL_TAC) >>
  `LENGTH ((xs ++ fs) ++ bs) = rP + nF + m` by simp [] >>
  `!a. MEM a xsO ==> ?j TT. a = CL_Expr_fvar j TT /\ j < rP + nF + m` by
    (simp [MEM_EL] >> gen_tac >> disch_then (qx_choose_then `j` strip_assume_tac) >>
     qpat_x_assum `!l. l < m ==> _` (qspec_then `j` mp_tac) >>
     simp [oEL_EQ_EL] >> disch_then (qx_choose_then `TT` strip_assume_tac) >>
     qexistsl_tac [`rP + nF + j`, `TT`] >> simp [] >> fs []) >>
  drule_then (fn th => mp_tac (Q.SPECL [`acval`, `env`, `psi`, `rho`,
     `(xs ++ fs) ++ bs`, `rP + nF + m`] th)) CL_Model_interp_denote_fvarSpine >>
  asm_simp_tac std_ss [] >> disch_then (qspecl_then [`xsO`, `CL_Expr_fvar (rP + i) ty`,
     `CL_Term_Term_bvar (rP + nF + m - 1 - (rP + i))`] mp_tac) >>
  asm_simp_tac std_ss [CL_Verify_denote_fvar] >> strip_tac >>
  asm_simp_tac std_ss [GSYM CL_Semantics_consList_append, CL_Option_getD_def, option_case_def] >>
  `CL_Semantics_interp L (CL_Semantics_consList ((xs ++ fs) ++ bs) rho)
       (CL_Term_Term_bvar (rP + nF + m - 1 - (rP + i))) =
     CL_List_getD fs i (CL_SetTheory_pt L)` by
    (`rP + nF + m - 1 - (rP + i) < rP + nF + m /\
      rP + nF + m - 1 - (rP + nF + m - 1 - (rP + i)) = rP + i` by decide_tac >>
     drule_then (qspecl_then [`(xs ++ fs) ++ bs`, `rho`,
       `rP + nF + m - 1 - (rP + i)`] mp_tac) CL_Semantics_consList_getD_of_lt >>
     asm_simp_tac std_ss [CL_Semantics_interp_bvar] >>
     impl_tac >- decide_tac >>
     disch_then (fn th => REWRITE_TAC [th]) >>
     `rP + i < LENGTH (xs ++ fs)` by (simp [] >> decide_tac) >>
     `LENGTH xs <= rP + i` by (simp [] >> decide_tac) >>
     asm_simp_tac std_ss [gc_getD_append_left, gc_getD_append_right, ADD_SUB2]) >>
  `MAP (\a. CL_List_getD ((xs ++ fs) ++ bs) (CL_Model_fvIdx a) (CL_SetTheory_pt L)) xsO = bs` by
    (irule LIST_EQ >> simp [] >> rpt strip_tac >>
     qpat_x_assum `!l. l < m ==> _` (qspec_then `x` mp_tac) >>
     asm_simp_tac std_ss [oEL_EQ_EL] >> strip_tac >>
     qpat_x_assum `CL_Expr_fvar _ _ = EL x xsO` (assume_tac o SYM) >>
     asm_simp_tac std_ss [EL_MAP, CL_Model_fvIdx_def, gc_getD_append_right,
       LENGTH_APPEND, LESS_EQ_ADD, ADD_SUB2] >>
     simp [CL_List_getD_def, CL_Option_getD_def, oEL_THM]) >>
  asm_simp_tac std_ss []
QED

Theorem gc_find_some:
  !P (xs:'a list) r. FIND P xs = SOME r ==> MEM r xs /\ P r
Proof
  gen_tac >> Induct >> simp [FIND_thm] >> rw [] >> fs []
QED

Theorem gc_find_append:
  !P (xs:'a list) ys r. FIND P xs = SOME r ==> FIND P (xs ++ ys) = SOME r
Proof
  gen_tac >> Induct >> simp [FIND_thm] >> rw [] >> fs []
QED

(* Lean: ConLeche.Model.genRecIdx_spec  Model_Inductives_GenCallKit.lean:199 *)
Theorem CL_Model_genRecIdx_spec:
  !(rd:CL_ClassRead) (cvGs:CL_ConstantVal list) (t:num) (n:CL_Name).
    CL_classRecOf rd.recCls cvGs t = SOME n ==>
    LENGTH cvGs <= LENGTH rd.recCls ==>
    oEL (CL_Model_genRecIdx rd t) rd.recCls = SOME t /\ CL_Model_genRecIdx rd t < LENGTH cvGs
Proof
  rpt gen_tac >> simp [CL_classRecOf_def] >>
  Cases_on `FIND (\r. CL_List_getD rd.recCls r 0 = t) (COUNT_LIST (LENGTH cvGs))` >>
  simp [] >> rpt strip_tac >>
  drule gc_find_some >> simp [MEM_COUNT_LIST] >> strip_tac >>
  `LENGTH rd.recCls = LENGTH cvGs + (LENGTH rd.recCls - LENGTH cvGs)` by decide_tac >>
  `FIND (\r. CL_List_getD rd.recCls r 0 = t) (COUNT_LIST (LENGTH rd.recCls)) = SOME x` by
    (pop_assum (fn th => ONCE_REWRITE_TAC [th]) >>
     PURE_REWRITE_TAC [COUNT_LIST_ADD] >> irule gc_find_append >> simp []) >>
  `x < LENGTH rd.recCls` by decide_tac >>
  fs [CL_Model_genRecIdx_def, CL_List_getD_def, CL_Option_getD_def, oEL_THM]
QED
