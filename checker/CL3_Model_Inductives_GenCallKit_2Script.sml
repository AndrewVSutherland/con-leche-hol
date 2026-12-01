Theory CL3_Model_Inductives_GenCallKit_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT3_Kernel_ExprOps CLT_Kernel_CoreDefs CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_ExprOps CLT_Kernel_Env CL_Kernel_ExprOps_1
  CL_Verify_Subst_1 CLT_Verify_Denote CL3_Model_Inductives_TargetNodeRead_1
  CL3_Model_Inductives_TargetRecRead_1 CL3_Model_Inductives_TargetRecRead_2
  CL3_Model_Inductives_TargetRecRead_3 CL3_Model_Inductives_BlockRecData_1 CL3_Model_Inductives_BlockRecData_2
  CL3_Model_Inductives_BlockRecData_3 CL3_Model_Inductives_BlockRecData_4 CL3_Model_Inductives_BlockRecData_5
  CL3_Model_Inductives_BlockRecData_7 CL3_Model_Inductives_BlockRecData_8 CL3_Model_Inductives_BlockRecData_9
  CL3_Model_Inductives_BlockRecData_10 CL3_Model_Inductives_BlockRecData_11
  CL3_Model_Inductives_BlockRecData_12 CL3_Model_Inductives_BlockRecData_13
  CL3_Model_Inductives_BlockRecData_14 CL3_Model_Inductives_BlockRecData_15
  CL3_Model_Inductives_BlockRecData_16 CL3_Model_Inductives_BlockRecData_17 CL3_Model_Inductives_GenCallKit_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.gc_openPis_gen  Model_Inductives_GenCallKit.lean:59 *)
Theorem CL_Model_gc_openPis_gen:
  !(D:num) (n:num) (e:CL_Expr) (os:CL_Expr list) (xsO:CL_Expr list) (leafO:CL_Expr).
    CL_Model_LocList D (LENGTH os) os ==>
    CL_openPisAtFvars n (CL_Expr_instantiateList e os 0) (D + LENGTH os) = SOME (xsO, leafO) ==>
    (?(tele:CL_Expr list) (leaf:CL_Expr).
       CL_Expr_stripPis n e = SOME (tele, leaf) /\
       LENGTH xsO = n /\
       (!(l:num). l < n ==> (?(ty:CL_Expr). oEL l xsO = SOME (CL_Expr_fvar (D + LENGTH os + l) ty))) /\
       CL_Expr_ErasedEq leafO (CL_Expr_instantiateList leaf (CL_Model_locOpen D (LENGTH os + n)) 0) /\
       (!(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (env:CL_Env) (psi:CL_Name -> num) (doms:CL_Term_Term list).
          CL_Model_teleDoms acval env psi D os tele = SOME doms ==>
          CL_Model_readOpenedDoms acval env psi (D + LENGTH os) xsO = doms))
Proof
  gen_tac >> Induct_on `n`
  >- (rpt gen_tac >>
      simp [CL_openPisAtFvars_def, CL_Expr_stripPis_def,
            CL_Model_teleDoms_def, CL_Model_readOpenedDoms_def] >>
      rpt strip_tac >> gvs [] >> drule_then irule CL_Model_gc_locList_erased) >>
  Cases_on `e` >>
  TRY (simp [CL_Expr_instantiateList_def, CL_openPisAtFvars_def] >> NO_TAC)
  >- (rename1 `CL_Expr_bvar j` >> rpt gen_tac >> disch_tac >>
      Cases_on `j < LENGTH os`
      >- (`?ty. CL_Expr_instantiateList (CL_Expr_bvar j) os 0 =
                 CL_Expr_fvar (D + LENGTH os - 1 - j) ty`
            by (qspecl_then [`D`, `LENGTH os`, `j`, `os`] mp_tac
                CL_Model_LocList_bvar_lt >> simp []) >>
          simp [CL_openPisAtFvars_def]) >>
      `CL_Expr_instantiateList (CL_Expr_bvar j) os 0 =
       CL_Expr_bvar (j - LENGTH os)`
        by (qspecl_then [`D`, `LENGTH os`, `j`, `os`] mp_tac
              CL_Model_LocList_bvar_ge >> simp []) >>
      simp [CL_openPisAtFvars_def]) >>
  rename1 `CL_Expr_forallE ty b` >> rpt gen_tac >> disch_tac >>
  simp [CL_Expr_instantiateList_def, CL_openPisAtFvars_def,
        GSYM (SIMP_RULE (srw_ss()) [] (Q.SPECL [`vs`, `ee`, `v`, `0`] CL_Expr_instantiateList_cons))] >>
  qabbrev_tac `fv = CL_Expr_fvar (D + LENGTH os) (CL_Expr_instantiateList ty os 0)` >>
  `CL_Model_LocList D (LENGTH (fv::os)) (fv::os)`
    by (simp [Abbr`fv`, ADD1, CL_Model_LocList_cons]) >>
  `D + (LENGTH os + 1) = D + LENGTH (fv::os)` by simp [GSYM ADD1] >>
  qpat_x_assum `D + (LENGTH os + 1) = _` (fn th => ONCE_REWRITE_TAC [th]) >>
  Cases_on `CL_openPisAtFvars n (CL_Expr_instantiateList b (fv::os) 0) (D + LENGTH (fv::os))` >>
  simp [] >> PairCases_on `x` >> simp [] >> strip_tac >> gvs [] >>
  qpat_x_assum `!e os xsO leafO. _` (qspecl_then [`b`, `fv::os`, `x0`, `leafO`] mp_tac) >>
  impl_tac >- simp [] >> impl_tac >- (fs []) >>
  strip_tac >> qexistsl_tac [`ty::tele`,`leaf`] >>
  fs [CL_Expr_stripPis_def, GSYM ADD1, ADD_CLAUSES] >> rpt conj_tac
  >- (gen_tac >> Cases_on `l` >> simp [Abbr`fv`, oEL_def, ADD_CLAUSES])
  >- (rpt gen_tac >>
      simp [CL_Model_teleDoms_def, CL_Model_readOpenedDoms_def, Abbr`fv`,
            CL_Expr_fvarTypeD_def] >>
      Cases_on `CL_Verify_denote acval env psi (D + LENGTH os)
                  (CL_Expr_instantiateList ty os 0)` >>
      simp [CL_Option_getD_def] >>
      Cases_on `CL_Model_teleDoms acval env psi D
                  (CL_Expr_fvar (D + LENGTH os) (CL_Expr_instantiateList ty os 0)::os) tele` >>
      fs [GSYM ADD1, ADD_CLAUSES] >>
      qpat_x_assum `!acval env psi doms. _`
        (qspecl_then [`acval`, `env`, `psi`, `x'`] mp_tac) >> simp [])
QED
