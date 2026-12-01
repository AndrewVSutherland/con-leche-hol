Theory CL3_Model_Inductives_GenClsCall_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CL_Verify_Shift_1 CLT_Verify_Shift CLT_Kernel_ExprOps CLT_Kernel_CoreDefs CLT_Term_Syntax CLT_Kernel_Name
  CLT_Term_Subst CL_Verify_Denote_Inst_1 CL_Verify_Denote_Depth_2 CLT_Kernel_Env CLT_Verify_Denote
  CL3_Verify_Shift_1 CL3_Verify_Shift_2 CL3_Verify_Inductives_GenDepth_1 CL3_Verify_Inductives_GenDepth_2
  CL3_Verify_Inductives_GenDepth_3 CLT_Prelude
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.shiftIter  Model_Inductives_GenClsCall.lean:56 *)
Definition CL_Model_shiftIter_def:
  (CL_Model_shiftIter : num -> num -> CL_Expr -> CL_Expr) (d:num) 0 (e:CL_Expr) = e /\
  (CL_Model_shiftIter : num -> num -> CL_Expr -> CL_Expr) (d:num) (SUC (m:num)) (e:CL_Expr) =
    CL_Expr_shiftFrom (d + m) (CL_Model_shiftIter d m e)
End

(* Lean: ConLeche.Model.shiftIter_eq_self  Model_Inductives_GenClsCall.lean:61 *)
Theorem CL_Model_shiftIter_eq_self:
  !(d:num) (e:CL_Expr). CL_Expr_fvarsBelow d e ==> (!(m:num). CL_Model_shiftIter d m e = e)
Proof
  rpt strip_tac >> Induct_on `m` >> simp [CL_Model_shiftIter_def] >>
  irule CL_Expr_shiftFrom_eq_self >>
  metis_tac [CL_Expr_fvarsBelow_mono, LESS_EQ_ADD]
QED

Theorem shiftIter_map[simp,local]:
  (!d xs. MAP (CL_Model_shiftIter d 0) xs = xs) /\
  (!d m xs. MAP (CL_Model_shiftIter d (SUC m)) xs =
     MAP (CL_Expr_shiftFrom (d + m)) (MAP (CL_Model_shiftIter d m) xs))
Proof
  conj_tac >> Induct_on `xs` >> simp [CL_Model_shiftIter_def]
QED

(* Lean: ConLeche.Model.shiftIter_mkAppN  Model_Inductives_GenClsCall.lean:68 *)
Theorem CL_Model_shiftIter_mkAppN:
  !(d:num) (f:CL_Expr) (ass:CL_Expr list) (m:num).
    CL_Model_shiftIter d m (CL_Expr_mkAppN f ass) =
      CL_Expr_mkAppN (CL_Model_shiftIter d m f) (MAP (CL_Model_shiftIter d m) ass)
Proof
  Induct_on `m` >>
  simp [CL_Model_shiftIter_def, CL_Expr_shiftFrom_mkAppN, shiftIter_map]
QED

(* Lean: ConLeche.Model.openPisAtFvars_shiftIter  Model_Inductives_GenClsCall.lean:76 *)
Theorem CL_Model_openPisAtFvars_shiftIter:
  !(n:num) (d:num) (e:CL_Expr) (fvs:CL_Expr list) (oo:CL_Expr).
    CL_Expr_fvarsBelow d e ==>
    CL_openPisAtFvars n e d = SOME (fvs, oo) ==>
    (!(m:num).
       CL_openPisAtFvars n e (d + m) = SOME (MAP (CL_Model_shiftIter d m) fvs, CL_Model_shiftIter d m oo))
Proof
  rpt gen_tac >> rpt disch_tac >> Induct_on `m` >-
    simp [CL_Model_shiftIter_def, shiftIter_map] >>
  `CL_Expr_shiftFrom (d + m) e = e` by
    (irule CL_Expr_shiftFrom_eq_self >>
     metis_tac [CL_Expr_fvarsBelow_mono, LESS_EQ_ADD]) >>
  `d + SUC m = d + m + 1` by decide_tac >>
  mp_tac (Q.SPECL [`d + m`, `n`, `e`, `d + m`,
    `MAP (CL_Model_shiftIter d m) fvs`, `CL_Model_shiftIter d m oo`]
    CL_openPisAtFvars_shiftFrom) >>
  simp [CL_Model_shiftIter_def, shiftIter_map]
QED

(* Lean: ConLeche.Model.wscoped_shiftIter  Model_Inductives_GenClsCall.lean:89 *)
Theorem CL_Model_wscoped_shiftIter:
  !(d:num) (k:num) (e:CL_Expr).
    CL_Expr_WScoped (d + k) e ==> (!(m:num). CL_Expr_WScoped (d + m + k) (CL_Model_shiftIter d m e))
Proof
  rpt gen_tac >> disch_tac >> Induct_on `m` >-
    simp [CL_Model_shiftIter_def] >>
  `d + SUC m + k = d + m + k + 1` by decide_tac >>
  simp [CL_Model_shiftIter_def] >>
  irule CL_Expr_WScoped_of_wscopedB >>
  mp_tac (Q.SPECL [`d + m`, `CL_Model_shiftIter d m e`, `d + m + k`]
    CL_Expr_wscopedB_shiftFrom) >>
  `CL_Expr_wscopedB (d + m + k) (CL_Model_shiftIter d m e)` by
    metis_tac [CL_Expr_WScoped_to_wscopedB] >>
  simp [LESS_EQ_ADD]
QED

(* Lean: ConLeche.Model.denote_shiftIter  Model_Inductives_GenClsCall.lean:100 *)
Theorem CL_Model_denote_shiftIter:
  !(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (env:CL_Env) (phi:CL_Name -> num).
    (!(n:CL_Name) (psi:CL_Name -> num) (k:num). CL_Term_Term_liftN 1 (acval n psi) k = acval n psi) ==>
    (!(d:num) (k:num) (e:CL_Expr).
       CL_Expr_WScoped (d + k) e ==>
       (!(m:num).
          CL_Verify_denote acval env phi (d + m + k) (CL_Model_shiftIter d m e) =
            OPTION_MAP (\(x:CL_Term_Term). CL_Term_Term_liftN m x k)
              (CL_Verify_denote acval env phi (d + k) e)))
Proof
  rpt gen_tac >> disch_tac >> rpt gen_tac >> disch_tac >> Induct_on `m` >-
    (simp [CL_Model_shiftIter_def] >>
     Cases_on `CL_Verify_denote acval env phi (d + k) e` >>
     simp [CL_Term_Term_liftN_zero]) >>
  `CL_Expr_WScoped (d + m + k) (CL_Model_shiftIter d m e)` by
    metis_tac [CL_Model_wscoped_shiftIter] >>
  `d + SUC m + k = d + m + k + 1` by decide_tac >>
  `d + m + k - (d + m) = k` by decide_tac >>
  qpat_x_assum `!n psi k. _` (fn th =>
    mp_tac (Q.SPECL [`d + m`, `CL_Model_shiftIter d m e`, `d + m + k`]
      (MATCH_MP (Q.SPECL [`env`, `phi`, `acval`] CL_Verify_denote_shiftFrom) th))) >>
  simp [CL_Model_shiftIter_def, LESS_EQ_ADD] >>
  Cases_on `CL_Verify_denote acval env phi (d + k) e` >>
  simp [CL_Term_Term_liftN_liftN, ADD1, ADD_COMM]
QED

(* Lean: ConLeche.Model.list_getElem_eq_getD  Model_Inductives_GenClsCall.lean:134 *)
Theorem CL_Model_list_getElem_eq_getD:
  !(l:'alpha list) (k:num). k < LENGTH l ==> (!(d:'alpha). EL k l = CL_List_getD l k d)
Proof
  simp [CL_List_getD_def, oEL_THM, CL_Option_getD_def]
QED

(* Lean: ConLeche.Model.shiftIter_fvar  Model_Inductives_GenClsCall.lean:138 *)
Theorem CL_Model_shiftIter_fvar:
  !(d:num) (k:num) (ty:CL_Expr) (m:num).
    CL_Model_shiftIter d m (CL_Expr_fvar (d + k) ty) = CL_Expr_fvar (d + m + k) (CL_Model_shiftIter d m ty)
Proof
  Induct_on `m` >>
  simp [CL_Model_shiftIter_def, CL_Expr_shiftFrom_def, LESS_EQ_ADD] >>
  decide_tac
QED
