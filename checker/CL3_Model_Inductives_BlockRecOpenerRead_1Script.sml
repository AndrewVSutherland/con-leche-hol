Theory CL3_Model_Inductives_BlockRecOpenerRead_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CL_Verify_Shift_1 CL_Kernel_ExprOps_1 CLT_Verify_Shift CL3_Model_Inductives_BlockRecRule_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem openerExtend_cons[local]:
  !d xs ty. CL_Model_FvarList d xs /\ CL_Expr_WScoped d ty ==>
    CL_Model_FvarList (d + 1) (CL_Expr_fvar d ty :: xs)
Proof
  PURE_REWRITE_TAC [CL_Model_FvarList_def] >>
  rpt gen_tac >> strip_tac >> rpt conj_tac
  >- simp [ADD1]
  >- (gen_tac >> Cases_on `j` >> disch_tac
      >- (qexists_tac `ty` >> simp [oEL_def]) >>
      rename1 `SUC k < d + 1` >>
      `k < d /\ d + 1 - 1 - SUC k = d - 1 - k` by intLib.ARITH_TAC >>
      `oEL (SUC k) (CL_Expr_fvar d ty :: xs) = oEL k xs` by simp [oEL_def] >>
      qpat_x_assum `!j. j < d ==> ?t. _` (qspec_then `k` mp_tac) >>
      PURE_ASM_REWRITE_TAC [IMP_CLAUSES])
  >- (gen_tac >> PURE_REWRITE_TAC [MEM] >> strip_tac
      >- simp [CL_Expr_WScoped_def] >>
      irule CL_Expr_WScoped_mono >> qexists_tac `d` >> simp [])
QED

(* Lean: ConLeche.Model.FvarList.openerExtend  Model_Inductives_BlockRecOpenerRead.lean:27 *)
Theorem CL_Model_FvarList_openerExtend:
  !(E:num) (r:num) (L:CL_Expr list) (fvs:CL_Expr list).
    CL_Model_FvarList E L ==>
    (!(j:num) (x:CL_Expr). oEL j fvs = SOME x ==> (?(ty:CL_Expr). x = CL_Expr_fvar (E + j) ty)) ==>
    (!(j:num) (x:CL_Expr). oEL j fvs = SOME x ==> CL_Expr_WScoped (E + j) (CL_Expr_fvarTypeD x)) ==>
    r <= LENGTH fvs ==>
    CL_Model_FvarList (E + r) (REVERSE (TAKE r fvs) ++ L)
Proof
  Induct_on `r` >- simp [] >>
  rpt gen_tac >> rpt disch_tac >>
  `r < LENGTH fvs /\ r <= LENGTH fvs` by intLib.ARITH_TAC >>
  `CL_Model_FvarList (E + r) (REVERSE (TAKE r fvs) ++ L)` by metis_tac [] >>
  `oEL r fvs = SOME (EL r fvs)` by simp [oEL_THM] >>
  `CL_Expr_WScoped (E + r) (CL_Expr_fvarTypeD (EL r fvs))` by metis_tac [] >>
  `?ty. EL r fvs = CL_Expr_fvar (E + r) ty` by metis_tac [] >>
  rename1 `EL r fvs = CL_Expr_fvar (E + r) ty` >>
  `CL_Expr_WScoped (E + r) ty` by
    (qpat_assum `EL r fvs = CL_Expr_fvar (E + r) ty` (fn eq =>
       qpat_assum `CL_Expr_WScoped (E + r) (CL_Expr_fvarTypeD (EL r fvs))`
         (ACCEPT_TAC o SIMP_RULE (srw_ss())
           [CL_Expr_fvarTypeD_def,
            DB.fetch "CLT3_Kernel_ExprOps" "CL_Expr_fvarTypeD_def"] o SUBS [eq]))) >>
  `TAKE (SUC r) fvs = SNOC (EL r fvs) (TAKE r fvs)` by
    (irule TAKE_SUC_BY_TAKE >> simp []) >>
  `E + SUC r = (E + r) + 1` by intLib.ARITH_TAC >>
  PURE_ASM_REWRITE_TAC [REVERSE_SNOC, APPEND] >>
  irule openerExtend_cons >> simp []
QED
