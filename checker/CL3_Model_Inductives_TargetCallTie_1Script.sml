Theory CL3_Model_Inductives_TargetCallTie_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Prelude CLT_Kernel_Expr
  CLT3_Kernel_Inductives_Positivity CLT_Kernel_Name CLT_Verify_Shift CL_Verify_Subst_1 CLT_Kernel_ExprOps
  CL3_Kernel_Inductives_Positivity_1 CL3_Verify_SubstFvars_1 CL3_Verify_SubstFvars_2 CL3_Verify_SubstFvars_3
  CL3_Verify_Inductives_HoleImg_1 CL3_Verify_Inductives_NestCallSyn_1 CL3_Verify_Inductives_NestCallSyn_2
  CL3_Kernel_Inductives_FieldTele_1 CL3_Kernel_Inductives_FieldTele_2 CL3_Kernel_Inductives_FieldTele_3
  CL3_Verify_Subst_1 CL3_Verify_Subst_2 CL3_Verify_Subst_3 CL3_Verify_Subst_4 CL3_Verify_Subst_5
  CL3_Verify_Subst_6
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.callSubst  Model_Inductives_TargetCallTie.lean:28 *)
Definition CL_Model_callSubst_def:
  (CL_Model_callSubst : CL_NestCtx -> CL_NestHole list -> CL_Expr list -> num -> CL_Expr) (ctx:CL_NestCtx)
    (prog:CL_NestHole list)
    (fvsF:CL_Expr list)
    (v:num) =
    if v < ctx.nP then
      CL_Expr_fvar v (CL_Expr_sort CL_Level_zero)
    else if v < CL_NestCtx_hiAt ctx (LENGTH prog) then
      CL_Option_getD (CL_nestHoleImg ctx prog v) CL_instInhabitedExpr
    else
      CL_Option_getD (oEL (v - CL_NestCtx_hiAt ctx (LENGTH prog)) fvsF) CL_instInhabitedExpr
End

(* Lean: ConLeche.Model.dom_erasedEq_callSubst  Model_Inductives_TargetCallTie.lean:37 *)
Theorem CL_Model_dom_erasedEq_callSubst:
  !(ctx:CL_NestCtx) (prog:CL_NestHole list) (fvsF:CL_Expr list) (i:num) (B:num).
    i <= LENGTH fvsF ==>
    (!(nd:CL_Expr).
       CL_Expr_fvarsBelow (CL_NestCtx_hiAt ctx (LENGTH prog) + i) nd ==>
       CL_Expr_ErasedEq
         (CL_Expr_replaceFVars
            (CL_extendF (CL_nestHoleImg ctx prog) (CL_NestCtx_hiAt ctx (LENGTH prog)) (TAKE i fvsF))
            nd)
         (CL_Expr_substFvars (CL_NestCtx_hiAt ctx (LENGTH prog) + i) B (CL_Model_callSubst ctx prog fvsF) nd))
Proof
  rpt gen_tac >> strip_tac >>
  match_mp_tac CL_Expr_replaceFVars_erasedEq_substFvars >>
  rpt strip_tac >>
  simp [CL_extendF_def, CL_Model_callSubst_def, LENGTH_TAKE_EQ] >>
  Cases_on `v < ctx.nP`
  >- (`v < CL_NestCtx_hiAt ctx (LENGTH prog)` by
        (fs [CL_NestCtx_hiAt_def] >> numLib.ARITH_TAC) >>
      simp [CL_nestHoleImg_lt_nP, CL_Option_getD_def, CL_Expr_ErasedEq_def]) >>
  Cases_on `v < CL_NestCtx_hiAt ctx (LENGTH prog)`
  >- (`ctx.nP <= v` by fs [GSYM NOT_LESS] >>
      drule_all CL_nestHoleImg_hole >> strip_tac >>
      simp [CL_Option_getD_def, CL_Expr_ErasedEq_rfl]) >>
  `CL_NestCtx_hiAt ctx (LENGTH prog) <= v` by fs [GSYM NOT_LESS] >>
  `v - CL_NestCtx_hiAt ctx (LENGTH prog) < i` by
    (rpt (pop_assum mp_tac) >> numLib.ARITH_TAC) >>
  `v - CL_NestCtx_hiAt ctx (LENGTH prog) < LENGTH fvsF` by
    (rpt (pop_assum mp_tac) >> numLib.ARITH_TAC) >>
  simp [oEL_THM, LENGTH_TAKE_EQ, EL_TAKE,
        CL_Option_getD_def, CL_Expr_ErasedEq_rfl]
QED

(* Lean: ConLeche.Model.NotPi  Model_Inductives_TargetCallTie.lean:63 *)
Definition CL_Model_NotPi_def:
  (CL_Model_NotPi : CL_Expr -> bool) (e:CL_Expr) <=> !(a:CL_Expr) (b:CL_Expr). e <> CL_Expr_forallE a b
End

(* Lean: ConLeche.Model.ErasedEq.notPi  Model_Inductives_TargetCallTie.lean:66 *)
Theorem CL_Model_ErasedEq_notPi:
  !(x:CL_Expr) (y:CL_Expr). CL_Expr_ErasedEq x y ==> CL_Model_NotPi y ==> CL_Model_NotPi x
Proof
  simp [CL_Model_NotPi_def] >> rpt gen_tac >> strip_tac >>
  strip_tac >> rpt gen_tac >> strip_tac >> gvs [] >>
  Cases_on `y` >> gvs [CL_Expr_ErasedEq_def]
QED

(* Lean: ConLeche.Model.mkPisOf_length_of_erasedEq  Model_Inductives_TargetCallTie.lean:73 *)
Theorem CL_Model_mkPisOf_length_of_erasedEq:
  !(t1:CL_Expr list) (t2:CL_Expr list) (X1:CL_Expr) (X2:CL_Expr).
    CL_Model_NotPi X1 ==>
    CL_Model_NotPi X2 ==>
    CL_Expr_ErasedEq (CL_Expr_mkPisOf t1 X1) (CL_Expr_mkPisOf t2 X2) ==>
    LENGTH t1 = LENGTH t2
Proof
  Induct_on `t1` >> Cases_on `t2` >> simp [CL_Expr_mkPisOf_def] >>
  rpt strip_tac
  >- (Cases_on `X1` >> gvs [CL_Expr_ErasedEq_def, CL_Model_NotPi_def])
  >- (Cases_on `X2` >> gvs [CL_Expr_ErasedEq_def, CL_Model_NotPi_def]) >>
  fs [CL_Expr_ErasedEq_def] >> metis_tac []
QED

(* Lean: ConLeche.Model.callSubst_notPi  Model_Inductives_TargetCallTie.lean:92 *)
Theorem CL_Model_callSubst_notPi:
  !(ctx:CL_NestCtx) (prog:CL_NestHole list) (fvsF:CL_Expr list).
    (!(x:CL_Expr). MEM x fvsF ==> (?(j:num) (ty:CL_Expr). x = CL_Expr_fvar j ty)) ==>
    (!(i:num).
       i <= LENGTH fvsF ==>
       (!(v:num).
          v < CL_NestCtx_hiAt ctx (LENGTH prog) + i ==> CL_Model_NotPi (CL_Model_callSubst ctx prog fvsF v)))
Proof
  rpt strip_tac >> simp [CL_Model_callSubst_def] >>
  Cases_on `v < ctx.nP` >> simp [CL_Model_NotPi_def] >>
  Cases_on `v < CL_NestCtx_hiAt ctx (LENGTH prog)`
  >- (`ctx.nP <= v` by fs [GSYM NOT_LESS] >>
      drule_all CL_nestHoleImg_hole >> strip_tac >>
      drule CL_nestHoleImg_spine >> strip_tac >>
      simp [CL_Option_getD_def, CL_Expr_mkAppN_ne_forallE]) >>
  `CL_NestCtx_hiAt ctx (LENGTH prog) <= v` by fs [GSYM NOT_LESS] >>
  `v - CL_NestCtx_hiAt ctx (LENGTH prog) < LENGTH fvsF` by
    (qpat_x_assum `!x. MEM x fvsF ==> _` kall_tac >>
     rpt (pop_assum mp_tac) >> numLib.ARITH_TAC) >>
  simp [oEL_THM, CL_Option_getD_def] >>
  `MEM (EL (v - CL_NestCtx_hiAt ctx (LENGTH prog)) fvsF) fvsF` by simp [EL_MEM] >>
  res_tac >> simp []
QED

(* Lean: ConLeche.Model.substFvars_notPi  Model_Inductives_TargetCallTie.lean:111 *)
Theorem CL_Model_substFvars_notPi:
  !(b:num) (D:num) (s:num -> CL_Expr).
    (!(v:num). v < b ==> CL_Model_NotPi (s v)) ==>
    (!(X:CL_Expr). CL_Model_NotPi X ==> CL_Model_NotPi (CL_Expr_substFvars b D s X))
Proof
  rpt strip_tac >> Cases_on `X` >>
  fs [CL_Model_NotPi_def, CL_Expr_substFvars_def] >>
  TRY (IF_CASES_TAC >> fs []) >> metis_tac []
QED

(* Lean: ConLeche.Model.callTie  Model_Inductives_TargetCallTie.lean:122 *)
Theorem CL_Model_callTie:
  !(ctx:CL_NestCtx) (prog:CL_NestHole list) (fvsF:CL_Expr list) (i:num) (B:num).
    (!(x:CL_Expr). MEM x fvsF ==> (?(j:num) (ty:CL_Expr). x = CL_Expr_fvar j ty)) ==>
    i <= LENGTH fvsF ==>
    (!(nd:CL_Expr).
       CL_Expr_fvarsBelow (CL_NestCtx_hiAt ctx (LENGTH prog) + i) nd ==>
       (!(tele:CL_Expr list) (teleW:CL_Expr list) (majDom:CL_Expr) (leafC:CL_Expr).
          CL_Expr_ErasedEq
            (CL_Expr_replaceFVars
               (CL_extendF (CL_nestHoleImg ctx prog) (CL_NestCtx_hiAt ctx (LENGTH prog)) (TAKE i fvsF))
               nd)
            (CL_Expr_mkPisOf tele majDom) ==>
          nd = CL_Expr_mkPisOf teleW leafC ==>
          CL_Model_NotPi majDom ==>
          CL_Model_NotPi leafC ==>
          LENGTH tele = LENGTH teleW /\
          (!(l:num) (p:CL_Expr) (p':CL_Expr).
             oEL l tele = SOME p ==>
             oEL l teleW = SOME p' ==>
             CL_Expr_ErasedEq p
               (CL_Expr_substFvars (CL_NestCtx_hiAt ctx (LENGTH prog) + i) B
                  (CL_Model_callSubst ctx prog fvsF)
                  p')) /\
          CL_Expr_ErasedEq majDom
            (CL_Expr_substFvars (CL_NestCtx_hiAt ctx (LENGTH prog) + i) B (CL_Model_callSubst ctx prog fvsF)
               leafC)))
Proof
  rpt strip_tac >>
  qabbrev_tac `g = CL_extendF (CL_nestHoleImg ctx prog)
                    (CL_NestCtx_hiAt ctx (LENGTH prog)) (TAKE i fvsF)` >>
  qabbrev_tac `f = CL_Expr_substFvars (CL_NestCtx_hiAt ctx (LENGTH prog) + i)
                    B (CL_Model_callSubst ctx prog fvsF)` >>
  `CL_Expr_ErasedEq (CL_Expr_replaceFVars g nd) (f nd)` by
    (unabbrev_all_tac >> irule CL_Model_dom_erasedEq_callSubst >> simp []) >>
  `CL_Expr_ErasedEq (CL_Expr_mkPisOf tele majDom) (f nd)` by
    metis_tac [CL_Expr_ErasedEq_symm, CL_Expr_ErasedEq_trans] >>
  `f nd = CL_Expr_mkPisOf (MAP f teleW) (f leafC)` by
    (unabbrev_all_tac >> simp [CL_Expr_substFvars_mkPisOf]) >>
  `CL_Expr_ErasedEq (CL_Expr_mkPisOf tele majDom)
     (CL_Expr_mkPisOf (MAP f teleW) (f leafC))` by fs [] >>
  `CL_Model_NotPi (f leafC)` by
    (unabbrev_all_tac >> irule CL_Model_substFvars_notPi >>
     metis_tac [CL_Model_callSubst_notPi]) >>
  `LENGTH tele = LENGTH (MAP f teleW)` by
    metis_tac [CL_Model_mkPisOf_length_of_erasedEq] >>
  qspecl_then [`tele`, `MAP f teleW`, `majDom`, `f leafC`]
    mp_tac CL_Expr_ErasedEq_mkPisOf_inv >> simp [] >> strip_tac >>
  `oEL l (MAP f teleW) = SOME (f p')` by fs [oEL_EQ_EL, EL_MAP] >>
  metis_tac []
QED
