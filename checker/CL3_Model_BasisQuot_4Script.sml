Theory CL3_Model_BasisQuot_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL_Semantics_Interp_1 CLT_Term_Syntax CLT_Semantics_Interp CLT_Term_Subst CLT_SetTheory_Core
  CL_Semantics_Kit_1 CLT_SetTheory_Derive_Univ CLT_SetTheory_Derive_Quot CLT_SetModel_Ops
  CLT_SetTheory_Derive_Graphs CL_SetModel_Ops_3 CLT_Semantics_WellDenoted CL_SetTheory_Derive_Univ_1
  CLT_SetTheory_Derive_TypeU CLT_SetModel_Value CLT_Term_Const CL_Semantics_WellDenoted_1 CL_SetModel_Ops_2
  CL_Verify_Denote_1 CLT_Kernel_Basis_Quot CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Basis CLT_Kernel_Name
  CLT_Kernel_ExprOps CLT_Kernel_Basis_Names CLT_Model_Env_EnvModel CLT_Verify_EnvPreds CLT_Verify_Denote
  CLT_SetTheory_Derive_Pt CLT_Model_Currency CL_SetTheory_Derive_Graphs_1 CL3_Model_BasisTypeOk_1
  CL3_SetModel_Value_1 CL3_SetModel_Value_2 CL3_SetModel_Value_3 CL3_SetModel_Value_4 CL3_Semantics_BasisType_1
  CL3_Verify_Denote_Install_1 CL3_Verify_Denote_Install_2 CL3_Model_BasisQuot_1 CL3_Model_BasisQuot_2
  CL3_Model_BasisQuot_3 CL_Term_Subst_1 CLT_Kernel_Basis_Builder CLT_Kernel_Level CLT_Prelude
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem bq_cons_instE[local]:
  !x k y rho.
    CL_Semantics_cons x (CL_Semantics_instE k y rho) =
    CL_Semantics_instE (k + 1) y (CL_Semantics_cons x rho)
Proof
  rpt gen_tac >> simp [FUN_EQ_THM] >> qx_gen_tac `i` >> Cases_on `i` >>
  rw [CL_Semantics_instE_def, CL_Semantics_cons_def, GSYM ADD1] >>
  Cases_on `n` >> fs [CL_Semantics_cons_def]
QED

Theorem bq_shiftE_succ_cons[local]:
  !x k rho. CL_Semantics_shiftE (k + 1) 0 (CL_Semantics_cons x rho) =
            CL_Semantics_shiftE k 0 rho
Proof
  simp [CL_Semantics_shiftE_def, CL_Semantics_cons_def, GSYM ADD1, ADD_CLAUSES]
QED

val bq_shift_steps = map (fn k =>
  SIMP_RULE (srw_ss()) [] (Q.SPEC k (Q.SPEC `x` bq_shiftE_succ_cons)))
  [`0`, `1`, `2`, `3`];
val bq_inst_steps = map (fn k => GSYM
  (SIMP_RULE (srw_ss()) [] (Q.SPEC k (Q.SPEC `x` bq_cons_instE))))
  [`0`, `1`, `2`, `3`];

Theorem cons_slots[local]:
  (!x rho. CL_Semantics_cons x rho 1 = rho 0) /\
  (!x rho. CL_Semantics_cons x rho 2 = rho 1) /\
  (!x rho. CL_Semantics_cons x rho 3 = rho 2)
Proof
  rpt conj_tac >> rpt gen_tac >| [
    CONV_TAC (LHS_CONV (ONCE_REWRITE_CONV [GSYM (EVAL ``SUC 0``)])),
    CONV_TAC (LHS_CONV (ONCE_REWRITE_CONV [GSYM (EVAL ``SUC 1``)])),
    CONV_TAC (LHS_CONV (ONCE_REWRITE_CONV [GSYM (EVAL ``SUC 2``)]))] >>
  REWRITE_TAC [CL_Semantics_cons_def]
QED

(* Lean: ConLeche.Model.interp_inst_cons1  Model_BasisQuot.lean:298 *)
Theorem CL_Model_interp_inst_cons1:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(e:CL_Term_Term) (a:CL_Term_Term) (x1:'V) (rho:num -> 'V).
       CL_Semantics_interp L (CL_Semantics_cons x1 rho) (CL_Term_Term_inst e a 1) =
         CL_Semantics_interp L (CL_Semantics_cons x1 (CL_Semantics_cons (CL_Semantics_interp L rho a) rho))
           e)
Proof
  rpt strip_tac >> simp (bq_shift_steps @ bq_inst_steps @
    [CL_Semantics_interp_inst, CL_Semantics_instE_zero, CL_Semantics_shiftE_zero, ETA_AX])
QED

(* Lean: ConLeche.Model.interp_inst_cons2  Model_BasisQuot.lean:311 *)
Theorem CL_Model_interp_inst_cons2:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(e:CL_Term_Term) (a:CL_Term_Term) (x1:'V) (x2:'V) (rho:num -> 'V).
       CL_Semantics_interp L (CL_Semantics_cons x2 (CL_Semantics_cons x1 rho)) (CL_Term_Term_inst e a 2) =
         CL_Semantics_interp L
           (CL_Semantics_cons x2 (CL_Semantics_cons x1 (CL_Semantics_cons (CL_Semantics_interp L rho a) rho)))
           e)
Proof
  rpt strip_tac >> simp (bq_shift_steps @ bq_inst_steps @
    [CL_Semantics_interp_inst, CL_Semantics_instE_zero, CL_Semantics_shiftE_zero, ETA_AX])
QED

(* Lean: ConLeche.Model.interp_inst_cons3  Model_BasisQuot.lean:325 *)
Theorem CL_Model_interp_inst_cons3:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(e:CL_Term_Term) (a:CL_Term_Term) (x1:'V) (x2:'V) (x3:'V) (rho:num -> 'V).
       CL_Semantics_interp L (CL_Semantics_cons x3 (CL_Semantics_cons x2 (CL_Semantics_cons x1 rho)))
         (CL_Term_Term_inst e a 3) =
         CL_Semantics_interp L
           (CL_Semantics_cons x3
              (CL_Semantics_cons x2
                 (CL_Semantics_cons x1 (CL_Semantics_cons (CL_Semantics_interp L rho a) rho))))
           e)
Proof
  rpt strip_tac >> simp (bq_shift_steps @ bq_inst_steps @
    [CL_Semantics_interp_inst, CL_Semantics_instE_zero, CL_Semantics_shiftE_zero, ETA_AX])
QED

(* Lean: ConLeche.Model.interp_inst_cons4  Model_BasisQuot.lean:341 *)
Theorem CL_Model_interp_inst_cons4:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(e:CL_Term_Term) (a:CL_Term_Term) (x1:'V) (x2:'V) (x3:'V) (x4:'V) (rho:num -> 'V).
       CL_Semantics_interp L
         (CL_Semantics_cons x4 (CL_Semantics_cons x3 (CL_Semantics_cons x2 (CL_Semantics_cons x1 rho))))
         (CL_Term_Term_inst e a 4) =
         CL_Semantics_interp L
           (CL_Semantics_cons x4
              (CL_Semantics_cons x3
                 (CL_Semantics_cons x2
                    (CL_Semantics_cons x1 (CL_Semantics_cons (CL_Semantics_interp L rho a) rho)))))
           e)
Proof
  rpt strip_tac >> simp (bq_shift_steps @ bq_inst_steps @
    [CL_Semantics_interp_inst, CL_Semantics_instE_zero, CL_Semantics_shiftE_zero, ETA_AX])
QED

(* Lean: ConLeche.Model.quotApp  Model_BasisQuot.lean:368 *)
Definition CL_Model_quotApp_def:
  (CL_Model_quotApp : num -> num -> num -> CL_Term_Term) (u:num) (i:num) (j:num) =
    CL_Term_Term_app (CL_Term_Term_app (CL_Term_Term_const CL_Term_BConst_quot [u]) (CL_Term_Term_bvar i))
      (CL_Term_Term_bvar j)
End

(* Lean: ConLeche.Model.quotMkApp  Model_BasisQuot.lean:372 *)
Definition CL_Model_quotMkApp_def:
  (CL_Model_quotMkApp : num -> num -> num -> num -> CL_Term_Term) (u:num) (i:num) (j:num) (k:num) =
    CL_Term_Term_app
      (CL_Term_Term_app
         (CL_Term_Term_app (CL_Term_Term_const CL_Term_BConst_quotMk [u]) (CL_Term_Term_bvar i))
         (CL_Term_Term_bvar j))
      (CL_Term_Term_bvar k)
End

(* Lean: ConLeche.Model.quotIndMotiveTy  Model_BasisQuot.lean:376 *)
Definition CL_Model_quotIndMotiveTy_def:
  (CL_Model_quotIndMotiveTy : num -> CL_Term_Term) (u:num) =
    CL_Term_Term_pi (CL_Model_quotApp u 1 0) (CL_Term_Term_sort 0)
End

(* Lean: ConLeche.Model.quotIndMinorTy  Model_BasisQuot.lean:380 *)
Definition CL_Model_quotIndMinorTy_def:
  (CL_Model_quotIndMinorTy : num -> CL_Term_Term) (u:num) =
    CL_Term_Term_pi (CL_Term_Term_bvar 2)
      (CL_Term_Term_app (CL_Term_Term_bvar 1) (CL_Model_quotMkApp u 3 2 0))
End

(* Lean: ConLeche.Model.quotIndMotiveSpace  Model_BasisQuot.lean:384 *)
Definition CL_Model_quotIndMotiveSpace_def:
  (CL_Model_quotIndMotiveSpace : 'V CL_SetTheory_ops -> num -> 'V -> 'V -> 'V) (L:'V CL_SetTheory_ops)
    (u:num)
    (Aset:'V)
    (R:'V) =
    CL_SetModel_piV L (CL_SetTheory_quotSet L u Aset R) (\(x:'V). CL_SetTheory_univ L 0)
End

(* Lean: ConLeche.Model.quotIndMinorSpace  Model_BasisQuot.lean:389 *)
Definition CL_Model_quotIndMinorSpace_def:
  (CL_Model_quotIndMinorSpace : 'V CL_SetTheory_ops -> num -> 'V -> 'V -> 'V -> 'V) (L:'V CL_SetTheory_ops)
    (u:num)
    (Aset:'V)
    (R:'V)
    (M:'V) =
    CL_SetModel_piV L Aset (\(a:'V). CL_SetTheory_app L M (CL_SetTheory_quotClass L u Aset R a))
End

(* Lean: ConLeche.Model.quotRelTy_wellDenoted  Model_BasisQuot.lean:401 *)
Theorem CL_Model_quotRelTy_wellDenoted:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(rho:num -> 'V). CL_SetTheory_IsTy L (rho 0) ==> CL_Semantics_WellDenoted L rho CL_Model_quotRelTy)
Proof
  rpt strip_tac >> simp [CL_Model_quotRelTy_def, CL_Semantics_WellDenoted_def,
    CL_Semantics_interp_def, CL_Semantics_cons_def, cons_slots,
    CL_SetTheory_IsTy_univ, CL_SetModel_IsTy_piV]
QED

(* Lean: ConLeche.Model.quotApp_data  Model_BasisQuot.lean:407 *)
Theorem CL_Model_quotApp_data:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(u:num) (i:num) (j:num) (rho:num -> 'V) (Aset:'V) (R:'V).
       rho i = Aset ==>
       rho j = R ==>
       L.Mem Aset (CL_SetTheory_univ L u) ==>
       L.Mem R (CL_SetModel_relSpace L Aset) ==>
       CL_Semantics_WellDenoted L rho (CL_Model_quotApp u i j) /\
       CL_Semantics_interp L rho (CL_Model_quotApp u i j) = CL_SetTheory_quotSet L u Aset R)
Proof
  rpt strip_tac >> simp [CL_Model_quotApp_def, CL_Semantics_WellDenoted_def,
    CL_Semantics_interp_def] >>
  rpt conj_tac
  >- (qspecl_then [`CL_Term_BConst_quot`, `[u]`, `rho`, `CL_Term_Term_sort u`, `CL_Term_Term_pi (CL_Semantics_relAV (CL_Term_Term_bvar 0)) (CL_Term_Term_sort u)`] mp_tac (UNDISCH (Q.SPEC `L` CL_Model_bconst_appliesTo)) >>
      simp [CL_Semantics_BConst_typeAV_def, CL_Term_lv_def, CL_List_getD_def,
        oEL_def, CL_Option_getD_def, CL_Semantics_interp_def, CL_SetTheory_IsTy_univ] >>
      metis_tac [])
  >- (qspecl_then [`CL_Term_BConst_quot`, `[u]`, `rho`, `CL_Term_Term_sort u`, `CL_Semantics_relAV (CL_Term_Term_bvar 0)`, `CL_Term_Term_sort u`] mp_tac (UNDISCH (Q.SPEC `L` CL_Model_bconst_appliesTo_2)) >>
      simp [CL_Semantics_BConst_typeAV_def, CL_Term_lv_def, CL_List_getD_def,
        oEL_def, CL_Option_getD_def, CL_Semantics_interp_def, CL_Model_relAV_interp,
        CL_Model_IsTy_relSpace] >> metis_tac [])
  >> simp [CL_SetModel_bval_def, CL_Term_lv_def, CL_List_getD_def,
      oEL_def, CL_Option_getD_def, CL_SetModel_quotV_app]
QED

(* Lean: ConLeche.Model.quotMkApp_data  Model_BasisQuot.lean:438 *)
Theorem CL_Model_quotMkApp_data:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(u:num) (i:num) (j:num) (k:num) (rho:num -> 'V) (Aset:'V) (R:'V) (a:'V).
       rho i = Aset ==>
       rho j = R ==>
       rho k = a ==>
       L.Mem Aset (CL_SetTheory_univ L u) ==>
       L.Mem R (CL_SetModel_relSpace L Aset) ==>
       L.Mem a Aset ==>
       CL_Semantics_WellDenoted L rho (CL_Model_quotMkApp u i j k) /\
       CL_Semantics_interp L rho (CL_Model_quotMkApp u i j k) = CL_SetTheory_quotClass L u Aset R a)
Proof
  rpt strip_tac >> simp [CL_Model_quotMkApp_def, CL_Semantics_WellDenoted_def,
    CL_Semantics_interp_def] >>
  rpt conj_tac
  >- (qspecl_then [`CL_Term_BConst_quotMk`, `[u]`, `rho`, `CL_Term_Term_sort u`, `CL_Term_Term_pi (CL_Semantics_relAV (CL_Term_Term_bvar 0)) (CL_Term_Term_pi (CL_Term_Term_bvar 1) (CL_Semantics_quotAV u (CL_Term_Term_bvar 2) (CL_Term_Term_bvar 1)))`] mp_tac (UNDISCH (Q.SPEC `L` CL_Model_bconst_appliesTo)) >>
      simp [CL_Semantics_BConst_typeAV_def, CL_Term_lv_def, CL_List_getD_def,
        oEL_def, CL_Option_getD_def, CL_Semantics_interp_def, CL_SetTheory_IsTy_univ] >>
      metis_tac [])
  >- (qspecl_then [`CL_Term_BConst_quotMk`, `[u]`, `rho`, `CL_Term_Term_sort u`, `CL_Semantics_relAV (CL_Term_Term_bvar 0)`, `CL_Term_Term_pi (CL_Term_Term_bvar 1) (CL_Semantics_quotAV u (CL_Term_Term_bvar 2) (CL_Term_Term_bvar 1))`] mp_tac (UNDISCH (Q.SPEC `L` CL_Model_bconst_appliesTo_2)) >>
      simp [CL_Semantics_BConst_typeAV_def, CL_Term_lv_def, CL_List_getD_def,
        oEL_def, CL_Option_getD_def, CL_Semantics_interp_def, CL_Model_relAV_interp,
        CL_Model_IsTy_relSpace] >> metis_tac [])
  >- (qspecl_then [`CL_Term_BConst_quotMk`, `[u]`, `rho`, `CL_Term_Term_sort u`, `CL_Semantics_relAV (CL_Term_Term_bvar 0)`, `CL_Term_Term_bvar 1`, `CL_Semantics_quotAV u (CL_Term_Term_bvar 2) (CL_Term_Term_bvar 1)`] mp_tac (UNDISCH (Q.SPEC `L` CL_Model_bconst_appliesTo_3)) >>
      simp [CL_Semantics_BConst_typeAV_def, CL_Term_lv_def, CL_List_getD_def,
        oEL_def, CL_Option_getD_def, CL_Semantics_interp_def, CL_Model_relAV_interp,
        CL_Semantics_cons_def, cons_slots] >>
      metis_tac [CL_SetTheory_IsTy_of_mem_univ])
  >> simp [CL_SetModel_bval_def, CL_Term_lv_def, CL_List_getD_def,
      oEL_def, CL_Option_getD_def, CL_SetModel_quotMkV_app]
QED

(* Lean: ConLeche.Model.quotIndMotiveTy_interp  Model_BasisQuot.lean:483 *)
Theorem CL_Model_quotIndMotiveTy_interp:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(u:num) (Aset:'V) (R:'V) (rho:num -> 'V).
       L.Mem Aset (CL_SetTheory_univ L u) ==>
       L.Mem R (CL_SetModel_relSpace L Aset) ==>
       CL_Semantics_interp L (CL_Semantics_cons R (CL_Semantics_cons Aset rho)) (CL_Model_quotIndMotiveTy u) =
         CL_Model_quotIndMotiveSpace L u Aset R)
Proof
  rpt strip_tac >>
  qspecl_then [`u`, `1`, `0`, `CL_Semantics_cons R (CL_Semantics_cons Aset rho)`,
    `Aset`, `R`] mp_tac (UNDISCH (Q.SPEC `L` CL_Model_quotApp_data)) >>
  simp [cons_slots, CL_Semantics_cons_def] >> strip_tac >>
  simp [CL_Model_quotIndMotiveTy_def, CL_Model_quotIndMotiveSpace_def,
    CL_Semantics_interp_def]
QED

(* Lean: ConLeche.Model.quotIndMinorTy_interp  Model_BasisQuot.lean:492 *)
Theorem CL_Model_quotIndMinorTy_interp:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(u:num) (Aset:'V) (R:'V) (M:'V) (rho:num -> 'V).
       L.Mem Aset (CL_SetTheory_univ L u) ==>
       L.Mem R (CL_SetModel_relSpace L Aset) ==>
       CL_Semantics_interp L (CL_Semantics_cons M (CL_Semantics_cons R (CL_Semantics_cons Aset rho)))
         (CL_Model_quotIndMinorTy u) =
         CL_Model_quotIndMinorSpace L u Aset R M)
Proof
  rpt strip_tac >>
  simp [CL_Model_quotIndMinorTy_def, CL_Model_quotIndMinorSpace_def,
    CL_Semantics_interp_def, CL_Semantics_cons_def, cons_slots] >>
  irule CL_SetModel_piV_congr >> simp [] >>
  rpt strip_tac >>
  qspecl_then [`u`, `3`, `2`, `0`,
    `CL_Semantics_cons x (CL_Semantics_cons M (CL_Semantics_cons R (CL_Semantics_cons Aset rho)))`,
    `Aset`, `R`, `x`] mp_tac (UNDISCH (Q.SPEC `L` CL_Model_quotMkApp_data)) >>
  simp [CL_Semantics_cons_def, cons_slots]
QED

(* Lean: ConLeche.Model.quotIndTy  Model_BasisQuot.lean:508 *)
Definition CL_Model_quotIndTy_def:
  (CL_Model_quotIndTy : num -> CL_Term_Term) (u:num) =
    CL_Term_Term_pi (CL_Term_Term_sort u)
      (CL_Term_Term_pi CL_Model_quotRelTy
         (CL_Term_Term_pi (CL_Model_quotIndMotiveTy u)
            (CL_Term_Term_pi (CL_Model_quotIndMinorTy u)
               (CL_Term_Term_pi (CL_Model_quotApp u 3 2)
                  (CL_Term_Term_app (CL_Term_Term_bvar 2) (CL_Term_Term_bvar 0))))))
End

Theorem quotIndA_type_expr[local]:
  (CL_ConstantInfo_toConstantVal CL_quotIndA).type =
    CL_Expr_forallE (CL_Expr_sort (CL_Level_param CL_uN))
      (CL_Expr_forallE CL_quotRel
        (CL_Expr_forallE CL_quotIndMotive
          (CL_Expr_forallE CL_quotIndMk
            (CL_Expr_forallE
              (CL_Expr_app (CL_Expr_app (CL_Expr_const CL_quotName [CL_Level_param CL_uN])
                (CL_Expr_bvar 3)) (CL_Expr_bvar 2))
              (CL_Expr_app (CL_Expr_bvar 2) (CL_Expr_bvar 0))))))
Proof
  simp [CL_quotIndA_def, CL_ConstantInfo_toConstantVal_def, CL_BasisDSL_piI_def,
    CL_BasisDSL_pi_def, CL_BasisDSL_srt_def, CL_BasisDSL_u_def, CL_BasisDSL_uN_def,
    CL_BasisDSL_bn_def, CL_uN_def, CL_BasisDSL_ap2_def, CL_BasisDSL_cnst_def,
    CL_BasisDSL_bv_def]
QED

Theorem bq_quot_level[local]:
  CL_BasisDSL_u = CL_Level_param CL_uN
Proof
  simp [CL_BasisDSL_u_def, CL_BasisDSL_uN_def, CL_BasisDSL_bn_def, CL_uN_def]
QED

(* Lean: ConLeche.Model.denote_quotIndA_type  Model_BasisQuot.lean:516 *)
Theorem CL_Model_denote_quotIndA_type:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(A:(CL_Name -> num) -> CL_Term_Term) (q:CL_Name) (x:CL_Name) (psi:CL_Name -> num).
          CL_Env_findQ env CL_quotName = SOME (CL_ConstantInfo_atLps CL_quotA [q]) ==>
          CL_Env_findQ env CL_quotMkName = SOME (CL_ConstantInfo_atLps CL_quotMkA [x]) ==>
          CL_Verify_denote (CL_Verify_acvalWith m (CL_ConstantInfo_name CL_quotIndA) A)
            <| consts := (CL_quotIndA :: env.consts) ; tables := env.tables |>
            psi
            0
            (CL_ConstantInfo_toConstantVal CL_quotIndA).type =
            SOME (CL_Model_quotIndTy (psi CL_uN))))
Proof
  rpt strip_tac >>
  `CL_ConstantInfo_name CL_quotIndA <> CL_quotName /\
   CL_ConstantInfo_name CL_quotIndA <> CL_quotMkName` by EVAL_TAC >>
  `!d. CL_Verify_denote (CL_Verify_acvalWith m (CL_ConstantInfo_name CL_quotIndA) A)
      <| consts := CL_quotIndA :: env.consts; tables := env.tables |> psi d
      (CL_Expr_const CL_quotName [CL_Level_param CL_uN]) =
      SOME (CL_Term_Term_const CL_Term_BConst_quot [psi CL_uN])` by
    (mp_tac (Q.SPECL [`A`, `q`, `CL_quotIndA`, `psi`]
       (UNDISCH (Q.SPECL [`env`, `m`]
         (UNDISCH (Q.SPEC `L` CL_Model_denote_quotLeaf))))) >>
     simp [CL_Level_eval_def]) >>
  `!d. CL_Verify_denote (CL_Verify_acvalWith m (CL_ConstantInfo_name CL_quotIndA) A)
      <| consts := CL_quotIndA :: env.consts; tables := env.tables |> psi d
      (CL_Expr_const CL_quotMkName [CL_Level_param CL_uN]) =
      SOME (CL_Term_Term_const CL_Term_BConst_quotMk [psi CL_uN])` by
    (mp_tac (Q.SPECL [`A`, `x`, `CL_quotIndA`, `psi`]
       (UNDISCH (Q.SPECL [`env`, `m`]
         (UNDISCH (Q.SPEC `L` CL_Model_denote_quotMkLeaf))))) >>
     simp [CL_Level_eval_def]) >>
  simp [quotIndA_type_expr, CL_quotRel_def, CL_quotIndMotive_def, CL_quotIndMk_def,
    CL_BasisDSL_pi_def, CL_BasisDSL_piA_def, CL_BasisDSL_bv_def, CL_BasisDSL_prop_def,
    CL_BasisDSL_ap2_def, CL_BasisDSL_ap3_def, CL_BasisDSL_cnst_def, bq_quot_level,
    CL_Verify_denote_forallE, CL_Verify_denote_app, CL_Verify_denote_sort,
    CL_Verify_denote_fvar, CL_Expr_instantiate1_def, CL_Level_eval_def,
    CL_Model_quotIndTy_def, CL_Model_quotIndMotiveTy_def, CL_Model_quotIndMinorTy_def,
    CL_Model_quotRelTy_def, CL_Model_quotApp_def, CL_Model_quotMkApp_def]
QED

(* Lean: ConLeche.Model.quotIndA_reading_eq  Model_BasisQuot.lean:558 *)
Theorem CL_Model_quotIndA_reading_eq:
  !(psi:CL_Name -> num).
    CL_Model_quotIndTy (psi CL_uN) = CL_Semantics_BConst_typeAV CL_Term_BConst_quotInd [psi CL_uN]
Proof
  simp [CL_Model_quotIndTy_def, CL_Model_quotIndMinorTy_def, CL_Model_quotIndMotiveTy_def,
    CL_Model_quotRelTy_def, CL_Model_quotApp_def, CL_Model_quotMkApp_def,
    CL_Semantics_BConst_typeAV_def, CL_Semantics_relAV_def, CL_Semantics_quotAV_def,
    CL_Semantics_quotMkAV_def, CL_Term_Term_mkAppN_def, CL_Term_Term_lift_def,
    CL_Term_Term_liftN_def, CL_Term_lv_def, CL_List_getD_def, oEL_def, CL_Option_getD_def]
QED

(* Lean: ConLeche.Model.WellDenoted_lam_zero_pt  Model_BasisQuot.lean:568 *)
Theorem CL_Model_WellDenoted_lam_zero_pt:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(rho:num -> 'V) (Aa:CL_Term_Term) (b:CL_Term_Term).
       CL_Model_WellDenotedTy L rho Aa ==>
       (!(x:'V).
          L.Mem x (CL_Semantics_interp L rho Aa) ==> CL_Semantics_WellDenoted L (CL_Semantics_cons x rho) b) ==>
       (!(x:'V).
          L.Mem x (CL_Semantics_interp L rho Aa) ==>
          CL_Semantics_interp L (CL_Semantics_cons x rho) b = CL_SetTheory_pt L) ==>
       CL_Semantics_WellDenoted L rho (CL_Term_Term_lam Aa b) /\
       CL_Semantics_interp L rho (CL_Term_Term_lam Aa b) = CL_SetTheory_pt L)
Proof
  rpt strip_tac >> fs [CL_Model_WellDenotedTy_def, CL_Semantics_WellDenoted_lam,
    CL_Semantics_interp_def, CL_SetModel_lamV_eq_pt]
QED

(* Lean: ConLeche.Model.WellDenoted_app_pt  Model_BasisQuot.lean:579 *)
Theorem CL_Model_WellDenoted_app_pt:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(rho:num -> 'V) (f:CL_Term_Term) (a:CL_Term_Term).
       CL_Semantics_WellDenoted L rho f ==>
       CL_Semantics_interp L rho f = CL_SetTheory_pt L ==>
       CL_Semantics_WellDenoted L rho a ==>
       CL_Semantics_WellDenoted L rho (CL_Term_Term_app f a) /\
       CL_Semantics_interp L rho (CL_Term_Term_app f a) = CL_SetTheory_pt L)
Proof
  rpt strip_tac >> simp [CL_Semantics_WellDenoted_app, CL_Semantics_interp_def,
    CL_SetModel_appliesTo_pt, CL_SetTheory_app_pt]
QED
