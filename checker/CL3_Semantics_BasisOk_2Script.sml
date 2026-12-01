Theory CL3_Semantics_BasisOk_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Prelude
  CLT_SetModel_Value CLT_SetTheory_Derive_Univ CLT_SetTheory_Derive_Graphs CL_SetTheory_Derive_Univ_1
  CLT_SetTheory_Derive_Quot CLT_SetTheory_Core CLT_SetTheory_Derive_TypeU CLT_Term_Syntax CL_SetModel_Ops_3
  CLT_Semantics_Interp CLT_Term_Const CLT_SetModel_Ops CLT_SetTheory_Derive_Pt CL_SetTheory_Basic_1
  CLT_Term_Subst CL_Term_Subst_1 CLT_SetTheory_Derive_Sigma CL_Semantics_Interp_1 CL_Semantics_Kit_1
  CL_Semantics_WellDenoted_1 CL_SetModel_Ops_2 CLT_Semantics_WellDenoted CL_SetModel_Ops_1 CLT_Verify_Denote
  CL3_SetModel_Value_1 CL3_SetModel_Value_2 CL3_SetModel_Value_3 CL3_SetModel_Value_4
  CL3_SetTheory_Derive_Quot_1 CL3_Semantics_BasisType_1 CL3_SetTheory_Derive_Pt_1 CL3_SetTheory_Derive_Univ_1
  CL3_SetTheory_Basic_1 CL3_Term_Const_1 CL3_SetModel_Ops_1 CL3_SetModel_Ops_2 CL3_SetTheory_Derive_Sigma_1
  CL3_SetTheory_Derive_Sigma_2 CL3_Semantics_BasisOk_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem basis_cons_num[local]:
  CL_Semantics_cons x rho 1 = rho 0 /\
  CL_Semantics_cons x rho 2 = rho 1 /\
  CL_Semantics_cons x rho 3 = rho 2 /\
  CL_Semantics_cons x rho 4 = rho 3 /\
  CL_Semantics_cons x rho 5 = rho 4
Proof
  CONV_TAC (DEPTH_CONV numLib.num_CONV) >> SIMP_TAC bool_ss [CL_Semantics_cons_def] >> simp []
QED

Theorem basis_lv_zero[local]:
  CL_Term_lv (u::us) 0 = u
Proof
  simp [CL_Term_lv_def, CL_List_getD_def, CL_Option_getD_def, oEL_def]
QED

Theorem basis_lv_one[local]:
  CL_Term_lv (u::v::us) 1 = v
Proof
  simp [CL_Term_lv_def, CL_List_getD_def, CL_Option_getD_def, oEL_def]
QED

fun basis_spec qs th = first_assum (fn h => qspecl_then qs mp_tac (MATCH_MP th h));

val basis_simp = [CL_SetModel_bval_def, CL_Semantics_BConst_typeAV_def,
  CL_Semantics_interp_def, CL_Semantics_cons_def, basis_cons_num,
  CL_Term_Term_mkAppN_def, CL_Term_Term_lift_def, CL_Term_Term_liftN_def,
  basis_lv_zero, basis_lv_one];

(* Lean: ConLeche.Semantics.IsTy_quotV_app  Semantics_BasisOk.lean:182 *)
Theorem CL_Semantics_IsTy_quotV_app:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(u:num) (A:'V) (R:'V).
       L.Mem A (CL_SetTheory_univ L u) ==>
       L.Mem R (CL_SetModel_relSpace L A) ==>
       CL_SetTheory_IsTy L (CL_SetTheory_app L (CL_SetTheory_app L (CL_SetModel_quotV L u) A) R))
Proof
  metis_tac [CL_SetModel_quotV_app, CL_SetTheory_IsTy_of_mem_univ,
             CL_SetTheory_quotSet_mem_univ]
QED

(* Lean: ConLeche.Semantics.bval_mem_quotMk  Semantics_BasisOk.lean:187 *)
Theorem CL_Semantics_bval_mem_quotMk:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(us:num list) (rho:num -> 'V).
       L.Mem (CL_SetModel_bval L CL_Term_BConst_quotMk us)
         (CL_Semantics_interp L rho (CL_Semantics_BConst_typeAV CL_Term_BConst_quotMk us)))
Proof
  rpt strip_tac >>
  simp (basis_simp @ [CL_Semantics_relAV_def, CL_Semantics_quotAV_def,
    GSYM CL_SetModel_relSpace_def, CL_SetModel_quotMkV_def]) >>
  ntac 2
    (irule CL_SetModel_lamV_mem >> simp [CL_SetModel_IsTy_piV] >> rpt strip_tac) >>
  irule CL_SetModel_lamV_mem >>
  simp [CL_Semantics_IsTy_quotV_app, CL_SetModel_quotV_app, CL_SetTheory_quotClass_mem] >>
  metis_tac [CL_SetTheory_IsTy_of_mem_univ, CL_SetTheory_quotSet_mem_univ]
QED

(* Lean: ConLeche.Semantics.bval_mem_quotLift  Semantics_BasisOk.lean:198 *)
Theorem CL_Semantics_bval_mem_quotLift:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(us:num list) (rho:num -> 'V).
       L.Mem (CL_SetModel_bval L CL_Term_BConst_quotLift us)
         (CL_Semantics_interp L rho (CL_Semantics_BConst_typeAV CL_Term_BConst_quotLift us)))
Proof
  rpt strip_tac >>
  simp (basis_simp @ [CL_Semantics_relAV_def, CL_Semantics_quotAV_def,
    GSYM CL_SetModel_relSpace_def, GSYM CL_SetModel_quotInvSpace_def,
    CL_SetModel_quotLiftV_def]) >>
  ntac 5
    (irule CL_SetModel_lamV_mem >> simp [CL_SetModel_IsTy_piV] >> rpt strip_tac) >>
  simp [CL_SetModel_quotV_app] >>
  irule CL_SetModel_quotLiftR_mem >>
  simp [] >> metis_tac [CL_SetTheory_IsTy_of_mem_univ]
QED

(* Lean: ConLeche.Semantics.pt_mem_piV_ty  Semantics_BasisOk.lean:219 *)
Theorem CL_Semantics_pt_mem_piV_ty:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(A:'V) (B:'V -> 'V).
       (!(x:'V). L.Mem x A ==> L.Mem (CL_SetTheory_pt L) (B x)) ==>
       (!(x:'V). L.Mem x A ==> CL_SetTheory_IsTy L (B x)) ==>
       L.Mem (CL_SetTheory_pt L) (CL_SetModel_piV L A B))
Proof
  rpt strip_tac >>
  `CL_SetModel_lamV L A (\x. CL_SetTheory_pt L) = CL_SetTheory_pt L` by
    (irule CL_SetModel_lamV_eq_pt >> simp []) >>
  `L.Mem (CL_SetModel_lamV L A (\x. CL_SetTheory_pt L)) (CL_SetModel_piV L A B)` by
    (irule CL_SetModel_lamV_mem >> simp []) >> metis_tac []
QED

(* Lean: ConLeche.Semantics.bval_mem_quotInd  Semantics_BasisOk.lean:226 *)
Theorem CL_Semantics_bval_mem_quotInd:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(us:num list) (rho:num -> 'V).
       L.Mem (CL_SetModel_bval L CL_Term_BConst_quotInd us)
         (CL_Semantics_interp L rho (CL_Semantics_BConst_typeAV CL_Term_BConst_quotInd us)))
Proof
  rpt strip_tac >>
  simp (basis_simp @ [CL_Semantics_relAV_def, CL_Semantics_quotAV_def,
    CL_Semantics_quotMkAV_def, GSYM CL_SetModel_relSpace_def]) >>
  ntac 4
    (irule CL_Semantics_pt_mem_piV_ty >> simp [CL_SetModel_IsTy_piV] >> rpt strip_tac) >>
  irule CL_Semantics_pt_mem_piV_ty >> simp [] >> conj_tac >> rpt strip_tac >>
  rename1 `L.Mem q (CL_SetTheory_app L (CL_SetTheory_app L (CL_SetModel_quotV L u) A) R)` >>
  rename1 `L.Mem M (CL_SetModel_piV L
    (CL_SetTheory_app L (CL_SetTheory_app L (CL_SetModel_quotV L u) A) R) _)` >>
  `L.Mem (CL_SetTheory_app L M q) (CL_SetTheory_univ L 0)` by
    (qspecl_then [`L`, `CL_SetTheory_app L (CL_SetTheory_app L (CL_SetModel_quotV L u) A) R`,
      `M`, `q`, `\x:'V. CL_SetTheory_univ L 0`] mp_tac CL_SetModel_app_mem_piV >> simp [])
  >- metis_tac [CL_SetTheory_IsTy_of_mem_univ] >>
  `?a. L.Mem a A /\ q = CL_SetTheory_quotClass L u A R a` by
    (basis_spec [`u`, `A`, `R`, `q`] CL_SetTheory_quotClass_surj >>
     metis_tac [CL_SetModel_quotV_app]) >>
  rename1 `L.Mem mi (CL_SetModel_piV L A (\b. CL_SetTheory_app L M
    (CL_SetTheory_app L (CL_SetTheory_app L
        (CL_SetTheory_app L (CL_SetModel_quotMkV L u) A) R) b)))` >>
  `L.Mem (CL_SetTheory_app L mi a) (CL_SetTheory_app L M q)` by
    (qspecl_then [`L`, `A`, `mi`, `a`,
      `\b. CL_SetTheory_app L M (CL_SetTheory_app L (CL_SetTheory_app L
        (CL_SetTheory_app L (CL_SetModel_quotMkV L u) A) R) b)`] mp_tac
       CL_SetModel_app_mem_piV >> simp [CL_SetModel_quotMkV_app]) >>
  metis_tac [CL_SetTheory_mem_univ_zero]
QED

(* Lean: ConLeche.Semantics.bval_mem_quotSound  Semantics_BasisOk.lean:243 *)
Theorem CL_Semantics_bval_mem_quotSound:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(us:num list) (rho:num -> 'V).
       L.Mem (CL_SetModel_bval L CL_Term_BConst_quotSound us)
         (CL_Semantics_interp L rho (CL_Semantics_BConst_typeAV CL_Term_BConst_quotSound us)))
Proof
  rpt strip_tac >>
  simp (basis_simp @ [CL_Semantics_relAV_def, CL_Semantics_quotMkAV_def,
    GSYM CL_SetModel_relSpace_def]) >>
  ntac 4
    (irule CL_Semantics_pt_mem_piV_ty >> simp [CL_SetModel_IsTy_piV] >> rpt strip_tac) >>
  irule CL_Semantics_pt_mem_piV_ty >> simp [CL_SetTheory_IsTy_eqv] >> rpt strip_tac >>
  simp [CL_SetModel_quotMkV_app] >>
  metis_tac [CL_SetTheory_quotSound, CL_SetTheory_pt_mem_eqv_self]
QED

Theorem basis_app_prop[local]:
  !(L:'V CL_SetTheory_ops) (A:'V) (B:'V) (f:'V).
    CL_SetTheory L ==> L.Mem B (CL_SetTheory_univ L 0) ==>
    L.Mem f (CL_SetModel_piV L A (\x. B)) ==>
    L.Mem (CL_SetTheory_pt L) A ==> L.Mem (CL_SetTheory_pt L) B
Proof
  rpt strip_tac >>
  `L.Mem (CL_SetTheory_app L f (CL_SetTheory_pt L)) B` by
    (qspecl_then [`L`, `A`, `f`, `CL_SetTheory_pt L`, `\x:'V. B`] mp_tac
       CL_SetModel_app_mem_piV >> simp []) >>
  metis_tac [CL_SetTheory_mem_univ_zero]
QED

(* Lean: ConLeche.Semantics.bval_mem_propext  Semantics_BasisOk.lean:258 *)
Theorem CL_Semantics_bval_mem_propext:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(us:num list) (rho:num -> 'V).
       L.Mem (CL_SetModel_bval L CL_Term_BConst_propext us)
         (CL_Semantics_interp L rho (CL_Semantics_BConst_typeAV CL_Term_BConst_propext us)))
Proof
  rpt strip_tac >> simp basis_simp >>
  ntac 3
    (irule CL_Semantics_pt_mem_piV_ty >> simp [CL_SetModel_IsTy_piV] >> rpt strip_tac) >>
  irule CL_Semantics_pt_mem_piV_ty >> simp [CL_SetTheory_IsTy_eqv] >> rpt strip_tac >>
  `x = x'` by
    (irule CL_SetTheory_prop_ext >> simp [] >> rpt strip_tac >>
     metis_tac [basis_app_prop]) >>
  simp [CL_SetTheory_pt_mem_eqv_self]
QED

(* Lean: ConLeche.Semantics.bval_mem_choice  Semantics_BasisOk.lean:277 *)
Theorem CL_Semantics_bval_mem_choice:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(us:num list) (rho:num -> 'V).
       L.Mem (CL_SetModel_bval L CL_Term_BConst_choice us)
         (CL_Semantics_interp L rho (CL_Semantics_BConst_typeAV CL_Term_BConst_choice us)))
Proof
  rpt strip_tac >>
  simp (basis_simp @ [CL_Semantics_negTyAV_def, CL_Semantics_arrowA_def,
    CL_Term_emptyT_def, CL_SetModel_piV_dneg_eq, CL_SetModel_choiceV_mem])
QED

(* Lean: ConLeche.Semantics.bval_mem_lfpFam  Semantics_BasisOk.lean:287 *)
Theorem CL_Semantics_bval_mem_lfpFam:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(us:num list) (rho:num -> 'V).
       L.Mem (CL_SetModel_bval L CL_Term_BConst_lfpFam us)
         (CL_Semantics_interp L rho (CL_Semantics_BConst_typeAV CL_Term_BConst_lfpFam us)))
Proof
  rpt strip_tac >>
  simp (basis_simp @ [CL_Semantics_arrowA_def]) >>
  basis_spec [`CL_Term_lv us 0`, `CL_Term_lv us 1`] CL_SetModel_lfpFamV_mem >>
  simp [CL_SetModel_lfpFamFunSpace_def, CL_SetModel_lfpFamSpace_def]
QED

(* Lean: ConLeche.Semantics.psigmaV_rr_mem  Semantics_BasisOk.lean:316 *)
Theorem CL_Semantics_psigmaV_rr_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(r:num).
       L.Mem (CL_SetModel_psigmaV L r r)
         (CL_SetModel_piR L (r + 1) (CL_SetTheory_univ L r)
            (\(A:'V).
               CL_SetModel_piR L (r + 1) (CL_SetModel_psigmaFibreSpace L r A)
                 (\(x:'V). CL_SetTheory_univ L r))))
Proof
  rpt strip_tac >> simp [CL_SetModel_psigmaV_eq_lamR, MAX_DEF] >>
  irule CL_SetModel_lamR_mem >> simp [] >> rpt strip_tac >>
  irule CL_SetModel_lamR_mem >> simp [] >> rpt strip_tac >>
  basis_spec [`r`, `r`, `x`, `\a. CL_SetTheory_app L x' a`]
    CL_SetTheory_sigma_mem_univ >>
  simp [MAX_DEF] >> metis_tac [CL_SetModel_psigmaFibre_apply]
QED

(* Lean: ConLeche.Semantics.ndTowerAV_interp  Semantics_BasisOk.lean:327 *)
Theorem CL_Semantics_ndTowerAV_interp:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(r:num) (FF:num -> 'V) (G:num -> CL_Term_Term) (rho:num -> 'V) (n:num) (s:num) (d:num) (sigma:num -> 'V).
       CL_Semantics_shiftE d 0 sigma = rho ==>
       (!(m:num). m < s + n ==> CL_Semantics_interp L rho (G m) = FF m) ==>
       (!(m:num). m < s + n ==> L.Mem (FF m) (CL_SetTheory_univ L r)) ==>
       CL_Semantics_interp L sigma (CL_Semantics_ndTowerAV r G s d n) = CL_SetModel_ndTowerSet L r FF s n)
Proof
  rpt gen_tac >> disch_tac >> ntac 4 gen_tac >> Induct_on `n`
  >- simp [CL_Semantics_ndTowerAV_def, CL_SetModel_ndTowerSet_def,
           CL_Semantics_interp_def, CL_SetModel_bval_def, basis_lv_zero, basis_lv_one] >>
  rpt gen_tac >> rpt disch_tac >>
  `s < s + SUC n /\ (s + 1) + n = s + SUC n` by decide_tac >>
  `!x. CL_Semantics_interp L (CL_Semantics_cons x sigma)
    (CL_Semantics_ndTowerAV r G (s + 1) (d + 1) n) =
    CL_SetModel_ndTowerSet L r FF (s + 1) n` by
    (gen_tac >> first_x_assum (qspecl_then [`s + 1`, `d + 1`, `CL_Semantics_cons x sigma`] mp_tac) >>
     simp [CL_Semantics_shiftE_succ_cons]) >>
  `L.Mem (CL_SetModel_ndTowerSet L r FF (s + 1) n) (CL_SetTheory_univ L r)` by
    (irule CL_SetModel_ndTowerSet_mem_univ >> simp []) >>
  `L.Mem (CL_SetModel_lamV L (FF s) (\x. CL_SetModel_ndTowerSet L r FF (s + 1) n))
     (CL_SetModel_psigmaFibreSpace L r (FF s))` by
    (irule CL_SetModel_lamV_mem_psigmaFibreSpace >> simp []) >>
  simp [CL_Semantics_ndTowerAV_def, CL_SetModel_ndTowerSet_def, CL_Semantics_interp_def,
        CL_SetModel_bval_def, basis_lv_zero, basis_lv_one, CL_Semantics_interp_liftN,
        CL_SetModel_psigmaV_app, MAX_DEF] >>
  irule CL_SetTheory_sigma_congr >> simp [CL_SetModel_app_lamV]
QED

(* Lean: ConLeche.Semantics.ndTowerAV_wellDenoted  Semantics_BasisOk.lean:361 *)
Theorem CL_Semantics_ndTowerAV_wellDenoted:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(r:num) (FF:num -> 'V) (G:num -> CL_Term_Term) (rho:num -> 'V) (n:num) (s:num) (d:num) (sigma:num -> 'V).
       CL_Semantics_shiftE d 0 sigma = rho ==>
       (!(m:num). m < s + n ==> CL_Semantics_interp L rho (G m) = FF m) ==>
       (!(m:num). m < s + n ==> CL_Semantics_WellDenoted L rho (G m)) ==>
       (!(m:num). m < s + n ==> L.Mem (FF m) (CL_SetTheory_univ L r)) ==>
       CL_Semantics_WellDenoted L sigma (CL_Semantics_ndTowerAV r G s d n))
Proof
  rpt gen_tac >> disch_tac >> ntac 4 gen_tac >> Induct_on `n`
  >- simp [CL_Semantics_ndTowerAV_def, CL_Semantics_WellDenoted_def] >>
  rpt gen_tac >> rpt disch_tac >>
  `s < s + SUC n /\ (s + 1) + n = s + SUC n` by decide_tac >>
  `!x. CL_Semantics_interp L (CL_Semantics_cons x sigma)
    (CL_Semantics_ndTowerAV r G (s + 1) (d + 1) n) =
    CL_SetModel_ndTowerSet L r FF (s + 1) n` by
    (gen_tac >> basis_spec [`r`, `FF`, `G`, `rho`, `n`, `s + 1`, `d + 1`,
       `CL_Semantics_cons x sigma`] CL_Semantics_ndTowerAV_interp >>
     simp [CL_Semantics_shiftE_succ_cons]) >>
  `!x. CL_Semantics_WellDenoted L (CL_Semantics_cons x sigma)
    (CL_Semantics_ndTowerAV r G (s + 1) (d + 1) n)` by
    (gen_tac >> first_x_assum (qspecl_then [`s + 1`, `d + 1`, `CL_Semantics_cons x sigma`] mp_tac) >>
     simp [CL_Semantics_shiftE_succ_cons]) >>
  `L.Mem (CL_SetModel_ndTowerSet L r FF (s + 1) n) (CL_SetTheory_univ L r)` by
    (irule CL_SetModel_ndTowerSet_mem_univ >> simp []) >>
  `L.Mem (CL_SetModel_lamV L (FF s) (\x. CL_SetModel_ndTowerSet L r FF (s + 1) n))
     (CL_SetModel_psigmaFibreSpace L r (FF s))` by
    (irule CL_SetModel_lamV_mem_psigmaFibreSpace >> simp []) >>
  `CL_SetTheory_IsTy L (FF s)` by
    (metis_tac [CL_SetTheory_IsTy_of_mem_univ]) >>
  `CL_SetModel_AppliesTo L (CL_SetModel_psigmaV L r r) (FF s)` by
    (qspecl_then [`L`, `r + 1`, `CL_SetTheory_univ L r`, `CL_SetModel_psigmaV L r r`, `FF s`,
       `\A. CL_SetModel_piR L (r + 1) (CL_SetModel_psigmaFibreSpace L r A) (\x. CL_SetTheory_univ L r)`]
       mp_tac CL_SetModel_appliesTo_of_mem_piR >> simp [CL_Semantics_psigmaV_rr_mem, CL_SetTheory_IsTy_univ]) >>
  `L.Mem (CL_SetTheory_app L (CL_SetModel_psigmaV L r r) (FF s))
     (CL_SetModel_piR L (r + 1) (CL_SetModel_psigmaFibreSpace L r (FF s))
       (\x. CL_SetTheory_univ L r))` by
    (qspecl_then [`L`, `r + 1`, `CL_SetTheory_univ L r`, `CL_SetModel_psigmaV L r r`, `FF s`,
       `\A. CL_SetModel_piR L (r + 1) (CL_SetModel_psigmaFibreSpace L r A) (\x. CL_SetTheory_univ L r)`]
       mp_tac CL_SetModel_app_mem_piR_pos >> simp [CL_Semantics_psigmaV_rr_mem]) >>
  `CL_SetTheory_IsTy L (CL_SetModel_psigmaFibreSpace L r (FF s))` by
    simp [CL_SetModel_psigmaFibreSpace_def, CL_SetModel_IsTy_piV] >>
  simp [CL_Semantics_ndTowerAV_def, CL_Semantics_WellDenoted_def,
        CL_Semantics_interp_def, CL_SetModel_bval_def, basis_lv_zero, basis_lv_one,
        CL_Semantics_interp_liftN, CL_Semantics_WellDenoted_liftN] >>
  irule CL_SetModel_appliesTo_of_mem_piR >> simp [] >>
  qexistsl_tac [`CL_SetModel_psigmaFibreSpace L r (FF s)`, `\x:'V. CL_SetTheory_univ L r`, `r + 1`] >>
  simp []
QED

(* Lean: ConLeche.Semantics.projNV_wellDenoted_ndTower  Semantics_BasisOk.lean:405 *)
Theorem CL_Semantics_projNV_wellDenoted_ndTower:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(r:num).
       r <> 0 ==>
       (!(FF:num -> 'V) (i:num) (n:num) (s:num) (e:CL_Term_Term) (rho:num -> 'V).
          i < n ==>
          (!(m:num). m < s + n ==> L.Mem (FF m) (CL_SetTheory_univ L r)) ==>
          CL_Semantics_WellDenoted L rho e ==>
          L.Mem (CL_Semantics_interp L rho e) (CL_SetModel_ndTowerSet L r FF s n) ==>
          CL_Semantics_WellDenoted L rho (CL_Verify_projNV i e)))
Proof
  rpt gen_tac >> disch_tac >> gen_tac >> disch_tac >> gen_tac >>
  Induct_on `n`
  >- simp [] >>
  rpt gen_tac >> strip_tac >> rpt disch_tac >>
  `s < s + SUC n /\ (s + 1) + n = s + SUC n` by decide_tac >>
  `L.Mem (CL_SetModel_ndTowerSet L r FF (s + 1) n) (CL_SetTheory_univ L r)` by
    (irule CL_SetModel_ndTowerSet_mem_univ >> simp []) >>
  `L.Mem (CL_Semantics_interp L rho e)
     (CL_SetTheory_sigmaSet L r (FF s) (\x. CL_SetModel_ndTowerSet L r FF (s + 1) n))` by
    fs [CL_SetModel_ndTowerSet_def] >>
  Cases_on `i`
  >- (simp [CL_Verify_projNV_def, CL_Semantics_WellDenoted_def] >>
      qexistsl_tac [`r`, `r`, `FF s`, `\x:'V. CL_SetModel_ndTowerSet L r FF (s + 1) n`] >>
      simp [MAX_DEF]) >>
  `CL_Semantics_WellDenoted L rho (CL_Term_Term_snd e)` by
    (simp [CL_Semantics_WellDenoted_def] >>
     qexistsl_tac [`r`, `r`, `FF s`, `\x:'V. CL_SetModel_ndTowerSet L r FF (s + 1) n`] >>
     simp [MAX_DEF]) >>
  `L.Mem (CL_Semantics_interp L rho (CL_Term_Term_snd e))
     (CL_SetModel_ndTowerSet L r FF (s + 1) n)` by
    (basis_spec [`r`, `FF s`, `\x:'V. CL_SetModel_ndTowerSet L r FF (s + 1) n`,
                 `CL_Semantics_interp L rho e`] CL_SetTheory_mem_sigma_elim >>
     simp [] >> rpt strip_tac >>
     fs [CL_Semantics_interp_def, CL_SetTheory_ssnd_spair]) >>
  simp [CL_Verify_projNV_def] >>
  first_x_assum (qspecl_then [`n'`, `s + 1`, `CL_Term_Term_snd e`, `rho`] mp_tac) >>
  simp []
QED

(* Lean: ConLeche.Semantics.tupleSortsAV_facts  Semantics_BasisOk.lean:436 *)
Theorem CL_Semantics_tupleSortsAV_facts:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(k:num) (us:num list) (rho:num -> 'V).
       CL_Semantics_interp L rho (CL_Semantics_tupleSortsAV k us) = CL_SetModel_tupleSortsSpace L k us /\
       CL_Semantics_WellDenoted L rho (CL_Semantics_tupleSortsAV k us))
Proof
  rpt strip_tac >> simp [CL_Semantics_tupleSortsAV_def, CL_SetModel_tupleSortsSpace_def]
  >- (basis_spec [`CL_Term_tupleIdxSort us`, `\m. CL_SetTheory_univ L (CL_Term_lv us m)`,
        `\m. CL_Term_Term_sort (CL_Term_lv us m)`, `rho`, `k`, `0`, `0`, `rho`]
       CL_Semantics_ndTowerAV_interp >>
      simp [CL_Semantics_shiftE_zero_zero, CL_Semantics_interp_def,
            CL_SetModel_univ_lv_mem_tupleIdxSort]) >>
  basis_spec [`CL_Term_tupleIdxSort us`, `\m. CL_SetTheory_univ L (CL_Term_lv us m)`,
      `\m. CL_Term_Term_sort (CL_Term_lv us m)`, `rho`, `k`, `0`, `0`, `rho`]
    CL_Semantics_ndTowerAV_wellDenoted >>
  simp [CL_Semantics_shiftE_zero_zero, CL_Semantics_WellDenoted_def,
        CL_Semantics_interp_def, CL_SetModel_univ_lv_mem_tupleIdxSort]
QED
