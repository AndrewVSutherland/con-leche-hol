Theory CL3_Model_IotaReadSem_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT3_Kernel_Inductives_IotaRead CLT_Kernel_Level CLT3_IsModel CLT_Kernel_Expr CLT_Kernel_Name
  CLT_Kernel_CoreDefs CLT_SetTheory_Derive_Univ CLT_SetTheory_Derive_Graphs CLT_SetModel_Ops CLT_SetTheory_Core
  CL_Kernel_Expr_2 CL_Verify_Level_2 CL_Kernel_Name_1 CLT_Verify_Level CL_Verify_Level_1
  CL_SetTheory_Derive_Pt_2 CLT_SetTheory_Derive_Pt CL_SetModel_Ops_3 CL_SetModel_Ops_2
  CL_SetTheory_Derive_Graphs_1 CLT_SetTheory_Derive_TypeU CLT_Term_Syntax CLT_Semantics_Interp
  CLT_Semantics_WellDenoted CL_Verify_Denote_Lemmas_1 CLT_Kernel_ExprOps CLT_Verify_Denote_VClosed
  CLT_Verify_Shift CL_Semantics_WellDenoted_1 CLT_Verify_Denote CL3_Verify_Inductives_IotaRead_1
  CL3_Verify_Inductives_IotaRead_2 CL3_Verify_Inductives_IotaRead_3 CL3_Denotes_1 CL3_SetTheory_Derive_Univ_1
  CL3_Verify_Close_1 CL3_Model_Denotes_1 CL3_Model_Denotes_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.Denotes_lvlEq  Model_IotaReadSem.lean:38 *)
Theorem CL_Model_Denotes_lvlEq:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(cval:CL_Name -> (CL_Name -> num) -> 'V) (env:CL_Env) (phi:CL_Name -> num) (s:CL_Expr) (c:CL_Expr) (rho:num -> 'V) (X:'V).
       CL_Expr_lvlEq s c ==> CL_Denotes L cval env phi rho s X ==> CL_Denotes L cval env phi rho c X)
Proof
  rpt gen_tac >> strip_tac >> ntac 3 gen_tac >>
  Induct_on `s` >> rpt gen_tac >> Cases_on `c` >>
  simp [Once CL_Expr_lvlEq_def] >> rpt strip_tac >> gvs [] >>
  qpat_x_assum `CL_Denotes _ _ _ _ _ _ _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [Once CL_Denotes_cases]) >> gvs []
  >~ [`CL_Denotes _ _ _ _ _ (CL_Expr_sort _) _`] >-
    (drule_then (qspec_then `phi` SUBST1_TAC) CL_Level_isEquiv_sound >> irule CL_Denotes_sort)
  >~ [`CL_Denotes _ _ _ _ _ (CL_Expr_const _ _) _`] >-
    (metis_tac [CL_Level_isEquivList_sound, CL_isEquivList_length,
                CL_Level_substFn_congr, CL_Denotes_const])
  >~ [`CL_Denotes _ _ _ _ _ (CL_Expr_app _ _) _`] >-
    (irule CL_Denotes_app >> metis_tac [])
  >~ [`CL_Denotes _ _ _ _ _ (CL_Expr_lam _ _) _`] >-
    (irule CL_Denotes_lam >> metis_tac [])
  >~ [`CL_Denotes _ _ _ _ _ (CL_Expr_forallE _ _) _`] >-
    (irule CL_Denotes_pi >> metis_tac [])
  >~ [`CL_Denotes _ _ _ _ _ (CL_Expr_letE _ _ _) _`] >-
    (irule CL_Denotes_letE >> metis_tac [])
  >~ [`CL_Denotes _ _ _ _ _ (CL_Expr_proj _ _ _) _`] >-
    (irule CL_Denotes_proj_table >> metis_tac [])
QED

(* Lean: ConLeche.Model.AppsApply  Model_IotaReadSem.lean:105 *)
Definition CL_Model_AppsApply_def:
  ((CL_Model_AppsApply : 'V CL_SetTheory_ops -> (CL_Name -> (CL_Name -> num) -> 'V) -> CL_Env -> (CL_Name -> num) -> (num -> 'V) -> CL_Expr -> bool)
     (L:'V CL_SetTheory_ops)
     (cval:CL_Name -> (CL_Name -> num) -> 'V)
     (env:CL_Env)
     (phi:CL_Name -> num)
     (rho:num -> 'V)
     (CL_Expr_app f a) <=>
     (!(FF:'V) (A:'V).
        CL_Denotes L cval env phi rho f FF ==>
        CL_Denotes L cval env phi rho a A ==>
        CL_SetModel_AppliesTo L FF A) /\
     CL_Model_AppsApply L cval env phi rho f /\
     CL_Model_AppsApply L cval env phi rho a) /\
  ((CL_Model_AppsApply : 'V CL_SetTheory_ops -> (CL_Name -> (CL_Name -> num) -> 'V) -> CL_Env -> (CL_Name -> num) -> (num -> 'V) -> CL_Expr -> bool)
     (L:'V CL_SetTheory_ops)
     (cval:CL_Name -> (CL_Name -> num) -> 'V)
     (env:CL_Env)
     (phi:CL_Name -> num)
     (rho:num -> 'V)
     _ <=>
     T)
End

(* Lean: ConLeche.Model.truthTrue_mem_univ  Model_IotaReadSem.lean:112 *)
Theorem CL_Model_truthTrue_mem_univ:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==> (!(k:num). L.Mem (CL_SetTheory_truthVal L T) (CL_SetTheory_univ L k))
Proof
  metis_tac [CL_SetTheory_mem_univ_of_mem_univZero,
             CL_SetTheory_truthVal_mem_univZero]
QED

(* Lean: ConLeche.Model.ann_value  Model_IotaReadSem.lean:125 *)
Theorem CL_Model_ann_value:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(cval:CL_Name -> (CL_Name -> num) -> 'V) (env:CL_Env) (phi:CL_Name -> num).
       (!(n:CL_Name) (cv:CL_ConstantVal) (v:CL_Expr) (hint:CL_ReducibilityHint).
          CL_Env_findQ env n = SOME (CL_ConstantInfo_defnInfo cv v hint) ==>
          (!(psi:CL_Name -> num) (rho:num -> 'V). CL_Denotes L cval env psi rho v (cval n psi))) ==>
       (!(n:CL_Name) (a:num).
          CL_annIdent (CL_Env_findQ env) n a ==>
          (!(l:CL_Level) (rho:num -> 'V) (Fn:'V).
             CL_Denotes L cval env phi rho (CL_Expr_const n [l]) Fn ==>
             (?(cv:CL_ConstantVal) (v:CL_Expr) (hint:CL_ReducibilityHint).
                CL_Env_findQ env n = SOME (CL_ConstantInfo_defnInfo cv v hint) /\
                CL_annIdentVal (CL_Env_findQ env) cv.levelParams a v /\
                CL_Denotes L cval env (CL_Level_substFn phi cv.levelParams [l]) rho v Fn))))
Proof
  rpt strip_tac >> drule CL_annIdent_inv >> strip_tac >>
  qpat_x_assum `CL_Denotes _ _ _ _ _ (CL_Expr_const _ _) _`
    (mp_tac o REWRITE_RULE [Once CL_Denotes_cases]) >>
  simp [] >> rw [] >> metis_tac [CL_ConstantInfo_toConstantVal_def]
QED

Theorem iotaRead_mem_of_appliesTo_lam[local]:
  CL_SetTheory L ==> CL_SetModel_lamV L U FF <> CL_SetTheory_pt L ==>
  CL_SetModel_AppliesTo L (CL_SetModel_lamV L U FF) x ==> L.Mem x U
Proof
  rpt strip_tac >>
  `CL_SetModel_lamV L U FF = CL_SetTheory_graph L FF U` by
    metis_tac [CL_SetModel_lamV_eq_graph] >>
  metis_tac [CL_SetModel_appliesTo_graph]
QED

fun invert_denotes pat =
  qpat_x_assum ([QUOTE "CL_Denotes _ _ _ _ _ ("] @ pat @ [QUOTE ") _"])
    (strip_assume_tac o SIMP_RULE (srw_ss()) [Once CL_Denotes_cases]) >> gvs [];

Theorem iotaRead_denotes_bvar[local]:
  CL_Denotes L cval env phi rho (CL_Expr_bvar i) z <=> z = rho i
Proof
  simp [Once CL_Denotes_cases]
QED

Theorem iotaRead_push_one[local]:
  CL_push a rho 1 = rho 0
Proof
  PURE_REWRITE_TAC [ONE, CL_push_def] >> REFL_TAC
QED

Theorem iotaRead_inner[local]:
  CL_Denotes L cval env psi (CL_push A rho) (CL_Expr_lam D (CL_Expr_bvar 1)) z ==>
  CL_SetTheory L ==>
  (!n ci. CL_Env_findQ env n = SOME ci ==> !psi rho.
     ?TT. CL_Denotes L cval env psi rho (CL_ConstantInfo_toConstantVal ci).type TT /\
          L.Mem (cval n psi) TT) ==>
  (D = CL_Expr_bvar 0 \/ CL_annWitness (CL_Env_findQ env) D) ==>
  ?SS. ((?x. L.Mem x A) ==> ?y. L.Mem y SS) /\
       z = CL_SetModel_lamV L SS (\y. A)
Proof
  rpt gen_tac >> ntac 3 strip_tac >> disch_tac >>
  invert_denotes `CL_Expr_lam _ _` >>
  (rename1 `CL_Denotes _ _ _ _ _ _ SS` >>
   qexists_tac `SS` >> conj_tac
   >- (TRY (FIRST_PROVE [invert_denotes `CL_Expr_bvar 0` >> simp [CL_push_def]]) >>
       drule CL_annWitness_inv >> strip_tac >>
       qpat_x_assum `!n ci. _`
         (drule_then (qspecl_then [`psi`, `CL_push A rho`] strip_assume_tac)) >>
       metis_tac [CL_Denotes_functional]) >>
   irule CL_SetModel_lamV_congr >>
   fs [iotaRead_denotes_bvar, CL_push_def, iotaRead_push_one])
QED

(* Lean: ConLeche.Model.ann2_app  Model_IotaReadSem.lean:138 *)
Theorem CL_Model_ann2_app:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(cval:CL_Name -> (CL_Name -> num) -> 'V) (env:CL_Env) (phi:CL_Name -> num).
       (!(n:CL_Name) (cv:CL_ConstantVal) (v:CL_Expr) (hint:CL_ReducibilityHint).
          CL_Env_findQ env n = SOME (CL_ConstantInfo_defnInfo cv v hint) ==>
          (!(psi:CL_Name -> num) (rho:num -> 'V). CL_Denotes L cval env psi rho v (cval n psi))) ==>
       (!(n:CL_Name) (ci:CL_ConstantInfo).
          CL_Env_findQ env n = SOME ci ==>
          (!(psi:CL_Name -> num) (rho:num -> 'V).
             ?(TT:'V).
               CL_Denotes L cval env psi rho (CL_ConstantInfo_toConstantVal ci).type TT /\
               L.Mem (cval n psi) TT)) ==>
       (!(n:CL_Name).
          CL_annIdent (CL_Env_findQ env) n 2 ==>
          (!(l:CL_Level) (rho:num -> 'V) (Fn:'V) (A:'V) (B:'V).
             CL_Denotes L cval env phi rho (CL_Expr_const n [l]) Fn ==>
             CL_SetModel_AppliesTo L Fn A ==>
             CL_SetModel_AppliesTo L (CL_SetTheory_app L Fn A) B ==>
             (!(x:'V). L.Mem x A ==> CL_SetTheory_app L (CL_SetTheory_app L Fn A) B = A))))
Proof
  rpt strip_tac >>
  drule CL_Model_ann_value >> disch_then drule >>
  disch_then drule >> disch_then drule >> strip_tac >>
  drule CL_annIdentVal_two_inv >> strip_tac >> gvs [] >>
  invert_denotes `CL_Expr_lam _ _` >>
  invert_denotes `CL_Expr_sort _` >>
  qmatch_asmsub_abbrev_tac `CL_SetModel_lamV L U FF` >>
  `!a. L.Mem a U ==> ?SS. ((?y. L.Mem y a) ==> ?y. L.Mem y SS) /\
                         FF a = CL_SetModel_lamV L SS (\y. a)` by
    (rpt strip_tac >> TRY (qunabbrev_tac `FF`) >> qunabbrev_tac `U` >>
     qpat_x_assum `!x. L.Mem x _ ==> CL_Denotes _ _ _ _ _ (CL_Expr_lam _ _) _`
       (qspec_then `a` mp_tac) >> simp [] >>
     disch_then (mp_tac o MATCH_MP iotaRead_inner) >> simp []) >>
  `L.Mem (CL_SetTheory_truthVal L T) U` by
    simp [Abbr `U`, CL_Model_truthTrue_mem_univ] >>
  `CL_SetTheory_truthVal L T <> CL_SetTheory_pt L` by
    (fs [Abbr `U`] >> metis_tac [CL_SetTheory_ne_pt_of_mem_univ]) >>
  `L.Mem (CL_SetTheory_pt L) (CL_SetTheory_truthVal L T)` by
    simp [CL_SetTheory_pt_mem_truthVal] >>
  `CL_SetModel_lamV L U FF <> CL_SetTheory_pt L` by
    (irule CL_SetModel_lamV_ne_pt_of >> simp [] >>
     qexists_tac `CL_SetTheory_truthVal L T` >> simp [] >>
     qpat_x_assum `!a. L.Mem a U ==> ?SS. _`
       (qspec_then `CL_SetTheory_truthVal L T` mp_tac) >>
     simp [] >> strip_tac >> simp [] >>
     irule CL_SetModel_lamV_ne_pt_of >> simp [] >> metis_tac []) >>
  `L.Mem A U` by metis_tac [iotaRead_mem_of_appliesTo_lam] >>
  `CL_SetTheory_app L (CL_SetModel_lamV L U FF) A = FF A` by
    simp [CL_SetModel_app_lamV] >>
  `A <> CL_SetTheory_pt L` by
    (fs [Abbr `U`] >> metis_tac [CL_SetTheory_ne_pt_of_mem_univ]) >>
  qpat_x_assum `!a. L.Mem a U ==> ?SS. _` (qspec_then `A` mp_tac) >>
  simp [] >> strip_tac >>
  rename1 `FF A = CL_SetModel_lamV L SS _` >>
  `CL_SetModel_lamV L SS (\y. A) <> CL_SetTheory_pt L` by
    (irule CL_SetModel_lamV_ne_pt_of >> simp [] >> metis_tac []) >>
  `L.Mem B SS` by metis_tac [iotaRead_mem_of_appliesTo_lam] >>
  simp [CL_SetModel_app_lamV]
QED

(* Lean: ConLeche.Model.ann1_app  Model_IotaReadSem.lean:188 *)
Theorem CL_Model_ann1_app:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(cval:CL_Name -> (CL_Name -> num) -> 'V) (env:CL_Env) (phi:CL_Name -> num).
       (!(n:CL_Name) (cv:CL_ConstantVal) (v:CL_Expr) (hint:CL_ReducibilityHint).
          CL_Env_findQ env n = SOME (CL_ConstantInfo_defnInfo cv v hint) ==>
          (!(psi:CL_Name -> num) (rho:num -> 'V). CL_Denotes L cval env psi rho v (cval n psi))) ==>
       (!(n:CL_Name).
          CL_annIdent (CL_Env_findQ env) n 1 ==>
          (!(l:CL_Level) (rho:num -> 'V) (Fn:'V) (A:'V).
             CL_Denotes L cval env phi rho (CL_Expr_const n [l]) Fn ==>
             CL_SetModel_AppliesTo L Fn A ==>
             CL_SetTheory_app L Fn A = A)))
Proof
  rpt strip_tac >>
  drule CL_Model_ann_value >> disch_then drule >>
  disch_then drule >> disch_then drule >> strip_tac >>
  drule CL_annIdentVal_one_inv >> strip_tac >> gvs [] >>
  invert_denotes `CL_Expr_lam _ _` >>
  invert_denotes `CL_Expr_sort _` >>
  fs [iotaRead_denotes_bvar, CL_push_def] >>
  first_assum (assume_tac o MATCH_MP CL_Model_truthTrue_mem_univ) >>
  metis_tac [CL_SetTheory_ne_pt_of_mem_univ, CL_SetModel_lamV_ne_pt_of,
             iotaRead_mem_of_appliesTo_lam, CL_SetModel_app_lamV]
QED

(* Lean: ConLeche.Model.annEq_mem  Model_IotaReadSem.lean:211 *)
Theorem CL_Model_annEq_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(cval:CL_Name -> (CL_Name -> num) -> 'V) (env:CL_Env) (phi:CL_Name -> num).
       (!(n:CL_Name) (cv:CL_ConstantVal) (v:CL_Expr) (hint:CL_ReducibilityHint).
          CL_Env_findQ env n = SOME (CL_ConstantInfo_defnInfo cv v hint) ==>
          (!(psi:CL_Name -> num) (rho:num -> 'V). CL_Denotes L cval env psi rho v (cval n psi))) ==>
       (!(n:CL_Name) (ci:CL_ConstantInfo).
          CL_Env_findQ env n = SOME ci ==>
          (!(psi:CL_Name -> num) (rho:num -> 'V).
             ?(TT:'V).
               CL_Denotes L cval env psi rho (CL_ConstantInfo_toConstantVal ci).type TT /\
               L.Mem (cval n psi) TT)) ==>
       (!(s:CL_Expr) (c:CL_Expr).
          CL_annEq (CL_Env_findQ env) s c ==>
          (!(rho:num -> 'V).
             CL_Model_AppsApply L cval env phi rho c ==>
             (!(SS:'V) (CC:'V) (x:'V).
                CL_Denotes L cval env phi rho s SS ==>
                CL_Denotes L cval env phi rho c CC ==>
                L.Mem x SS ==>
                L.Mem x CC))))
Proof
  gen_tac >> strip_tac >> ntac 3 gen_tac >> ntac 2 strip_tac >>
  qsuff_tac `!findQ s c. findQ = CL_Env_findQ env ==>
    CL_annEq findQ s c ==> !rho. CL_Model_AppsApply L cval env phi rho c ==>
    !SS CC x. CL_Denotes L cval env phi rho s SS ==>
              CL_Denotes L cval env phi rho c CC ==> L.Mem x SS ==> L.Mem x CC`
  >- metis_tac [] >>
  ho_match_mp_tac CL_annEq_ind >> rpt conj_tac >>
  rpt (gen_tac ORELSE disch_then assume_tac) >> gvs [] >>
  gvs [Once CL_annEq_def] >> rpt strip_tac >>
  TRY (qpat_x_assum `CL_Expr_lvlEq _ _` (fn th => assume_tac th) >>
       FIRST_PROVE [metis_tac [CL_Model_Denotes_lvlEq, CL_Denotes_functional]]) >>
  fs [CL_Model_AppsApply_def] >>
  invert_denotes `CL_Expr_app _ _` >>
  TRY (qpat_x_assum `CL_annIdent _ _ 1` (fn th => assume_tac th) >>
       FIRST_PROVE [metis_tac [CL_Model_ann1_app]]) >>
  qpat_x_assum `CL_Denotes _ _ _ _ _ (CL_Expr_app (CL_Expr_const _ _) _) _`
    (fn th => assume_tac th >>
      strip_assume_tac (SIMP_RULE (srw_ss()) [Once CL_Denotes_cases] th)) >>
  gvs [] >>
  rename1 `L.Mem x (CL_SetTheory_app L (CL_SetTheory_app L Fn A) B)` >>
  `L.Mem x A` by metis_tac [] >>
  `CL_SetModel_AppliesTo L Fn A` by metis_tac [] >>
  `CL_SetModel_AppliesTo L (CL_SetTheory_app L Fn A) B` by metis_tac [] >>
  drule CL_Model_ann2_app >> disch_then drule >> disch_then drule >>
  disch_then drule >> disch_then drule >> disch_then drule >> disch_then drule >>
  disch_then (qspec_then `x` mp_tac) >> simp []
QED

(* Lean: ConLeche.Model.GradedTele  Model_IotaReadSem.lean:251 *)
Definition CL_Model_GradedTele_def:
  ((CL_Model_GradedTele : 'V CL_SetTheory_ops -> (CL_Name -> (CL_Name -> num) -> 'V) -> CL_Env -> (CL_Name -> num) -> (num -> 'V) -> num -> CL_Expr -> bool)
     (L:'V CL_SetTheory_ops)
     (cval:CL_Name -> (CL_Name -> num) -> 'V)
     (env:CL_Env)
     (phi:CL_Name -> num)
     _
     0
     _ <=>
     T) /\
  ((CL_Model_GradedTele : 'V CL_SetTheory_ops -> (CL_Name -> (CL_Name -> num) -> 'V) -> CL_Env -> (CL_Name -> num) -> (num -> 'V) -> num -> CL_Expr -> bool)
     (L:'V CL_SetTheory_ops)
     (cval:CL_Name -> (CL_Name -> num) -> 'V)
     (env:CL_Env)
     (phi:CL_Name -> num)
     (rho:num -> 'V)
     (SUC (n:num))
     (CL_Expr_forallE A B) <=>
     CL_Model_AppsApply L cval env phi rho A /\
     (!(x:'V) (X:'V).
        CL_Denotes L cval env phi rho A X ==>
        L.Mem x X ==>
        CL_Model_GradedTele L cval env phi (CL_push x rho) n B)) /\
  ((CL_Model_GradedTele : 'V CL_SetTheory_ops -> (CL_Name -> (CL_Name -> num) -> 'V) -> CL_Env -> (CL_Name -> num) -> (num -> 'V) -> num -> CL_Expr -> bool)
     (L:'V CL_SetTheory_ops)
     (cval:CL_Name -> (CL_Name -> num) -> 'V)
     (env:CL_Env)
     (phi:CL_Name -> num)
     _
     (SUC _)
     _ <=>
     T)
End

(* Lean: ConLeche.Model.appsApply_of_wd  Model_IotaReadSem.lean:265 *)
Theorem CL_Model_appsApply_of_wd:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       (!(n:CL_Name) (psi:CL_Name -> num). CL_Term_Term_Closed (acval n psi)) ==>
       (!(phi:CL_Name -> num) (e:CL_Expr) (d:num) (ta:CL_Term_Term) (rho:num -> 'V).
          CL_Verify_denote acval env phi d e = SOME ta ==>
          CL_Expr_fvarsBelow d e ==>
          CL_Expr_looseBVarsBounded 0 e ==>
          CL_Semantics_WellDenoted L rho ta ==>
          CL_Model_AppsApply L (CL_Model_cvalOf L acval) env phi rho (CL_Expr_closeN d e 0)))
Proof
  gen_tac >> strip_tac >> ntac 2 gen_tac >> strip_tac >> gen_tac >>
  Induct_on `e` >>
  simp [CL_Expr_closeN_def, CL_Model_AppsApply_def] >>
  simp [CL_Expr_fvarsBelow_def, CL_Expr_looseBVarsBounded_def] >>
  rpt gen_tac >> disch_then (strip_assume_tac o MATCH_MP CL_Verify_denote_app_inv) >>
  gvs [CL_Semantics_WellDenoted_app] >> rpt strip_tac >>
  metis_tac [CL_Model_Denotes_of_denote, CL_Denotes_functional]
QED
