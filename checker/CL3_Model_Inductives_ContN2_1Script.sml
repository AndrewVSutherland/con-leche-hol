Theory CL3_Model_Inductives_ContN2_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Kernel_Name CLT3_Kernel_Inductives_FieldTele CLT_Kernel_ExprOps CLT_Term_Syntax CL_Verify_Denote_Lemmas_1
  CLT_Semantics_Tower_TowerKit CL_Verify_Denote_1 CLT_Kernel_Level CLT_Kernel_Env CLT_SetTheory_Core
  CLT_Model_Env_EnvModel CL_Verify_Shift_1 CLT_Verify_Shift CLT_Verify_Denote CLT_Semantics_Interp
  CLT_SetTheory_Derive_Pt CL_SetModel_Ops_3 CLT_SetModel_Ops CL_SetModel_Ops_2
  CL3_Kernel_Inductives_Positivity_1 CL3_Model_Inductives_NestPosMono_1 CL3_Model_Inductives_NestPosMono_2
  CL3_Model_Inductives_NestPosMono_3 CL3_Semantics_NoBVar_1 CL3_Semantics_Inductives_HoleMono_1
  CL3_Semantics_Inductives_HoleMono_2 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2
  CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6
  CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.PiDomsFree  Model_Inductives_ContN2.lean:49 *)
Definition CL_Model_PiDomsFree_def:
  ((CL_Model_PiDomsFree : CL_Name list -> num -> num -> CL_Expr -> bool) (names:CL_Name list) (lo:num)
     (hi:num)
     (CL_Expr_forallE ty b) <=>
     ~CL_Expr_nestOcc names lo hi ty /\ CL_Model_PiDomsFree names lo hi b) /\
  ((CL_Model_PiDomsFree : CL_Name list -> num -> num -> CL_Expr -> bool) (names:CL_Name list) (lo:num)
     (hi:num)
     (CL_Expr_sort _) <=>
     T) /\
  ((CL_Model_PiDomsFree : CL_Name list -> num -> num -> CL_Expr -> bool) (names:CL_Name list) (lo:num)
     (hi:num)
     _ <=>
     F)
End

(* Lean: ConLeche.Model.piCount  Model_Inductives_ContN2.lean:55 *)
Definition CL_Model_piCount_def:
  (CL_Model_piCount : CL_Expr -> num) (CL_Expr_forallE _ b) = CL_Model_piCount b + 1 /\
  (CL_Model_piCount : CL_Expr -> num) _ = 0
End

(* Lean: ConLeche.Model.piDomsFree_of_binders  Model_Inductives_ContN2.lean:60 *)
Theorem CL_Model_piDomsFree_of_binders:
  !(names:CL_Name list) (lo:num) (hi:num) (e:CL_Expr) (s:CL_Level).
    SND (CL_Expr_piBinders e) = CL_Expr_sort s ==>
    ~EXISTS (\(b:CL_Expr). CL_Expr_nestOcc names lo hi b) (FST (CL_Expr_piBinders e)) ==>
    CL_Model_PiDomsFree names lo hi e
Proof
  rpt gen_tac >> Induct_on `e` >>
  simp [CL_Expr_piBinders_def, CL_Model_PiDomsFree_def, pairTheory.UNCURRY] >>
  metis_tac []
QED

(* Lean: ConLeche.Model.PiDomsFree.instantiate1  Model_Inductives_ContN2.lean:79 *)
Theorem CL_Model_PiDomsFree_instantiate1:
  !(names:CL_Name list) (lo:num) (hi:num) (d:num).
    ~(lo <= d /\ d < hi) ==>
    (!(ty:CL_Expr) (e:CL_Expr) (k:num).
       CL_Model_PiDomsFree names lo hi e ==>
       CL_Model_PiDomsFree names lo hi (CL_Expr_instantiate1 e (CL_Expr_fvar d ty) k))
Proof
  rpt gen_tac >> strip_tac >> gen_tac >> Induct_on `e` >>
  simp [CL_Model_PiDomsFree_def, CL_Expr_instantiate1_def,
        CL_Model_nestOcc_instantiate1_fvar]
QED

(* Lean: ConLeche.Model.piCount_instantiate1_fvar  Model_Inductives_ContN2.lean:98 *)
Theorem CL_Model_piCount_instantiate1_fvar:
  !(d:num) (ty:CL_Expr) (e:CL_Expr) (k:num).
    CL_Model_piCount (CL_Expr_instantiate1 e (CL_Expr_fvar d ty) k) = CL_Model_piCount e
Proof
  gen_tac >> gen_tac >> Induct_on `e` >>
  simp [CL_Model_piCount_def, CL_Expr_instantiate1_def] >>
  rpt gen_tac >> rpt IF_CASES_TAC >> simp [CL_Model_piCount_def]
QED

(* Lean: ConLeche.Model.NoBVarTele.mono  Model_Inductives_ContN2.lean:113 *)
Theorem CL_Model_NoBVarTele_mono:
  !(Fs:CL_Term_Term list) (P:num -> bool) (Q:num -> bool).
    (!(i:num). Q i ==> P i) ==> CL_Semantics_NoBVarTele P Fs ==> CL_Semantics_NoBVarTele Q Fs
Proof
  Induct_on `Fs` >> simp [CL_Semantics_NoBVarTele_def] >>
  metis_tac [CL_Semantics_NoBVar_mono, CL_Semantics_shiftP_mono]
QED

(* Lean: ConLeche.Model.noBVarTele_of_piDomsFree  Model_Inductives_ContN2.lean:119 *)
Theorem CL_Model_noBVarTele_of_piDomsFree:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(phi:CL_Name -> num) (names:CL_Name list) (lo:num) (hi:num) (n:num) (e:CL_Expr) (d:num) (ea:CL_Term_Term).
          CL_Model_piCount e = n ==>
          CL_Model_PiDomsFree names lo hi e ==>
          CL_Expr_WScoped d e ==>
          hi <= d ==>
          CL_Verify_denote m env phi d e = SOME ea ==>
          (?(ab:CL_Term_Term list) (u:num).
             ea = CL_Semantics_mkPisAV ab (CL_Term_Term_sort u) /\
             CL_Semantics_NoBVarTele (CL_Model_holeP d lo hi) ab /\
             LENGTH ab = n)))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  rpt gen_tac >>
  qid_spec_tac `ea` >> qid_spec_tac `d` >> qid_spec_tac `e` >>
  qid_spec_tac `n` >> Induct_on `n` >> gen_tac >> Cases_on `e` >>
  simp [CL_Model_piCount_def, CL_Model_PiDomsFree_def,
        CL_Expr_WScoped_def, CL_Verify_denote_sort, GSYM ADD1]
  >- (rpt strip_tac >>
      simp [CL_Semantics_mkPisAV_def, CL_Semantics_NoBVarTele_def]) >>
  rpt strip_tac >>
  drule CL_Verify_denote_forallE_inv >> strip_tac >>
  rename1 `CL_Verify_denote m env phi d ty = SOME ta` >>
  rename1 `CL_Verify_denote m env phi (d + 1)
             (CL_Expr_instantiate1 b (CL_Expr_fvar d ty) 0) = SOME ba` >>
  `CL_Semantics_NoBVar (CL_Model_holeP d lo hi) ta` by
    metis_tac [CL_Model_denote_noBVar_of_nestOcc] >>
  `~(lo <= d /\ d < hi) /\ hi <= d + 1` by intLib.ARITH_TAC >>
  `CL_Model_PiDomsFree names lo hi
     (CL_Expr_instantiate1 b (CL_Expr_fvar d ty) 0)` by
    metis_tac [CL_Model_PiDomsFree_instantiate1] >>
  `CL_Expr_WScoped (d + 1) (CL_Expr_instantiate1 b (CL_Expr_fvar d ty) 0)` by
    metis_tac [CL_Expr_WScoped_instantiate1] >>
  qpat_x_assum `!e d ea. _`
    (qspecl_then [`CL_Expr_instantiate1 b (CL_Expr_fvar d ty) 0`, `d + 1`, `ba`] mp_tac) >>
  simp [CL_Model_piCount_instantiate1_fvar] >>
  strip_tac >> qexistsl_tac [`ta :: ab`, `u`] >>
  simp [CL_Semantics_mkPisAV_def, CL_Semantics_NoBVarTele_def] >>
  metis_tac [CL_Model_NoBVarTele_mono, CL_Model_holeP_succ]
QED

(* Lean: ConLeche.Model.TeleEq  Model_Inductives_ContN2.lean:154 *)
Definition CL_Model_TeleEq_def:
  ((CL_Model_TeleEq : 'V CL_SetTheory_ops -> (num -> 'V) -> (num -> 'V) -> CL_Term_Term list -> bool)
     (L:'V CL_SetTheory_ops)
     (rho:num -> 'V)
     (rho':num -> 'V)
     [] <=>
     T) /\
  ((CL_Model_TeleEq : 'V CL_SetTheory_ops -> (num -> 'V) -> (num -> 'V) -> CL_Term_Term list -> bool)
     (L:'V CL_SetTheory_ops)
     (rho:num -> 'V)
     (rho':num -> 'V)
     ((FF:CL_Term_Term) :: (Fs:CL_Term_Term list)) <=>
     CL_Semantics_interp L rho FF = CL_Semantics_interp L rho' FF /\
     (!(a:'V). CL_Model_TeleEq L (CL_Semantics_cons a rho) (CL_Semantics_cons a rho') Fs))
End

(* Lean: ConLeche.Model.holeFam_of_noFit  Model_Inductives_ContN2.lean:198 *)
Theorem CL_Model_holeFam_of_noFit:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(rho:num -> 'V) (Fs:CL_Term_Term list) (g:'V list -> 'V).
       (!(vs:'V list). ~CL_Semantics_SpineFit L rho Fs vs) ==>
       CL_Model_holeFam L rho Fs g = CL_SetTheory_pt L)
Proof
  gen_tac >> strip_tac >> gen_tac >> qid_spec_tac `rho` >>
  Induct_on `Fs` >> simp [CL_Model_holeFam_def] >> rpt strip_tac
  >- (first_x_assum (qspec_then `[]` mp_tac) >> simp [CL_Semantics_SpineFit_def]) >>
  irule CL_SetModel_lamV_eq_pt >> simp [] >> rpt strip_tac >>
  first_x_assum irule >> rpt strip_tac >>
  qpat_x_assum `!vs. ~CL_Semantics_SpineFit _ _ (_ :: _) vs`
    (qspec_then `x :: vs` mp_tac) >> simp [CL_Semantics_SpineFit_def]
QED

(* Lean: ConLeche.Model.holeFam_of_mkPisAV_eq  Model_Inductives_ContN2.lean:205 *)
Theorem CL_Model_holeFam_of_mkPisAV_eq:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(Fs:CL_Term_Term list) (Fs':CL_Term_Term list) (rho:num -> 'V) (rho':num -> 'V) (n:num) (n':num).
       LENGTH Fs = LENGTH Fs' ==>
       CL_Semantics_interp L rho (CL_Semantics_mkPisAV Fs (CL_Term_Term_sort n)) =
         CL_Semantics_interp L rho' (CL_Semantics_mkPisAV Fs' (CL_Term_Term_sort n')) ==>
       (!(g:'V list -> 'V). CL_Model_holeFam L rho Fs g = CL_Model_holeFam L rho' Fs' g))
Proof
  gen_tac >> strip_tac >> Induct_on `Fs` >> Cases_on `Fs'` >>
  simp [] >- simp [CL_Model_holeFam_def] >> rpt strip_tac >>
  rename1 `LENGTH Fs = LENGTH Fs'` >>
  rename1 `CL_Semantics_interp L rho (CL_Semantics_mkPisAV (AA :: Fs) (CL_Term_Term_sort n)) =
           CL_Semantics_interp L rho' (CL_Semantics_mkPisAV (BB :: Fs') (CL_Term_Term_sort n'))` >>
  Cases_on `?vs. CL_Semantics_SpineFit L rho (AA :: Fs) vs`
  >- (pop_assum strip_assume_tac >>
      `CL_Semantics_interp L rho AA = CL_Semantics_interp L rho' BB /\
       (!x. L.Mem x (CL_Semantics_interp L rho AA) ==>
         CL_Semantics_interp L (CL_Semantics_cons x rho) (CL_Semantics_mkPisAV Fs (CL_Term_Term_sort n)) =
         CL_Semantics_interp L (CL_Semantics_cons x rho') (CL_Semantics_mkPisAV Fs' (CL_Term_Term_sort n')))` by
        (mp_tac (Q.SPECL [`AA`, `BB`, `Fs`, `Fs'`, `rho`, `rho'`, `n`, `n'`]
           (UNDISCH (Q.SPEC `L` CL_Semantics_mkPisAV_cons_eq))) >> simp [] >> metis_tac []) >>
      pop_assum strip_assume_tac >>
      simp [CL_Model_holeFam_def] >>
      irule CL_SetModel_lamV_congr >> simp [] >> rpt strip_tac >>
      qpat_x_assum `!Fs' rho rho' n n'. _` irule >> metis_tac []) >>
  `!vs. ~CL_Semantics_SpineFit L rho' (BB :: Fs') vs` by
    (rpt strip_tac >>
     `CL_Semantics_SpineFit L rho (AA :: Fs) vs` by
       (mp_tac (Q.SPECL [`BB :: Fs'`, `AA :: Fs`, `rho'`, `rho`, `vs`, `n'`, `n`]
           (UNDISCH (Q.SPEC `L` CL_Semantics_spineFit_of_mkPisAV_eq))) >> simp [] >> metis_tac []) >>
     metis_tac []) >>
  metis_tac [CL_Model_holeFam_of_noFit]
QED
