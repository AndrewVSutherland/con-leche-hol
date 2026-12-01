Theory CL3_Verify_SubstFvars_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Prelude CLT3_Prelude CLT_Kernel_Name CLT_Kernel_ExprOps CL_Kernel_ExprOps_1 CL_Verify_Shift_2 CLT_Kernel_Level
  CL_Verify_InstLevels_1 CLT3_Kernel_Inductives_Positivity CL_Kernel_Name_1 CL_Kernel_Expr_1 CLT_Verify_Shift
  CL3_Kernel_Inductives_Positivity_1 CL3_Verify_Inductives_ReplaceApps_1 CL3_Verify_Inductives_ReplaceApps_2
  CL3_Verify_Inductives_ReplaceApps_3 CL3_Verify_Inductives_ReplaceApps_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Expr.substFvars  Verify_SubstFvars.lean:24 *)
Definition CL_Expr_substFvars_def:
  (CL_Expr_substFvars : num -> num -> (num -> CL_Expr) -> CL_Expr -> CL_Expr) (b:num) (D:num)
    (s:num -> CL_Expr)
    (CL_Expr_bvar i) =
    CL_Expr_bvar i /\
  (CL_Expr_substFvars : num -> num -> (num -> CL_Expr) -> CL_Expr -> CL_Expr) (b:num) (D:num)
    (s:num -> CL_Expr)
    (CL_Expr_fvar i ty) =
    (if i < b then s i else CL_Expr_fvar (i - b + D) (CL_Expr_substFvars b D s ty)) /\
  (CL_Expr_substFvars : num -> num -> (num -> CL_Expr) -> CL_Expr -> CL_Expr) (b:num) (D:num)
    (s:num -> CL_Expr)
    (CL_Expr_sort u) =
    CL_Expr_sort u /\
  (CL_Expr_substFvars : num -> num -> (num -> CL_Expr) -> CL_Expr -> CL_Expr) (b:num) (D:num)
    (s:num -> CL_Expr)
    (CL_Expr_const n us) =
    CL_Expr_const n us /\
  (CL_Expr_substFvars : num -> num -> (num -> CL_Expr) -> CL_Expr -> CL_Expr) (b:num) (D:num)
    (s:num -> CL_Expr)
    (CL_Expr_app f a) =
    CL_Expr_app (CL_Expr_substFvars b D s f) (CL_Expr_substFvars b D s a) /\
  (CL_Expr_substFvars : num -> num -> (num -> CL_Expr) -> CL_Expr -> CL_Expr) (b:num) (D:num)
    (s:num -> CL_Expr)
    (CL_Expr_lam ty body) =
    CL_Expr_lam (CL_Expr_substFvars b D s ty) (CL_Expr_substFvars b D s body) /\
  (CL_Expr_substFvars : num -> num -> (num -> CL_Expr) -> CL_Expr -> CL_Expr) (b:num) (D:num)
    (s:num -> CL_Expr)
    (CL_Expr_forallE ty body) =
    CL_Expr_forallE (CL_Expr_substFvars b D s ty) (CL_Expr_substFvars b D s body) /\
  (CL_Expr_substFvars : num -> num -> (num -> CL_Expr) -> CL_Expr -> CL_Expr) (b:num) (D:num)
    (s:num -> CL_Expr)
    (CL_Expr_letE ty vall body) =
    CL_Expr_letE (CL_Expr_substFvars b D s ty) (CL_Expr_substFvars b D s vall)
      (CL_Expr_substFvars b D s body) /\
  (CL_Expr_substFvars : num -> num -> (num -> CL_Expr) -> CL_Expr -> CL_Expr) (b:num) (D:num)
    (s:num -> CL_Expr)
    (CL_Expr_lit l) =
    CL_Expr_lit l /\
  (CL_Expr_substFvars : num -> num -> (num -> CL_Expr) -> CL_Expr -> CL_Expr) (b:num) (D:num)
    (s:num -> CL_Expr)
    (CL_Expr_proj n i e) =
    CL_Expr_proj n i (CL_Expr_substFvars b D s e)
End

(* Lean: ConLeche.Expr.substFvars_fvar_lt  Verify_SubstFvars.lean:41 *)
Theorem CL_Expr_substFvars_fvar_lt:
  !(b:num) (D:num) (s:num -> CL_Expr) (i:num).
    i < b ==> (!(ty:CL_Expr). CL_Expr_substFvars b D s (CL_Expr_fvar i ty) = s i)
Proof
  simp [CL_Expr_substFvars_def]
QED

(* Lean: ConLeche.Expr.substFvars_fvar_ge  Verify_SubstFvars.lean:45 *)
Theorem CL_Expr_substFvars_fvar_ge:
  !(b:num) (D:num) (s:num -> CL_Expr) (i:num).
    b <= i ==>
    (!(ty:CL_Expr).
       CL_Expr_substFvars b D s (CL_Expr_fvar i ty) = CL_Expr_fvar (i - b + D) (CL_Expr_substFvars b D s ty))
Proof
  simp [CL_Expr_substFvars_def, NOT_LESS]
QED

(* Lean: ConLeche.Expr.substFvars_instantiate1  Verify_SubstFvars.lean:49 *)
Theorem CL_Expr_substFvars_instantiate1:
  !(b:num) (D:num) (s:num -> CL_Expr).
    (!(i:num). i < b ==> CL_Expr_looseBVarsBounded 0 (s i)) ==>
    (!(v:CL_Expr) (e:CL_Expr) (k:num).
       CL_Expr_substFvars b D s (CL_Expr_instantiate1 e v k) =
         CL_Expr_instantiate1 (CL_Expr_substFvars b D s e) (CL_Expr_substFvars b D s v) k)
Proof
  rpt gen_tac >> strip_tac >> gen_tac >> Induct >>
  simp [CL_Expr_instantiate1_def, CL_Expr_substFvars_def] >>
  rpt gen_tac >> rpt (COND_CASES_TAC >>
    simp [CL_Expr_substFvars_def, CL_Expr_instantiate1_def]) >>
  metis_tac [CL_Expr_instantiate1_eq_self,
    SIMP_RULE (srw_ss()) [] (Q.SPEC `0` CL_Expr_looseBVarsBounded_mono)]
QED

(* Lean: ConLeche.Expr.substFvars_instPisWith  Verify_SubstFvars.lean:82 *)
Theorem CL_Expr_substFvars_instPisWith:
  !(b:num) (D:num) (s:num -> CL_Expr).
    (!(i:num). i < b ==> CL_Expr_looseBVarsBounded 0 (s i)) ==>
    (!(ass:CL_Expr list) (e:CL_Expr) (r:CL_Expr).
       CL_instPisWith ass e = SOME r ==>
       CL_instPisWith (MAP (CL_Expr_substFvars b D s) ass) (CL_Expr_substFvars b D s e) =
         SOME (CL_Expr_substFvars b D s r))
Proof
  rpt gen_tac >> strip_tac >>
  Induct_on `ass` >- simp [CL_instPisWith_def] >>
  rpt gen_tac >> Cases_on `e` >> simp [CL_instPisWith_def, CL_Expr_substFvars_def] >>
  PURE_REWRITE_TAC [GSYM (UNDISCH (Q.SPECL [`b`, `D`, `s`] CL_Expr_substFvars_instantiate1))] >>
  metis_tac []
QED

(* Lean: ConLeche.Expr.instPisWith_instantiateLevelParams  Verify_SubstFvars.lean:112 *)
Theorem CL_Expr_instPisWith_instantiateLevelParams:
  !(ks:CL_Name list) (us:CL_Level list) (ass:CL_Expr list) (e:CL_Expr) (r:CL_Expr).
    (!(a:CL_Expr). MEM a ass ==> (?(i:num) (ty:CL_Expr). a = CL_Expr_fvar i ty)) ==>
    CL_instPisWith ass e = SOME r ==>
    CL_instPisWith (MAP (\(x:CL_Expr). CL_Expr_instantiateLevelParams ks us x) ass)
      (CL_Expr_instantiateLevelParams ks us e) =
      SOME (CL_Expr_instantiateLevelParams ks us r)
Proof
  rpt gen_tac >> qid_spec_tac `r` >> qid_spec_tac `e` >> qid_spec_tac `ass` >>
  Induct_on `ass` >- simp [CL_instPisWith_def] >>
  rpt gen_tac >> Cases_on `e` >> simp [CL_instPisWith_def, CL_Expr_instantiateLevelParams_def] >>
  strip_tac >>
  `?i ty. h = CL_Expr_fvar i ty` by metis_tac [] >>
  gvs [CL_Expr_instantiateLevelParams_def, GSYM CL_Expr_instantiateLevelParams_instantiate1] >>
  metis_tac []
QED

(* Lean: ConLeche.Expr.nestPhs_instantiateLevelParams  Verify_SubstFvars.lean:131 *)
Theorem CL_Expr_nestPhs_instantiateLevelParams:
  !(ks:CL_Name list) (us:CL_Level list) (n:num).
    MAP (\(x:CL_Expr). CL_Expr_instantiateLevelParams ks us x) (CL_nestPhs n) = CL_nestPhs n
Proof
  simp [CL_nestPhs_def, MAP_MAP_o, o_DEF, CL_Expr_instantiateLevelParams_def, CL_Level_subst_def]
QED

Theorem phAppQ_app_zero[local]:
  !b f a. CL_Expr_phAppQ b (CL_Expr_app f a) 0 = NONE
Proof
  rpt gen_tac >> Cases_on `a` >> simp [CL_Expr_phAppQ_def]
QED

(* Lean: ConLeche.Expr.phApp?_zero  Verify_SubstFvars.lean:137 *)
Theorem CL_Expr_phAppQ_zero:
  !(b:num) (e:CL_Expr) (p:CL_Name # CL_Level list).
    CL_Expr_phAppQ b e 0 = SOME p ==> e = CL_Expr_const (FST p) (SND p)
Proof
  rpt gen_tac >> PairCases_on `p` >> Cases_on `e` >> simp [CL_Expr_phAppQ_def, phAppQ_app_zero]
QED

(* Lean: ConLeche.Expr.phApp?_succ  Verify_SubstFvars.lean:142 *)
Theorem CL_Expr_phAppQ_succ:
  !(b:num) (k:num) (e:CL_Expr) (p:CL_Name # CL_Level list).
    CL_Expr_phAppQ b e (k + 1) = SOME p ==>
    (?(f:CL_Expr) (ty:CL_Expr).
       e = CL_Expr_app f (CL_Expr_fvar (b + k) ty) /\ CL_Expr_phAppQ b f k = SOME p)
Proof
  rpt gen_tac >> Cases_on `e` >> simp [GSYM ADD1, CL_Expr_phAppQ_def] >>
  rename1 `CL_Expr_app ff x` >> Cases_on `x` >> simp [CL_Expr_phAppQ_def] >>
  rw [] >> gvs []
QED

(* Lean: ConLeche.Expr.phApp?_short  Verify_SubstFvars.lean:152 *)
Theorem CL_Expr_phAppQ_short:
  !(b:num) (k:num) (e:CL_Expr) (p:CL_Name # CL_Level list).
    CL_Expr_phAppQ b e k = SOME p ==> (!(m:num). k < m ==> CL_Expr_phAppQ b e m = NONE)
Proof
  rpt gen_tac >> strip_tac >> gen_tac >> strip_tac >>
  Cases_on `m` >- gvs [] >> Cases_on `k` >-
    (drule CL_Expr_phAppQ_zero >> simp [CL_Expr_phAppQ_def]) >>
  drule (REWRITE_RULE [GSYM ADD1] CL_Expr_phAppQ_succ) >>
  strip_tac >> gvs [CL_Expr_phAppQ_def] >> rw [] >> gvs []
QED

(* Lean: ConLeche.Expr.nestOcc_replaceApps_head  Verify_SubstFvars.lean:165 *)
Theorem CL_Expr_nestOcc_replaceApps_head:
  !(f:CL_Name -> CL_Level list -> CL_Expr option) (b:num) (n:num) (names:CL_Name list) (lo:num) (hi:num) (c:CL_Name) (v:CL_Level list).
    MEM c names ==>
    (!(k:num) (e:CL_Expr).
       CL_Expr_phAppQ b e k = SOME (c, v) ==>
       k <= n ==>
       k < n \/ CL_Expr_appHoleQ f b n e = NONE ==>
       CL_Expr_nestOcc names lo hi (CL_Expr_replaceApps f b n e))
Proof
  rpt gen_tac >> strip_tac >> Induct_on `k` >> rpt gen_tac >>
  disch_tac >> disch_tac >> disch_tac >>
  `CL_Expr_appHoleQ f b n e = NONE` by
    (qpat_x_assum `_ < _ \/ _` strip_assume_tac >> simp [] >>
     `CL_Expr_phAppQ b e n = NONE` by metis_tac [CL_Expr_phAppQ_short] >>
     simp [CL_Expr_appHoleQ_def]) >>
  TRY (drule CL_Expr_phAppQ_zero >> strip_tac >>
    gvs [CL_Expr_replaceApps_def, CL_Option_getD_def, CL_Expr_nestOcc_def]) >>
  drule (REWRITE_RULE [GSYM ADD1] CL_Expr_phAppQ_succ) >>
  strip_tac >> gvs [CL_Expr_replaceApps_def, CL_Option_getD_def, CL_Expr_nestOcc_def] >>
  `k < n` by decide_tac >> `k <= n` by decide_tac >> metis_tac []
QED

(* Lean: ConLeche.Expr.phApp?_instantiateLevelParams  Verify_SubstFvars.lean:192 *)
Theorem CL_Expr_phAppQ_instantiateLevelParams:
  !(ks:CL_Name list) (us:CL_Level list) (b:num) (n:num) (e:CL_Expr).
    CL_Expr_phAppQ b (CL_Expr_instantiateLevelParams ks us e) n =
      OPTION_MAP (\(p:CL_Name # CL_Level list). (FST p, MAP (CL_Level_subst ks us) (SND p)))
        (CL_Expr_phAppQ b e n)
Proof
  rpt gen_tac >> qid_spec_tac `e` >> Induct_on `n` >> gen_tac >>
  Cases_on `e` >> simp [CL_Expr_instantiateLevelParams_def, CL_Expr_phAppQ_def, phAppQ_app_zero] >>
  rename1 `OPTION_MAP _ (CL_Expr_phAppQ _ (CL_Expr_app ff x) _)` >> Cases_on `x` >>
  simp [CL_Expr_instantiateLevelParams_def, CL_Expr_phAppQ_def, phAppQ_app_zero] >>
  rw []
QED

Theorem CL_List_findIdxQ_go_idxOf[local]:
  !c l i. CL_List_findIdxQ_go (\x. x = c) l i =
          if MEM c l then SOME (i + CL_List_idxOf c l) else NONE
Proof
  gen_tac >> Induct >> simp [CL_List_findIdxQ_go_def, CL_List_idxOf_def] >>
  rw [] >> gvs [] >> AP_TERM_TAC >> decide_tac
QED

(* Lean: ConLeche.Expr.nestCanonSub_eq  Verify_SubstFvars.lean:215 *)
Theorem CL_Expr_nestCanonSub_eq:
  !(names:CL_Name list) (us:CL_Level list) (n:num) (c:CL_Name) (v:CL_Level list).
    CL_nestCanonSub names us n c v =
      (if v = us /\ MEM c names then
         SOME (CL_Expr_fvar (n + CL_List_idxOf c names) (CL_Expr_sort CL_Level_zero))
       else
         NONE)
Proof
  rpt gen_tac >> Cases_on `v = us` >> Cases_on `MEM c names` >>
  simp [CL_nestCanonSub_def, CL_List_findIdxQ_def, CL_List_findIdxQ_go_idxOf]
QED

(* Lean: ConLeche.Expr.fvarsBelow_instantiateLevelParams'  Verify_SubstFvars.lean:236 *)
Theorem CL_Expr_fvarsBelow_instantiateLevelParams':
  !(ks:CL_Name list) (us:CL_Level list) (d:num) (e:CL_Expr).
    CL_Expr_fvarsBelow d e ==> CL_Expr_fvarsBelow d (CL_Expr_instantiateLevelParams ks us e)
Proof
  rpt gen_tac >> Induct_on `e` >> simp [CL_Expr_fvarsBelow_def, CL_Expr_instantiateLevelParams_def]
QED
