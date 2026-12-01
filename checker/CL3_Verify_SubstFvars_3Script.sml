Theory CL3_Verify_SubstFvars_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Inductives_Positivity CLT_Kernel_Expr CLT_Kernel_Name CLT_Verify_Shift CL_Verify_Shift_1
  CLT_Kernel_Level CLT_Kernel_ExprOps CL_Kernel_Name_1 CL3_Kernel_Inductives_Positivity_1
  CL3_Verify_Inductives_ReplaceApps_1 CL3_Verify_Inductives_ReplaceApps_2 CL3_Verify_Inductives_ReplaceApps_3
  CL3_Verify_Inductives_ReplaceApps_4 CL3_Verify_SubstFvars_1 CL3_Verify_SubstFvars_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem appHole_images[local]:
  (!c us. IS_SOME (f1 c us) <=> IS_SOME (f2 c us)) /\
  (!c us h1 h2. f1 c us = SOME h1 /\ f2 c us = SOME h2 ==>
      CL_Expr_replaceFVars g1 h1 = CL_Expr_replaceFVars g2 h2) ==>
  OPTION_MAP (CL_Expr_replaceFVars g1) (CL_Expr_appHoleQ f1 b k e) =
  OPTION_MAP (CL_Expr_replaceFVars g2) (CL_Expr_appHoleQ f2 b k e)
Proof
  strip_tac >> simp [CL_Expr_appHoleQ_def] >>
  Cases_on `CL_Expr_phAppQ b e k` >> simp [] >>
  qpat_x_assum `!c us. IS_SOME _ <=> _` (qspecl_then [`FST x`, `SND x`] mp_tac) >>
  Cases_on `f1 (FST x) (SND x)` >> Cases_on `f2 (FST x) (SND x)` >>
  gvs [] >> metis_tac []
QED

(* Lean: ConLeche.Expr.replaceApps_replaceFVars_congr  Verify_SubstFvars.lean:333 *)
Theorem CL_Expr_replaceApps_replaceFVars_congr:
  !(f1:CL_Name -> CL_Level list -> CL_Expr option) (f2:CL_Name -> CL_Level list -> CL_Expr option) (g1:num -> CL_Expr option) (g2:num -> CL_Expr option) (b:num) (k:num) (n:num).
    (!(c:CL_Name) (us:CL_Level list). IS_SOME (f1 c us) <=> IS_SOME (f2 c us)) ==>
    (!(c:CL_Name) (us:CL_Level list) (h1:CL_Expr) (h2:CL_Expr).
       f1 c us = SOME h1 ==> f2 c us = SOME h2 ==> CL_Expr_replaceFVars g1 h1 = CL_Expr_replaceFVars g2 h2) ==>
    (!(i:num). i < n ==> g1 i = g2 i) ==>
    (!(t:CL_Expr).
       CL_Expr_fvarsBelow n t ==>
       CL_Expr_replaceFVars g1 (CL_Expr_replaceApps f1 b k t) =
         CL_Expr_replaceFVars g2 (CL_Expr_replaceApps f2 b k t))
Proof
  rpt gen_tac >> rpt disch_tac >>
  `!e. OPTION_MAP (CL_Expr_replaceFVars g1) (CL_Expr_appHoleQ f1 b k e) =
       OPTION_MAP (CL_Expr_replaceFVars g2) (CL_Expr_appHoleQ f2 b k e)` by
    (gen_tac >> irule appHole_images >> metis_tac []) >>
  Induct >>
  simp [CL_Expr_fvarsBelow_def, CL_Expr_replaceApps_def, CL_Expr_replaceFVars_def] >>
  rpt strip_tac >> gvs [] >>
  qmatch_goalsub_abbrev_tac `CL_Expr_appHoleQ f1 b k ee` >>
  qpat_x_assum `!e. OPTION_MAP _ _ = _` (qspec_then `ee` mp_tac) >>
  Cases_on `CL_Expr_appHoleQ f1 b k ee` >>
  Cases_on `CL_Expr_appHoleQ f2 b k ee` >>
  unabbrev_all_tac >> gvs [CL_Option_getD_def, CL_Expr_replaceFVars_def]
QED

(* Lean: ConLeche.Expr.substFvars_eq_replaceFVars  Verify_SubstFvars.lean:407 *)
Theorem CL_Expr_substFvars_eq_replaceFVars:
  !(b:num) (D:num) (s:num -> CL_Expr) (t:CL_Expr).
    CL_Expr_fvarsBelow b t ==>
    CL_Expr_substFvars b D s t = CL_Expr_replaceFVars (\(i:num). if i < b then SOME (s i) else NONE) t
Proof
  rpt gen_tac >> qid_spec_tac `t` >> Induct >>
  simp [CL_Expr_fvarsBelow_def, CL_Expr_substFvars_def, CL_Expr_replaceFVars_def,
        CL_Option_getD_def]
QED

Theorem index_member[local]:
  !xs (c:'a). MEM c xs ==>
    CL_List_idxOf c xs < LENGTH xs /\ EL (CL_List_idxOf c xs) xs = c
Proof
  Induct >> simp [CL_List_idxOf_def] >> rpt gen_tac >>
  Cases_on `h = c` >> gvs [GSYM ADD1]
QED

Theorem frame_hole_agrees[local]:
  LENGTH ds = n /\ LENGTH gnames <= LENGTH holes /\
  (!c. MEM c gnames <=> MEM c names) /\
  (!i. i < LENGTH names ==> s (n + i) =
    CL_List_getD holes (CL_List_idxOf (CL_List_getD names i CL_Name_anonymous) gnames)
      CL_instInhabitedExpr) ==>
  !c v h1 h2. CL_nestCanonSub gnames us n c v = SOME h1 ==>
    CL_nestCanonSub names us n c v = SOME h2 ==>
    CL_Expr_replaceFVars (CL_nestKeyMap ds holes) h1 =
    CL_Expr_replaceFVars (\i. if i < n + LENGTH names then SOME (s i) else NONE) h2
Proof
  strip_tac >> rpt gen_tac >>
  Cases_on `v = us /\ MEM c gnames`
  >- (`v = us /\ MEM c names` by metis_tac [] >>
      `CL_List_idxOf c gnames < LENGTH gnames` by metis_tac [index_member] >>
      `CL_List_idxOf c names < LENGTH names /\ EL (CL_List_idxOf c names) names = c` by
        metis_tac [index_member] >>
      `CL_List_idxOf c gnames < LENGTH holes` by decide_tac >>
      `n + CL_List_idxOf c names < n + LENGTH names` by decide_tac >>
      `~(n + CL_List_idxOf c gnames < n)` by decide_tac >>
      simp [CL_Expr_nestCanonSub_eq] >>
      qpat_x_assum `!i. _ ==> s _ = _` (qspec_then `CL_List_idxOf c names` mp_tac) >>
      simp [CL_Expr_replaceFVars_def, CL_nestKeyMap_def, CL_List_getD_def,
            oEL_THM, CL_Option_getD_def] >>
      rpt strip_tac >> gvs [CL_Expr_replaceFVars_def, CL_nestKeyMap_def, oEL_THM, CL_Option_getD_def])
  >> `~(v = us /\ MEM c names)` by metis_tac [] >> simp [CL_Expr_nestCanonSub_eq]
QED

Theorem frame_ph_member[local]:
  MEM a (CL_nestPhs n) ==>
  (?i. i < n /\ a = CL_Expr_fvar i (CL_Expr_sort CL_Level_zero))
Proof
  simp [CL_nestPhs_def, MEM_MAP, MEM_COUNT_LIST] >> metis_tac []
QED

Theorem frame_canon_bound[local]:
  ~CL_Expr_hasFvar e /\ CL_nestCanonCrest names (MAP CL_Level_param lps) n e = SOME AA ==>
  CL_Expr_fvarsBelow (n + LENGTH names) (CL_Expr_instantiateLevelParams lps us AA)
Proof
  strip_tac >> irule CL_Expr_fvarsBelow_instantiateLevelParams' >>
  irule CL_Expr_WScoped_fvarsBelow >> irule CL_Expr_WScoped_of_leaves >>
  gen_tac >> strip_tac >>
  `?i. i < n + LENGTH names /\ l = (i, CL_Expr_sort CL_Level_zero)` by
    metis_tac [CL_fvarLeaves_nestCanonCrest] >>
  gvs [CL_Expr_WScoped_def]
QED

(* Lean: ConLeche.Expr.frameCrest_eq  Verify_SubstFvars.lean:438 *)
Theorem CL_Expr_frameCrest_eq:
  !(names:CL_Name list) (gnames:CL_Name list) (lps:CL_Name list) (n:num) (us:CL_Level list) (ds:CL_Expr list) (holes:CL_Expr list) (b:num) (D:num) (s:num -> CL_Expr).
    b = n + LENGTH names ==>
    MAP (CL_Level_subst lps us) (MAP CL_Level_param lps) = us ==>
    LENGTH ds = n ==>
    (!(c:CL_Name). MEM c gnames <=> MEM c names) ==>
    (!(i:num). i < n ==> s i = CL_List_getD ds i CL_instInhabitedExpr) ==>
    (!(mm:num).
       mm < LENGTH names ==>
       s (n + mm) =
         CL_List_getD holes (CL_List_idxOf (CL_List_getD names mm CL_Name_anonymous) gnames)
           CL_instInhabitedExpr) ==>
    LENGTH gnames <= LENGTH holes ==>
    (!(e:CL_Expr) (A:CL_Expr).
       ~CL_Expr_hasFvar e ==>
       ~CL_Expr_nestOcc names 0 0 A ==>
       CL_nestCanonCrest names (MAP CL_Level_param lps) n e = SOME A ==>
       CL_nestCrest gnames us ds holes (CL_Expr_instantiateLevelParams lps us e) =
         SOME (CL_Expr_substFvars b D s (CL_Expr_instantiateLevelParams lps us A)))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  qpat_x_assum `b = _` SUBST_ALL_TAC >>
  `?t. CL_instPisWith (CL_nestPhs n) e = SOME t /\
       A = CL_Expr_replaceApps (CL_nestCanonSub names (MAP CL_Level_param lps) n) 0 n t` by
    (Cases_on `CL_instPisWith (CL_nestPhs n) e` >> fs [CL_nestCanonCrest_def] >>
     metis_tac []) >>
  pop_assum strip_assume_tac >>
  `CL_instPisWith (CL_nestPhs n) (CL_Expr_instantiateLevelParams lps us e) =
     SOME (CL_Expr_instantiateLevelParams lps us t)` by
    (mp_tac (Q.SPECL [`lps`, `us`, `CL_nestPhs n`, `e`, `t`]
      CL_Expr_instPisWith_instantiateLevelParams) >>
     simp [CL_Expr_nestPhs_instantiateLevelParams] >>
     disch_then irule >> metis_tac [frame_ph_member]) >>
  `CL_Expr_fvarsBelow n (CL_Expr_instantiateLevelParams lps us t)` by
    (irule CL_Expr_fvarsBelow_instantiateLevelParams' >> irule CL_Expr_WScoped_fvarsBelow >>
     mp_tac (Q.SPECL [`n`, `CL_nestPhs n`, `e`, `t`] CL_wscoped_instPisWith) >>
     simp [CL_Expr_WScoped_of_not_hasFvar] >> disch_then irule >>
     gen_tac >> strip_tac >> drule_then strip_assume_tac frame_ph_member >>
     gvs [CL_Expr_WScoped_def]) >>
  `CL_Expr_fvarsBelow (n + LENGTH names) (CL_Expr_instantiateLevelParams lps us A)` by
    (irule frame_canon_bound >> metis_tac []) >>
  `CL_Expr_replaceApps (CL_nestCanonSub names us n) 0 n (CL_Expr_instantiateLevelParams lps us t) =
      CL_Expr_instantiateLevelParams lps us A` by
    (qpat_x_assum `A = _` SUBST_ALL_TAC >>
     irule CL_Expr_replaceApps_canon_instantiateLevelParams >> simp []) >>
  `CL_Expr_substFvars (n + LENGTH names) D s (CL_Expr_instantiateLevelParams lps us A) =
     CL_Expr_replaceFVars (\i. if i < n + LENGTH names then SOME (s i) else NONE)
       (CL_Expr_instantiateLevelParams lps us A)` by
    simp [CL_Expr_substFvars_eq_replaceFVars] >>
  qpat_x_assum `A = _` kall_tac >>
  qpat_x_assum `CL_Expr_substFvars _ _ _ _ = _` (fn th => PURE_REWRITE_TAC [th]) >>
  simp [CL_nestCrest_def, CL_nestCanonCrest_def] >>
  qpat_x_assum `CL_Expr_replaceApps (CL_nestCanonSub names us n) _ _ _ = _`
    (fn th => PURE_REWRITE_TAC [GSYM th]) >>
  irule (Q.SPECL [`CL_nestCanonSub gnames us n`, `CL_nestCanonSub names us n`,
                 `CL_nestKeyMap ds holes`, `\i. if i < n + LENGTH names then SOME (s i) else NONE`,
                 `0`, `n`, `n`] CL_Expr_replaceApps_replaceFVars_congr) >>
  rpt conj_tac >>
  FIRST [(match_mp_tac (GEN_ALL frame_hole_agrees) >> simp [] >> NO_TAC),
         (rpt strip_tac >>
          fs [CL_nestKeyMap_def, CL_List_getD_def, oEL_THM, CL_Option_getD_def] >> NO_TAC),
         (rpt gen_tac >> simp [CL_Expr_nestCanonSub_eq] >> rw [])]
QED
