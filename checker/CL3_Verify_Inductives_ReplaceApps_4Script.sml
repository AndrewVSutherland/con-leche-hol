Theory CL3_Verify_Inductives_ReplaceApps_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Prelude CLT3_Prelude CLT_Kernel_Name CLT_Kernel_ExprOps CL_Verify_Leaves_1 CL_Verify_Shift_1 CLT_Verify_Shift
  CLT3_Kernel_Inductives_Positivity CL_Kernel_Name_1 CL_Kernel_Expr_1 CL_Kernel_Expr_2
  CL3_Kernel_Inductives_Positivity_1 CL3_Verify_Inductives_ReplaceApps_1 CL3_Verify_Inductives_ReplaceApps_2
  CL3_Verify_Inductives_ReplaceApps_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Expr.fvarLeaves_replaceFVars  Verify_Inductives_ReplaceApps.lean:433 *)
Theorem CL_Expr_fvarLeaves_replaceFVars:
  !(g:num -> CL_Expr option) (e:CL_Expr) (l:num # CL_Expr).
    MEM l (CL_Expr_fvarLeaves (CL_Expr_replaceFVars g e)) ==>
    (?(i:num) (ty:CL_Expr).
       MEM (i, ty) (CL_Expr_fvarLeaves e) /\
       g i = NONE /\
       MEM l (CL_Expr_fvarLeaves (CL_Expr_fvar i ty)) /\
       MEM (i, ty) (CL_Expr_fvarLeaves (CL_Expr_replaceFVars g e))) \/
    (?(i:num) (a:CL_Expr). g i = SOME a /\ MEM l (CL_Expr_fvarLeaves a))
Proof
  gen_tac >> Induct >>
  simp [CL_Expr_replaceFVars_def, CL_Expr_fvarLeaves_def, MEM_APPEND] >-
    (rpt gen_tac >> Cases_on `g n` >> simp [CL_Option_getD_def, CL_Expr_fvarLeaves_def] >>
     disch_tac
     >- (disj1_tac >> qexistsl_tac [`n`, `e`] >> simp []) >>
     disj2_tac >> qexistsl_tac [`n`, `x`] >> simp []) >>
  rpt gen_tac >> strip_tac >> first_x_assum drule >> strip_tac >>
  (FIRST [
    rename1 `g i = NONE` >> rename1 `MEM l (CL_Expr_fvarLeaves (CL_Expr_fvar i ty))` >>
    disj1_tac >> qexistsl_tac [`i`, `ty`] >> fs [CL_Expr_fvarLeaves_def],
    rename1 `g i = SOME a` >> disj2_tac >> qexistsl_tac [`i`, `a`] >> simp []
  ])
QED

(* Lean: ConLeche.fvarLeaves_instPisWith  Verify_Inductives_ReplaceApps.lean:503 *)
Theorem CL_fvarLeaves_instPisWith:
  !(ass:CL_Expr list) (e:CL_Expr) (r:CL_Expr).
    CL_instPisWith ass e = SOME r ==>
    (!(l:num # CL_Expr).
       MEM l (CL_Expr_fvarLeaves r) ==>
       MEM l (CL_Expr_fvarLeaves e) \/ (?(a:CL_Expr). MEM a ass /\ MEM l (CL_Expr_fvarLeaves a)))
Proof
  Induct_on `ass` >> simp [CL_instPisWith_def] >>
  rpt gen_tac >> Cases_on `e` >>
  simp [CL_instPisWith_def, CL_Expr_fvarLeaves_def, MEM_APPEND] >>
  metis_tac [CL_Expr_fvarLeaves_instantiate1]
QED

(* Lean: ConLeche.wscoped_instPisWith  Verify_Inductives_ReplaceApps.lean:521 *)
Theorem CL_wscoped_instPisWith:
  !(d:num) (ass:CL_Expr list) (e:CL_Expr) (r:CL_Expr).
    (!(a:CL_Expr). MEM a ass ==> CL_Expr_WScoped d a) ==>
    CL_Expr_WScoped d e ==>
    CL_instPisWith ass e = SOME r ==>
    CL_Expr_WScoped d r
Proof
  gen_tac >> Induct_on `ass` >> simp [CL_instPisWith_def] >>
  rpt gen_tac >> Cases_on `e` >>
  simp [CL_instPisWith_def, CL_Expr_WScoped_def] >>
  metis_tac [CL_Expr_WScoped_instantiate1_gen]
QED

(* Lean: ConLeche.fvarLeaves_nestPhs  Verify_Inductives_ReplaceApps.lean:537 *)
Theorem CL_fvarLeaves_nestPhs:
  !(n:num) (x:CL_Expr).
    MEM x (CL_nestPhs n) ==>
    (!(l:num # CL_Expr).
       MEM l (CL_Expr_fvarLeaves x) ==> (?(i:num). i < n /\ l = (i, CL_Expr_sort CL_Level_zero)))
Proof
  simp [CL_nestPhs_def, MEM_MAP, MEM_COUNT_LIST, PULL_EXISTS] >>
  simp [CL_Expr_fvarLeaves_def]
QED

Theorem idx_go_hit[local]:
  !xs (p:'a -> bool) i m.
    CL_List_findIdxQ_go p xs i = SOME m ==>
    ?k x. k < LENGTH xs /\ oEL k xs = SOME x /\ p x /\ m = i + k
Proof
  Induct >> simp [CL_List_findIdxQ_go_def] >>
  rpt gen_tac >> IF_CASES_TAC >> simp []
  >- (strip_tac >> qexists_tac `h` >> simp [oEL_def]) >>
  strip_tac >> first_x_assum drule >> strip_tac >>
  qexistsl_tac [`SUC k`, `x`] >> simp [oEL_def] >> decide_tac
QED

(* Lean: ConLeche.nestCanonSub_some  Verify_Inductives_ReplaceApps.lean:546 *)
Theorem CL_nestCanonSub_some:
  !(names:CL_Name list) (us:CL_Level list) (n:num) (c:CL_Name) (v:CL_Level list) (h:CL_Expr).
    CL_nestCanonSub names us n c v = SOME h ==>
    (?(m:num).
       m < LENGTH names /\
       oEL m names = SOME c /\
       v = us /\
       h = CL_Expr_fvar (n + m) (CL_Expr_sort CL_Level_zero))
Proof
  rpt gen_tac >> Cases_on `v = us` >>
  simp [CL_nestCanonSub_def, OPTION_MAP_EQ_SOME, CL_List_findIdxQ_def] >>
  strip_tac >> drule idx_go_hit >> simp [] >> strip_tac >>
  qexists_tac `k` >> gvs []
QED

(* Lean: ConLeche.fvarLeaves_nestCanonCrest  Verify_Inductives_ReplaceApps.lean:558 *)
Theorem CL_fvarLeaves_nestCanonCrest:
  !(names:CL_Name list) (us:CL_Level list) (n:num) (cty:CL_Expr) (A:CL_Expr).
    ~CL_Expr_hasFvar cty ==>
    CL_nestCanonCrest names us n cty = SOME A ==>
    (!(l:num # CL_Expr).
       MEM l (CL_Expr_fvarLeaves A) ==>
       (?(i:num). i < n + LENGTH names /\ l = (i, CL_Expr_sort CL_Level_zero)))
Proof
  rw [CL_nestCanonCrest_def, OPTION_MAP_EQ_SOME] >>
  drule CL_Expr_fvarLeaves_replaceApps >> strip_tac
  >- (drule_all CL_fvarLeaves_instPisWith >> strip_tac
      >- (drule CL_Expr_fvarLeaves_eq_nil_of_not_hasFvar >> strip_tac >> fs []) >>
      drule_all CL_fvarLeaves_nestPhs >> strip_tac >>
      qexists_tac `i` >> simp [] >> decide_tac) >>
  drule CL_nestCanonSub_some >> strip_tac >>
  fs [CL_Expr_fvarLeaves_def] >>
  qexists_tac `n + m` >> simp [LT_ADD_LCANCEL]
QED

(* Lean: ConLeche.fvarLeaves_nestCrest  Verify_Inductives_ReplaceApps.lean:575 *)
Theorem CL_fvarLeaves_nestCrest:
  !(names:CL_Name list) (us:CL_Level list) (ds:CL_Expr list) (holes:CL_Expr list) (cty:CL_Expr) (crest:CL_Expr).
    ~CL_Expr_hasFvar cty ==>
    LENGTH names <= LENGTH holes ==>
    CL_nestCrest names us ds holes cty = SOME crest ==>
    (!(l:num # CL_Expr).
       MEM l (CL_Expr_fvarLeaves crest) ==>
       (?(a:CL_Expr). MEM a (ds ++ holes) /\ MEM l (CL_Expr_fvarLeaves a)))
Proof
  rw [CL_nestCrest_def, OPTION_MAP_EQ_SOME] >>
  drule CL_Expr_fvarLeaves_replaceFVars >> strip_tac
  >- (drule_all CL_fvarLeaves_nestCanonCrest >> strip_tac >>
      gvs [] >> rename1 `CL_nestKeyMap ds holes k = NONE` >>
      Cases_on `k < LENGTH ds` >> fs [CL_nestKeyMap_def, oEL_THM] >>
      gvs [] >> CCONTR_TAC >> decide_tac) >>
  rename1 `CL_nestKeyMap ds holes k = SOME a` >>
  Cases_on `k < LENGTH ds` >> gvs [CL_nestKeyMap_def, oEL_EQ_EL, MEM_APPEND]
  >- (qexists_tac `EL k ds` >> simp [EL_MEM]) >>
  qexists_tac `EL (k - LENGTH ds) holes` >> simp [EL_MEM]
QED

(* Lean: ConLeche.WScoped_nestCrest  Verify_Inductives_ReplaceApps.lean:598 *)
Theorem CL_WScoped_nestCrest:
  !(names:CL_Name list) (us:CL_Level list) (ds:CL_Expr list) (holes:CL_Expr list) (d:num) (cty:CL_Expr) (crest:CL_Expr).
    ~CL_Expr_hasFvar cty ==>
    LENGTH names <= LENGTH holes ==>
    (!(x:CL_Expr). MEM x (ds ++ holes) ==> CL_Expr_WScoped d x) ==>
    CL_nestCrest names us ds holes cty = SOME crest ==>
    CL_Expr_WScoped d crest
Proof
  rpt strip_tac >> irule CL_Expr_WScoped_of_leaves >> rpt strip_tac >>
  drule_all CL_fvarLeaves_nestCrest >> strip_tac >>
  first_x_assum drule >> strip_tac >>
  drule_all CL_Expr_WScoped_leaves >> simp []
QED
