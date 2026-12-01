Theory CL3_Model_Inductives_PosDerivTie_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Inductives_Positivity CLT_Kernel_Env
  CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Name CLT_Verify_Shift CL_Verify_Subst_1 CL_T3FEnvOk
  CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CL_Kernel_Name_1 CL3_Kernel_Inductives_BlockInstall_1
  CL3_Kernel_Inductives_Positivity_1 CL3_Model_Cover_1 CL3_Model_Cover_2 CL3_Model_Cover_3 CL3_Model_Cover_4
  CL3_Model_Cover_5 CL3_Model_Inductives_TargetNodeRb_1 CL3_Verify_Inductives_ClassMatchRun_1
  CL3_Verify_Inductives_ClassMatchRun_2 CL3_Verify_Inductives_PosDeriv_1 CL3_Verify_Inductives_PosDeriv_2
  CL3_Verify_Inductives_PosDeriv_3 CL3_Verify_Inductives_PosNodes_1 CL3_Verify_Inductives_ReplaceApps_1
  CL3_Verify_Inductives_ReplaceApps_2 CL3_Verify_Inductives_ReplaceApps_3 CL3_Verify_Inductives_ReplaceApps_4
  CL3_Verify_Inductives_NestScope_1 CL3_Verify_Inductives_NestScope_2 CL3_Verify_Inductives_HoleBack_1
  CL3_Model_Inductives_DeclaredShapes_1 CL3_Model_Inductives_DeclaredShapes_2
  CL3_Model_Inductives_DeclaredShapes_3 CL3_Model_Inductives_DeclaredShapes_4 CL3_Model_Inductives_BlockCover_1
  CL3_Model_Inductives_BlockCover_2 CL3_Model_Inductives_BlockCover_3 CL3_Model_Inductives_BlockCover_4
  CL3_Model_Inductives_BlockCover_5
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.PosTree.mem_forest_iff  Model_Inductives_PosDerivTie.lean:53 *)
Theorem CL_Model_PosTree_mem_forest_iff:
  !(u:CL_PosTree) (ts:CL_PosTree list).
    MEM u (CL_PosTree_forest ts) <=> (?(k:CL_PosTree). MEM k ts /\ MEM u (CL_PosTree_nodes k))
Proof
  gen_tac >> Induct_on `ts` >> simp [CL_PosTree_nodes_def, MEM_APPEND] >>
  metis_tac []
QED

Theorem mkAppN_erased_list_rel[local]:
  !ass bs. LIST_REL CL_Expr_ErasedEq ass bs ==>
    !f g. CL_Expr_ErasedEq f g ==>
      CL_Expr_ErasedEq (CL_Expr_mkAppN f ass) (CL_Expr_mkAppN g bs)
Proof
  Induct_on `ass` >> gen_tac >> Cases_on `bs` >>
  simp [CL_Expr_mkAppN_def] >> rpt strip_tac >>
  first_x_assum irule >> simp [CL_Expr_ErasedEq_def]
QED

(* Lean: ConLeche.Model.erasedEq_mkAppN_congr  Model_Inductives_PosDerivTie.lean:62 *)
Theorem CL_Model__erasedEq_mkAppN_congr:
  !(ass:CL_Expr list) (bs:CL_Expr list) (f:CL_Expr) (g:CL_Expr).
    CL_Expr_ErasedEq f g ==>
    LENGTH ass = LENGTH bs ==>
    (!(q:num). q < LENGTH ass ==> q < LENGTH bs ==> CL_Expr_ErasedEq (EL q ass) (EL q bs)) ==>
    CL_Expr_ErasedEq (CL_Expr_mkAppN f ass) (CL_Expr_mkAppN g bs)
Proof
  rpt strip_tac >> irule mkAppN_erased_list_rel >>
  simp [LIST_REL_EL_EQN] >> metis_tac []
QED

(* Lean: ConLeche.Model.seed_readback_gen  Model_Inductives_PosDerivTie.lean:75 *)
Theorem CL_Model_seed_readback_gen:
  !(nP:num) (k:num) (f:CL_Name -> CL_Level list -> CL_Expr option) (g:num -> CL_Expr option) (h:num -> CL_Expr option).
    (!(e:CL_Expr) (r:CL_Expr).
       CL_Expr_appHoleQ f 0 nP e = SOME r ==>
       (?(j:num) (ty:CL_Expr) (ty':CL_Expr) (R:CL_Expr).
          r = CL_Expr_fvar (nP + j) ty /\
          j < k /\
          g (nP + j) = SOME (CL_Expr_fvar (nP + j) ty') /\
          h (nP + j) = SOME R /\
          CL_Expr_ErasedEq e R)) ==>
    (!(i:num). i < nP ==> (?(ty:CL_Expr). g i = SOME (CL_Expr_fvar i ty))) ==>
    (!(i:num). i < nP ==> h i = NONE) ==>
    (!(x:CL_Expr).
       CL_Expr_fvarsBelow nP x ==>
       CL_Expr_fvarsBelow (nP + k) (CL_Expr_replaceFVars g (CL_Expr_replaceApps f 0 nP x)) /\
       CL_Expr_ErasedEq x (CL_Expr_replaceFVars h (CL_Expr_replaceFVars g (CL_Expr_replaceApps f 0 nP x))))
Proof
  rpt gen_tac >> disch_tac >> strip_tac >> strip_tac >>
  `!e r. CL_Expr_appHoleQ f 0 nP e = SOME r ==>
      CL_Expr_fvarsBelow (nP + k) (CL_Expr_replaceFVars g r) /\
      CL_Expr_ErasedEq e (CL_Expr_replaceFVars h (CL_Expr_replaceFVars g r))` by
    (rpt gen_tac >> disch_tac >> first_x_assum drule >>
     strip_tac >> gvs [CL_Expr_replaceFVars_def, CL_Option_getD_def,
                      CL_Expr_fvarsBelow_def] >> intLib.ARITH_TAC) >>
  Induct_on `x` >>
  simp [CL_Expr_replaceApps_app, CL_Expr_replaceApps_const, CL_Expr_replaceApps_def,
        CL_Expr_replaceFVars_def, CL_Expr_fvarsBelow_def, CL_Expr_ErasedEq_def] >>
  rpt strip_tac >>
  TRY (BasicProvers.TOP_CASE_TAC >>
       fs [CL_Expr_replaceFVars_def, CL_Expr_fvarsBelow_def, CL_Expr_ErasedEq_def] >>
       first_x_assum (drule_then strip_assume_tac) >> fs []) >>
  TRY (qpat_x_assum `!i. _ ==> ?ty. _` (drule_then strip_assume_tac) >>
       simp [CL_Option_getD_def, CL_Expr_replaceFVars_def, CL_Expr_fvarsBelow_def,
             CL_Expr_ErasedEq_def] >> intLib.ARITH_TAC) >>
  fs []
QED

(* Lean: ConLeche.Model.erasedEqs_map  Model_Inductives_PosDerivTie.lean:153 *)
Theorem CL_Model_erasedEqs_map:
  !(f:CL_Expr -> CL_Expr) (xs:CL_Expr list).
    (!(x:CL_Expr). MEM x xs ==> CL_Expr_ErasedEq x (f x)) ==> CL_ErasedEqs xs (MAP f xs)
Proof
  gen_tac >> Induct_on `xs` >> simp [CL_ErasedEqs_def] >> metis_tac []
QED

Theorem seed_readback_hit[local]:
  !ctx holes. CL_nestHoles ctx = SOME holes ==>
    (!i. i < ctx.nP ==> ?ty. oEL i ctx.params = SOME (CL_Expr_fvar i ty)) ==>
    LENGTH ctx.params = ctx.nP ==>
    !e r. CL_Expr_appHoleQ
      (CL_nestCanonSub ctx.names (MAP CL_Level_param ctx.lps) ctx.nP) 0 ctx.nP e = SOME r ==>
    ?j ty ty' R. r = CL_Expr_fvar (ctx.nP + j) ty /\ j < LENGTH ctx.names /\
      CL_nestKeyMap ctx.params holes (ctx.nP + j) = SOME (CL_Expr_fvar (ctx.nP + j) ty') /\
      CL_nestHoleImg ctx [] (ctx.nP + j) = SOME R /\ CL_Expr_ErasedEq e R
Proof
  rpt gen_tac >> strip_tac >> strip_tac >> strip_tac >> rpt gen_tac >>
  simp [CL_Expr_appHoleQ_def] >>
  Cases_on `CL_Expr_phAppQ 0 e ctx.nP` >> simp [] >>
  PairCases_on `x` >> simp [] >> strip_tac >>
  drule_then strip_assume_tac CL_nestCanonSub_some >> gvs [] >>
  drule_then strip_assume_tac CL_Expr_phAppQ_spine >>
  drule_all_then strip_assume_tac CL_nestHoles_getElemQ >>
  qexistsl_tac [`ty`,
                `CL_Expr_mkAppN (CL_Expr_const x0 (MAP CL_Level_param ctx.lps)) ctx.params`] >>
  simp [CL_nestKeyMap_def, CL_nestHoleImg_def, CL_NestCtx_hiAt_def,
        CL_List_getD_def, CL_Option_getD_def] >>
  irule CL_Model__erasedEq_mkAppN_congr >> simp [CL_Expr_ErasedEq_rfl] >>
  rpt strip_tac >>
  `oEL q args = SOME (EL q args)` by simp [oEL_THM] >>
  `?tyq. EL q args = CL_Expr_fvar q tyq` by metis_tac [ADD_CLAUSES] >>
  `oEL q ctx.params = SOME (EL q ctx.params)` by simp [oEL_THM] >>
  `?typ. EL q ctx.params = CL_Expr_fvar q typ` by metis_tac [SOME_11] >>
  gvs [CL_Expr_ErasedEq_def]
QED

(* Lean: ConLeche.Model.seed_readback  Model_Inductives_PosDerivTie.lean:160 *)
Theorem CL_Model_seed_readback:
  !(ctx:CL_NestCtx) (holes:CL_Expr list).
    CL_nestHoles ctx = SOME holes ==>
    (!(i:num). i < ctx.nP ==> (?(ty:CL_Expr). oEL i ctx.params = SOME (CL_Expr_fvar i ty))) ==>
    LENGTH ctx.params = ctx.nP ==>
    (!(II:CL_Name) (us:CL_Level list) (ds:CL_Expr list) (nPc:num).
       (!(x:CL_Expr). MEM x ds ==> CL_Expr_fvarsBelow ctx.nP x) ==>
       CL_ErasedEqs ds (MAP (CL_Model_nodeRb ctx []) (FST (CL_nestSeedOf ctx holes II us ds nPc)).ds))
Proof
  rpt strip_tac >> simp [CL_nestSeedOf_def, MAP_MAP_o, combinTheory.o_DEF,
                         CL_Model_nodeRb_def] >>
  irule CL_Model_erasedEqs_map >> rpt strip_tac >>
  mp_tac (Q.SPECL [`(ctx:CL_NestCtx).nP`, `LENGTH (ctx:CL_NestCtx).names`,
    `CL_nestCanonSub (ctx:CL_NestCtx).names (MAP CL_Level_param ctx.lps) ctx.nP`,
    `CL_nestKeyMap (ctx:CL_NestCtx).params holes`, `CL_nestHoleImg ctx []`]
    CL_Model_seed_readback_gen) >>
  impl_tac >-
    (qpat_x_assum `CL_nestHoles ctx = SOME holes` (fn hh =>
     qpat_x_assum `!i. _ ==> ?ty. oEL i _ = _` (fn hp =>
     qpat_x_assum `LENGTH _ = _` (fn hl =>
       ACCEPT_TAC (MATCH_MP (MATCH_MP (MATCH_MP seed_readback_hit hh) hp) hl))))) >>
  impl_tac >- (fs [CL_nestKeyMap_def]) >>
  impl_tac >- simp [CL_Model_nestHoleImg_none_of_lt] >>
  disch_then (qspec_then `x` mp_tac) >> simp []
QED

Theorem find_append_pos_tie[local]:
  !l r P. FIND P (l ++ r) =
    case FIND P l of NONE => FIND P r | SOME a => SOME a
Proof
  Induct >> simp [FIND_thm] >> rw []
QED

Theorem find_some_pos_tie[local]:
  !l P a. FIND P l = SOME a ==> MEM a l /\ P a
Proof
  Induct >> simp [FIND_thm] >> rw [] >> gvs [] >> metis_tac []
QED

(* Lean: ConLeche.Model.nestContainer_consBlockCtors  Model_Inductives_PosDerivTie.lean:211 *)
Theorem CL_Model_nestContainer_consBlockCtors:
  !(envI:CL_Env) (nP:num) (groups:(CL_Name # (CL_ConstantVal # num) list) list) (names:CL_Name list).
    (!(g:CL_Name # (CL_ConstantVal # num) list).
       MEM g groups ==>
       (!(c:CL_ConstantVal # num).
          MEM c (SND g) ==>
          CL_Env_findQ envI (FST c).name = NONE /\
          (!(CC:CL_Name).
             IS_SOME (CL_Model_ctorEntry CC (CL_ConstantInfo_ctorInfo (FST c) nP (SND c) (FST g))) ==>
             MEM CC names))) ==>
    (!(II:CL_Name).
       ~MEM II names ==>
       (!(cv:CL_ConstantVal) (caps:CL_IndCaps).
          CL_Env_findQ (CL_consBlockCtors nP groups envI) II = SOME (CL_ConstantInfo_indInfo cv caps) ==>
          CL_nestContainer (CL_Model_envCtx (CL_consBlockCtors nP groups envI)) II =
            CL_nestContainer (CL_Model_envCtx envI) II))
Proof
  rpt strip_tac >>
  qabbrev_tac `new = REVERSE (FLAT (MAP (\g. MAP
    (\c. CL_ConstantInfo_ctorInfo (FST c) nP (SND c) (FST g)) (SND g)) groups))` >>
  `!c. MEM c new ==> ?g a. MEM g groups /\ MEM a (SND g) /\
     c = CL_ConstantInfo_ctorInfo (FST a) nP (SND a) (FST g)` by
    (simp [Abbr `new`, MEM_FLAT, MEM_MAP, PULL_EXISTS] >> metis_tac []) >>
  `!n. CL_Env_findQ (CL_consBlockCtors nP groups envI) n =
     case FIND (\x. CL_ConstantInfo_name x = n) new of
       NONE => CL_Env_findQ envI n | SOME c => SOME c` by
    simp [CL_Env_findQ_def, CL_Model_consBlockCtors_consts, find_append_pos_tie,
          Abbr `new`] >>
  `CL_Env_findQ envI II = SOME (CL_ConstantInfo_indInfo cv caps)` by
    (Cases_on `FIND (\x. CL_ConstantInfo_name x = II) new` >> gvs [] >>
     drule_then strip_assume_tac find_some_pos_tie >>
     first_x_assum drule >> strip_tac >> gvs []) >>
  irule CL_Model_nestContainer_congr >> conj_tac >| [ALL_TAC, metis_tac []] >>
  gen_tac >> simp [CL_Model_ctorLook_def] >>
  Cases_on `FIND (\x. CL_ConstantInfo_name x = n) new` >> simp [] >>
  drule_then strip_assume_tac find_some_pos_tie >>
  `?g a. MEM g groups /\ MEM a (SND g) /\
     x = CL_ConstantInfo_ctorInfo (FST a) nP (SND a) (FST g)` by metis_tac [] >>
  gvs [CL_ConstantInfo_name_def, CL_ConstantInfo_toConstantVal_def] >>
  `CL_Env_findQ envI (FST a).name = NONE` by metis_tac [] >> simp [] >>
  Cases_on `CL_Model_ctorEntry II (CL_ConstantInfo_ctorInfo (FST a) nP (SND a) (FST g))` >>
  gvs [] >> metis_tac [IS_SOME_DEF]
QED
