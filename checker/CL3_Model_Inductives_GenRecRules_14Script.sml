Theory CL3_Model_Inductives_GenRecRules_14
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Kernel_Expr CLT_Verify_Denote_VClosed CLT_Kernel_Name CLT_Semantics_Interp CL_Semantics_Interp_1
  CLT_Kernel_ExprOps CL_Verify_InferLemmas_1 CLT_Kernel_Env CLT_SetTheory_Core CLT_Model_Env_EnvModel
  CL_Verify_Denote_Lemmas_1 CLT_Verify_Denote_Lemmas CLT_Verify_Denote CLT_Semantics_Tower_TowerKit
  CL3_Model_Inductives_ClassRecKit_1 CL3_Model_Inductives_ClassRecKit_2 CL3_Model_Inductives_ClassRecKit_3
  CL3_Model_Inductives_ClassRecKit_4 CL3_Model_Inductives_ClassRecKit_5 CL3_Semantics_Tower_SumTower_1
  CL3_Semantics_Tower_SumTower_2 CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4
  CL3_Semantics_Tower_SumTower_5 CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7
  CL3_Semantics_Tower_SumTower_8 CL3_Semantics_Tower_SumTower_9 CL3_Semantics_Tower_SumTower_10
  CL3_Semantics_Tower_SumTower_11 CL3_Semantics_Tower_SumTower_12 CL3_Semantics_Tower_SumTower_13
  CL3_Semantics_Tower_SumTower_14 CL3_Semantics_Tower_SumTower_15 CL3_Semantics_Tower_SumTower_16
  CL3_Semantics_Tower_SumTower_17 CL3_Semantics_Tower_SumTower_18 CL3_Semantics_Tower_SumTower_19
  CL3_Semantics_Tower_SumTower_20 CL3_Semantics_Tower_SumTower_21 CL3_Semantics_Tower_SumTower_22
  CL3_Semantics_Tower_SumTower_23 CL3_Semantics_Tower_SumTower_24 CL3_Model_Inductives_GenRuleFree_1
  CL3_Model_Inductives_GenRuleFree_2 CL3_Model_Inductives_GenRuleFree_3 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_Model_Inductives_GenRuleSyn_1 CL3_Model_Inductives_GenRuleSyn_2
  CL3_Model_Inductives_GenRuleSyn_3 CL3_Model_Inductives_GenRuleSyn_4 CL3_Model_Inductives_GenRuleSyn_5
  CL3_Model_Inductives_GenRuleSyn_6 CL3_Verify_Inductives_ClassGenScope_1 CL3_Verify_Inductives_ClassGenScope_2
  CL3_Verify_Inductives_ClassGenScope_3 CL3_Verify_Inductives_ClassGenScope_4
  CL3_Semantics_Tower_BlockRecTower_1 CL3_Semantics_Tower_BlockRecTower_2 CL3_Semantics_Tower_BlockRecTower_3
  CL3_Semantics_Tower_BlockRecTower_4 CL3_Semantics_Tower_BlockRecTower_5 CL3_Semantics_Tower_BlockRecTower_6
  CL3_Model_Inductives_GenRecRules_1 CL3_Model_Inductives_GenRecRules_2 CL3_Model_Inductives_GenRecRules_3
  CL3_Model_Inductives_GenRecRules_4 CL3_Model_Inductives_GenRecRules_5 CL3_Model_Inductives_GenRecRules_6
  CL3_Model_Inductives_GenRecRules_7 CL3_Model_Inductives_GenRecRules_8 CL3_Model_Inductives_GenRecRules_9
  CL3_Model_Inductives_GenRecRules_10 CL3_Model_Inductives_GenRecRules_11 CL3_Model_Inductives_GenRecRules_12
  CL3_Model_Inductives_GenRecRules_13 CL3_Model_Inductives_BlockRecData_1 CLT_Prelude
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem genIh_prefix[local]:
  !acv env psi d p xs.
    p <= d /\ p <= LENGTH xs /\
    (!k. k < p ==> ?ty. oEL k xs = SOME (CL_Expr_fvar k ty)) ==>
    MAP (\e. CL_Option_getD (CL_Verify_denote acv env psi d e)
                        CL_Term_instInhabitedTerm) (TAKE p xs) =
    CL_Semantics_prefVarsAV p (d - p)
Proof
  rpt strip_tac >>
  simp [CL_Semantics_prefVarsAV_def, LIST_EQ_REWRITE, LENGTH_COUNT_LIST,
        LENGTH_TAKE_EQ] >>
  rpt strip_tac >>
  rename1 `k < p` >>
  `k < LENGTH xs` by decide_tac >>
  qpat_x_assum `!j. j < p ==> ?ty. _` (qspec_then `k` mp_tac) >>
  simp [oEL_THM] >> strip_tac >>
  simp [EL_MAP, EL_TAKE, EL_COUNT_LIST, LENGTH_COUNT_LIST, CL_Verify_denote_def, CL_Option_getD_def] >>
  decide_tac
QED

(* Lean: ConLeche.Model.genIh_value  Model_Inductives_GenRecRules.lean:752 *)
Theorem CL_Model_genIh_value:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envC:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L envC m ==>
       (!(acv:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (env3:CL_Env) (psi:CL_Name -> num).
          (!(d:num) (e:CL_Expr).
             CL_Model_CBNF envC e ==> CL_Verify_denote m envC psi d e = CL_Verify_denote acv env3 psi d e) ==>
          (!(D:num) (rP:num) (tele:num) (KK:num) (t':num) (a:num -> 'V) (argE:CL_Expr) (bl:CL_Expr list) (call:CL_Expr).
             CL_Model_openLamsM tele argE D = SOME (bl, call) ==>
             CL_ScB D argE ==>
             (!(b:CL_Expr). MEM b bl ==> CL_Model_CBNF envC b) /\
             (!(e:CL_Expr). MEM e (DROP rP (CL_Expr_getAppArgs call)) ==> CL_Model_CBNF envC e) ==>
             (!(rn:CL_Name) (rlvls:CL_Level list).
                CL_Expr_getAppFn call = CL_Expr_const rn rlvls ==>
                rP < LENGTH (CL_Expr_getAppArgs call) ==>
                (!(k:num).
                   k < rP ==> (?(TT:CL_Expr). oEL k (CL_Expr_getAppArgs call) = SOME (CL_Expr_fvar k TT))) ==>
                rP <= D ==>
                0 < D ==>
                (!(L0:CL_Term_Term).
                   CL_Verify_denote acv env3 psi 0 (CL_Expr_const rn rlvls) = SOME L0 ==>
                   (!(rho':num -> 'V). CL_Semantics_interp L rho' L0 = a t') ==>
                   (!(L1:CL_Term_Term).
                      CL_Verify_denote acv env3 psi D argE = SOME L1 ==>
                      (!(sigma:num -> 'V) (sigmac:num -> 'V).
                         (!(i:num). i < D ==> sigma i = sigmac i) ==>
                         sigmac (D + (KK - 1 - t')) = a t' ==>
                         CL_Semantics_interp L sigma L1 =
                           CL_Semantics_interp L sigmac
                             (CL_Model_genIhAV KK rP D
                                (t',
                                 (CL_Model_readLamBs m envC psi D bl,
                                  (MAP
                                     (\(e:CL_Expr).
                                        CL_Option_getD (CL_Verify_denote m envC psi (D + LENGTH bl) e)
                                          CL_Term_instInhabitedTerm)
                                     (CL_List_dropLast (DROP rP (CL_Expr_getAppArgs call))),
                                   CL_Option_getD
                                     (CL_Verify_denote m envC psi (D + LENGTH bl)
                                        (CL_Model_GenRuleSyn_getLastD (DROP rP (CL_Expr_getAppArgs call))
                                           CL_instInhabitedExpr))
                                     CL_Term_instInhabitedTerm)))))))))))
Proof
  rpt strip_tac >>
  (* Read the lambda telescope and recover the call head and spine. *)
  drule_all CL_Model_denote_openLamsM >> strip_tac >>
  drule_all CL_Model_openLamsM_scoped >> strip_tac >>
  drule CL_Model_openLamsM_length >> strip_tac >>
  `CL_Model_readLamBs m envC psi D bl = CL_Model_readLamBs acv env3 psi D bl` by
    (irule CL_Model_readLamBs_cross >> qexists_tac `CL_Model_CBNF envC` >> simp []) >>
  `CL_Expr_mkAppN (CL_Expr_const rn rlvls) (CL_Expr_getAppArgs call) = call` by
    metis_tac [CL_Expr_mkAppN_getApp] >>
  `CL_Verify_denote acv env3 psi (D + tele)
     (CL_Expr_mkAppN (CL_Expr_const rn rlvls) (CL_Expr_getAppArgs call)) = SOME CC` by
    simp [] >>
  drule CL_Verify_denote_mkAppN_inv >> strip_tac >>
  `fa = L0` by
    (qpat_x_assum `CL_Verify_denote acv env3 psi (D + tele) (CL_Expr_const rn rlvls) = SOME fa`
       (mp_tac o ONCE_REWRITE_RULE [CL_Model_denote_const_depth]) >> simp []) >>
  drule CL_Model_denoteSpine_map >> strip_tac >>
  (* Read the prefix variables, then transfer the rest across valuations. *)
  `MAP (\e. CL_Option_getD (CL_Verify_denote acv env3 psi (D + tele) e)
                        CL_Term_instInhabitedTerm) (TAKE rP (CL_Expr_getAppArgs call)) =
    CL_Semantics_prefVarsAV rP (D - rP + LENGTH bl)` by
      (`D - rP + LENGTH bl = D + tele - rP` by decide_tac >>
       pop_assum SUBST1_TAC >> irule genIh_prefix >> simp [] >> decide_tac) >>
  `MAP (\e. CL_Option_getD (CL_Verify_denote acv env3 psi (D + tele) e)
                        CL_Term_instInhabitedTerm) (DROP rP (CL_Expr_getAppArgs call)) =
   MAP (\e. CL_Option_getD (CL_Verify_denote m envC psi (D + LENGTH bl) e)
                        CL_Term_instInhabitedTerm) (DROP rP (CL_Expr_getAppArgs call))` by
    (irule MAP_CONG >> simp [] >> metis_tac []) >>
  `vs = CL_Semantics_prefVarsAV rP (D - rP + LENGTH bl) ++
    MAP (\e. CL_Option_getD (CL_Verify_denote m envC psi (D + LENGTH bl) e)
                        CL_Term_instInhabitedTerm) (DROP rP (CL_Expr_getAppArgs call))` by
    (qpat_x_assum `vs = MAP _ _` (fn th => REWRITE_TAC [th]) >>
     qspecl_then [`rP`, `CL_Expr_getAppArgs call`] (mp_tac o REWRITE_RULE [MAP_APPEND] o AP_TERM
       ``MAP (\e. CL_Option_getD (CL_Verify_denote acv env3 psi (D + tele) e)
                        CL_Term_instInhabitedTerm)``) TAKE_DROP >> simp []) >>
  `DROP rP (CL_Expr_getAppArgs call) <> []` by
    simp [DROP_EQ_NIL] >>
  qpat_x_assum `vs = MAP _ _` kall_tac >>
  asm_simp_tac std_ss [CL_Model_genIhAV_def, pairTheory.FST, pairTheory.SND,
                      CL_Model_readLamBs_length] >>
  qpat_x_assum `DROP rP (CL_Expr_getAppArgs call) <> []`
    (fn h => PURE_REWRITE_TAC [BETA_RULE (MP (Q.ISPECL
      [`\e. CL_Option_getD (CL_Verify_denote m envC psi (D + tele) e)
                          CL_Term_instInhabitedTerm`,
       `CL_instInhabitedExpr`, `DROP rP (CL_Expr_getAppArgs call)`]
      CL_Model_map_dropLast_getLastD) h)]) >>
  (* The common domains and arguments are scoped below the frame. *)
  qpat_assum `CL_SetTheory L` (fn th => irule (MATCH_MP CL_Model_interp_lamsApp_congr th)) >>
  rpt conj_tac >> TRY (qexists_tac `D`) >>
  simp [CL_Model_readLamBs_length] >>
  rpt conj_tac >>
  FIRST [
    qmatch_goalsub_rename_tac `CL_Semantics_interp _ _ _` >>
    rpt strip_tac >> simp [CL_Semantics_interp_def] >>
    `D + tele + (KK - (t' + 1)) = (D + (KK - (t' + 1))) + LENGTH bs` by decide_tac >>
    pop_assum (fn th => PURE_REWRITE_TAC [th, CL_Semantics_consList_apply_add]) >> fs [],
    qmatch_goalsub_rename_tac `CL_Term_Term_bvarsBelow _ _` >>
    (rw [MEM_APPEND, MEM_MAP]
     >- (`rP + (D + LENGTH bl - rP) <= D + LENGTH bl` by decide_tac >>
         metis_tac [CL_Model_bvarsBelow_prefVarsAV])) >>
    `0 < D + LENGTH bl` by decide_tac >>
    qpat_assum `CL_SetTheory L` (fn th => irule (MATCH_MP CL_Model_readD_below' th)) >>
    simp [] >> metis_tac [CL_ScB_getAppArgs, MEM_DROP_IMP],
    qpat_x_assum `CL_Model_readLamBs m envC psi D bl = _`
        (fn th => PURE_REWRITE_TAC [GSYM th]) >>
    qpat_assum `CL_SetTheory L` (fn th => irule (MATCH_MP CL_Model_readLamBs_below th)) >> simp []]
QED
