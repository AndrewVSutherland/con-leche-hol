Theory CL3_Model_Inductives_GenRecExtra_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Kernel_Name CLT_Kernel_ExprOps CL_Semantics_Tower_TowerKit_1 CLT_Kernel_Env CLT_Term_Syntax
  CL_Verify_Denote_1 CLT_Kernel_CoreDefs CLT3_Kernel_Inductives_StructParts CL_Verify_Denote_Lemmas_1
  CL_Verify_Denote_ErasedEq_1 CL_Verify_Subst_1 CLT_Semantics_Tower_TowerKit CL_Kernel_ExprOps_1
  CLT_Verify_Level CLT_Verify_Denote_Lemmas CL_Model_OpenedCtx_1 CLT_Verify_Denote CLT_Kernel_PropWhen
  CL_Kernel_PropWhen_1 CLT_Kernel_Level CL3_Model_Inductives_BlockCover_1 CL3_Model_Inductives_BlockCover_2
  CL3_Model_Inductives_BlockCover_3 CL3_Model_Inductives_BlockCover_4 CL3_Model_Inductives_BlockCover_5
  CL3_Verify_Denote_OpenVars_1 CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
  CL3_Model_Inductives_StructRecKit_1 CL3_Model_Inductives_StructRecKit_2 CL3_Verify_Subst_1 CL3_Verify_Subst_2
  CL3_Verify_Subst_3 CL3_Verify_Subst_4 CL3_Verify_Subst_5 CL3_Verify_Subst_6 CL3_Verify_Denote_TeleOpen_1
  CL3_Verify_PropWhen_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.piResult_mkAppN_of_ne  Model_Inductives_GenRecExtra.lean:103 *)
Theorem CL_Model_piResult_mkAppN_of_ne:
  !(args:CL_Expr list) (f:CL_Expr).
    (!(b:CL_Expr) (c:CL_Expr). f <> CL_Expr_forallE b c) ==>
    CL_Expr_piResult (CL_Expr_mkAppN f args) = CL_Expr_mkAppN f args
Proof
  Induct >> rpt strip_tac
  >- (Cases_on `f` >> gvs[CL_Expr_piResult_def, CL_Expr_mkAppN_def])
  >> simp[CL_Expr_mkAppN_def] >> first_x_assum irule >> simp[]
QED

(* Lean: ConLeche.Model.piResult_getAppFn_of_stripPis  Model_Inductives_GenRecExtra.lean:113 *)
Theorem CL_Model_piResult_getAppFn_of_stripPis:
  !(II:CL_Name) (us:CL_Level list) (n:num) (e:CL_Expr) (bs:CL_Expr list) (args:CL_Expr list).
    CL_Expr_stripPis n e = SOME (bs, CL_Expr_mkAppN (CL_Expr_const II us) args) ==>
    CL_Expr_getAppFn (CL_Expr_piResult e) = CL_Expr_const II us
Proof
  Induct_on `n` >> rpt gen_tac
  >- (simp[CL_Expr_stripPis_def] >> strip_tac >> gvs[] >>
      simp[CL_Model_piResult_mkAppN_of_ne, CL_Model_getAppFn_mkAppN_const])
  >> Cases_on `e` >> simp[CL_Expr_stripPis_def, CL_Expr_piResult_def] >>
  strip_tac >> PairCases_on `x` >> gvs[] >> metis_tac[]
QED

(* Lean: ConLeche.Model.openFvars_getElem?  Model_Inductives_GenRecExtra.lean:146 *)
Theorem CL_Model_openFvars_getElemQ:
  !(k:num) (d:num) (q:num).
    q < k ==> oEL q (CL_Verify_openFvars d k) = SOME (CL_Expr_fvar (d + q) (CL_Expr_sort CL_Level_zero))
Proof
  Induct >> rpt strip_tac >> gvs[] >> Cases_on `q` >>
  gvs[CL_Verify_openFvars_def, oEL_def] >>
  first_x_assum (qspecl_then [`d + 1`, `n`] mp_tac) >> simp[ADD1]
QED

(* Lean: ConLeche.Model.openFvars_length  Model_Inductives_GenRecExtra.lean:155 *)
Theorem CL_Model_openFvars_length:
  !(k:num) (d:num). LENGTH (CL_Verify_openFvars d k) = k
Proof
  Induct >> simp[CL_Verify_openFvars_def]
QED

(* Lean: ConLeche.Model.openFvars_closed  Model_Inductives_GenRecExtra.lean:160 *)
Theorem CL_Model_openFvars_closed:
  !(k:num) (d:num) (a:CL_Expr). MEM a (CL_Verify_openFvars d k) ==> CL_Expr_looseBVarsBounded 0 a
Proof
  Induct >> simp[CL_Verify_openFvars_def] >> rpt strip_tac >>
  gvs[CL_Expr_looseBVarsBounded_def] >> metis_tac[]
QED

Theorem CL_Model_instSeq_openFvars_bvar_aux[local]:
  !(n:num) (x:num). x < n ==>
    CL_Expr_instSeq (CL_Verify_openFvars 0 n) (n - 1) (CL_Expr_bvar (n - 1 - x)) =
    CL_Expr_fvar x (CL_Expr_sort CL_Level_zero)
Proof
  rpt strip_tac >>
  qspecl_then [`CL_Verify_openFvars 0 n`, `n - 1`, `n - 1 - x`] mp_tac CL_Expr_instSeq_bvar >>
  impl_tac >- (simp[CL_Model_openFvars_length] >> metis_tac[CL_Model_openFvars_closed]) >>
  `n - 1 - (n - 1 - x) = x` by decide_tac >>
  pop_assum (fn th => REWRITE_TAC[th]) >>
  simp[CL_Model_openFvars_getElemQ, CL_Model_openFvars_length] >> rpt strip_tac >> gvs[]
QED

(* Lean: ConLeche.Model.denote_ctorShape  Model_Inductives_GenRecExtra.lean:168 *)
Theorem CL_Model_denote_ctorShape:
  !(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (env:CL_Env) (psi:CL_Name -> num) (cv:CL_ConstantVal) (II:CL_Name) (nPc:num) (nF:num) (bs:CL_Expr list) (es:CL_Expr list) (ciI:CL_ConstantInfo) (ea:CL_Term_Term).
    CL_Env_findQ env II = SOME ciI ==>
    LENGTH (MAP CL_Level_param cv.levelParams) = LENGTH (CL_ConstantInfo_toConstantVal ciI).levelParams ==>
    CL_Expr_stripPis (nPc + nF) cv.type =
      SOME
        (bs,
         CL_Expr_mkAppN (CL_Expr_const II (MAP CL_Level_param cv.levelParams)) (CL_structPsAt nF nPc ++ es)) ==>
    CL_Verify_denote acval env psi 0 cv.type = SOME ea ==>
    (?(pps:CL_Term_Term list) (Es:CL_Term_Term list).
       ea =
         CL_Semantics_mkPisAV pps
           (CL_Term_Term_mkAppN
              (acval II
                 (CL_Level_substFn psi (CL_ConstantInfo_toConstantVal ciI).levelParams
                    (MAP CL_Level_param cv.levelParams)))
              (CL_Model_paramBvars nPc nF ++ Es)) /\
       LENGTH pps = nPc + nF /\
       LENGTH Es = LENGTH es)
Proof
  rpt strip_tac >>
  qspecl_then [`nPc + nF`, `cv.type`, `0`] mp_tac CL_Model_openPisAtFvars_of_stripPis_isSome >>
  impl_tac >- simp[] >> strip_tac >>
  drule CL_Verify_openPisAtFvars_stripPis >> strip_tac >>
  qpat_x_assum `CL_Expr_stripPis _ _ = SOME (_, body0)` mp_tac >>
  qpat_assum `CL_Expr_stripPis _ _ = SOME (bs, _)` (fn th => REWRITE_TAC [th]) >>
  simp[] >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >>
  qspecl_then [`acval`,`env`,`psi`,`nPc + nF`,`0`,`cv.type`,`fvs`,`oo`,`ea`] mp_tac CL_Model_denote_openPis >>
  asm_rewrite_tac[ADD_CLAUSES] >> strip_tac >>
  drule CL_Semantics_stripPisAV_eq_mkPis >> strip_tac >>
  qpat_x_assum `CL_Expr_ErasedEq _ _` (fn th => assume_tac (Q.SPEC `nPc + nF`
     (MATCH_MP (Q.SPECL [`acval`,`env`,`psi`] CL_Verify_denote_erasedEq) th))) >>
  qpat_x_assum `CL_Verify_denote _ _ _ _ oo = SOME b` mp_tac >>
  pop_assum (fn th => REWRITE_TAC [th, CL_Expr_instSeq_mkAppN]) >>
  disch_then (strip_assume_tac o MATCH_MP (GEN_ALL CL_Verify_denote_mkAppN_inv)) >>
  qspecl_then [`CL_Verify_openFvars 0 (nPc + nF)`, `nPc + nF - 1`,
     `CL_Expr_const II (MAP CL_Level_param cv.levelParams)`] mp_tac CL_Expr_instSeq_eq_self >>
  impl_tac >- simp[CL_Expr_looseBVarsBounded_def] >>
  disch_then (fn th => RULE_ASSUM_TAC (REWRITE_RULE [th])) >>
  qspecl_then [`env`,`psi`,`acval`,`nPc + nF`,`II`,`MAP CL_Level_param cv.levelParams`,`ciI`]
     mp_tac CL_Verify_denote_const >>
  asm_rewrite_tac[] >> strip_tac >>
  `LENGTH vs = nPc + LENGTH es` by
    (first_assum (assume_tac o MATCH_MP (GEN_ALL CL_Verify_DenoteSpine_length)) >>
     fs[CL_structPsAt_def, LENGTH_COUNT_LIST]) >>
  `!x. x < nPc ==> EL x vs = CL_Term_Term_bvar (nPc + nF - 1 - x)` by
    (rpt strip_tac >>
     first_assum (mp_tac o Q.SPECL [`CL_Expr_bvar 0`, `x`] o
                  MATCH_MP (GEN_ALL CL_Verify_DenoteSpine_getD)) >>
     simp[CL_List_getD_def, oEL_THM, CL_Option_getD_def, EL_MAP, EL_APPEND1, MAP_MAP_o,
          CL_structPsAt_def, LENGTH_COUNT_LIST, EL_COUNT_LIST] >>
     qspecl_then [`nPc + nF`, `x`] mp_tac CL_Model_instSeq_openFvars_bvar_aux >>
     simp[CL_Verify_denote_fvar]) >>
  `TAKE nPc vs = CL_Model_paramBvars nPc nF` by
    (irule LIST_EQ >>
     simp[CL_Model_paramBvars_def, LENGTH_COUNT_LIST, EL_TAKE, EL_MAP, EL_COUNT_LIST, LENGTH_TAKE]) >>
  pop_assum (SUBST1_TAC o SYM) >>
  qexistsl_tac [`pps`, `DROP nPc vs`] >> gvs[TAKE_DROP]
QED

(* Lean: ConLeche.Model.holds_false_of_isNever  Model_Inductives_GenRecExtra.lean:237 *)
Theorem CL_Model_holds_false_of_isNever:
  !(lps:CL_Name list) (us:CL_Level list) (pw:CL_PropWhen).
    CL_PropWhen_isNever (CL_Level_substPW lps us pw) ==>
    (!(phi:CL_Name -> num). ~CL_PropWhen_holds (CL_Level_substFn phi lps us) pw)
Proof
  metis_tac[CL_PropWhen_isNever_iff, CL_Level_holds_substPW, CL_PropWhen_holds_never]
QED

(* Lean: ConLeche.Model.getD_append_left'  Model_Inductives_GenRecExtra.lean:256 *)
Theorem CL_Model_getD_append_left':
  !(l1:'alpha list) (l2:'alpha list) (q:num) (x:'alpha).
    q < LENGTH l1 ==> CL_List_getD (l1 ++ l2) q x = CL_List_getD l1 q x
Proof
  simp[CL_List_getD_def, oEL_THM, EL_APPEND1]
QED

(* Lean: ConLeche.Model.getD_append_right'  Model_Inductives_GenRecExtra.lean:261 *)
Theorem CL_Model_getD_append_right':
  !(l1:'alpha list) (l2:'alpha list) (q:num) (x:'alpha).
    CL_List_getD (l1 ++ l2) (LENGTH l1 + q) x = CL_List_getD l2 q x
Proof
  simp[CL_List_getD_def, oEL_THM, EL_APPEND2]
QED
