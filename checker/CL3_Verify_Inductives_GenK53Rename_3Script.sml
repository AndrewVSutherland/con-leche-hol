Theory CL3_Verify_Inductives_GenK53Rename_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Expr CLT3_Kernel_Inductives_RecCheck CLT3_Kernel_Inductives_BlockShape
  CLT_Kernel_CoreDefs CLT_Kernel_Name CL_Verify_Denote_IndFrame_1 CLT_Kernel_ExprOps CL_Verify_InferLemmas_1
  CLT_Kernel_Env CL_Kernel_ExprOps_1 CLT3_Kernel_ExprOps CLT_Verify_Shift CLT3_Kernel_Inductives_GenRec
  CLT3_Kernel_CheckerBase CL_Kernel_Name_1 CLT_Kernel_Level CL_Verify_Subst_1 CL3_Verify_SubstFvars_1
  CL3_Verify_SubstFvars_2 CL3_Verify_SubstFvars_3 CL3_Kernel_Inductives_Positivity_1 CL3_Verify_Shift_1
  CL3_Verify_Shift_2 CL3_Kernel_ExprOps_1 CL3_Kernel_ExprOps_2 CL3_Verify_Inductives_ClassMatchRun_1
  CL3_Verify_Inductives_ClassMatchRun_2 CL3_Verify_InferLemmas_1 CL3_Verify_InferLemmas_2
  CL3_Verify_InferLemmas_3 CL3_Verify_InferLemmas_4 CL3_Verify_InferLemmas_5 CL3_Verify_InferLemmas_6
  CL3_Verify_InferLemmas_7 CL3_Verify_InferLemmas_8 CL3_Verify_InferLemmas_9 CL3_Verify_InferLemmas_10
  CL3_Verify_InferLemmas_11 CL3_Verify_InferLemmas_12 CL3_Verify_InferLemmas_13 CL3_Verify_InferLemmas_14
  CL3_Verify_InferLemmas_15 CL3_Verify_InferLemmas_16 CL3_Verify_InferLemmas_17 CL3_Verify_InferLemmas_18
  CL3_Verify_InferLemmas_19 CL3_Verify_InferLemmas_20 CL3_Kernel_Inductives_RecCheck_1
  CL3_Verify_Inductives_NestCallSyn_1 CL3_Verify_Inductives_NestCallSyn_2 CL3_Kernel_Inductives_FieldTele_1
  CL3_Kernel_Inductives_FieldTele_2 CL3_Kernel_Inductives_FieldTele_3 CL3_Verify_Inductives_RecCheckRun_1
  CL3_Verify_Inductives_RecCheckRun_2 CL3_Verify_Inductives_GenK53Rename_1 CL3_Verify_Inductives_GenK53Rename_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem k53_oEL_map[local]:
  !f i xs. oEL i (MAP f xs) = OPTION_MAP f (oEL i xs)
Proof
  simp [oEL_THM, EL_MAP] >> rw [] >> simp [EL_MAP]
QED

Theorem k53_oEL_ext[local]:
  !xs ys. (!i. oEL i xs = oEL i ys) ==> xs = ys
Proof
  Induct >> gen_tac >> Cases_on `ys` >>
  disch_then (fn th => assume_tac th >>
    assume_tac (SIMP_RULE (srw_ss ()) [oEL_def] (Q.SPEC `0` th))) >>
  fs [] >> first_x_assum irule >>
  gen_tac >> qpat_x_assum `!i. oEL i (_::_) = oEL i (_::_)` (qspec_then `SUC i` mp_tac) >>
  simp [oEL_def]
QED

Theorem k53_erase_atoms[local]:
  (!i ty. CL_Expr_eraseFVarTys (CL_Expr_fvar i ty) = CL_Expr_fvar i (CL_Expr_sort CL_Level_zero)) /\
  (!name us. CL_Expr_eraseFVarTys (CL_Expr_const name us) = CL_Expr_const name us)
Proof
  simp [CL_Expr_eraseFVarTys_def, CL_Expr_replaceFVars_def, CL_Option_getD_def]
QED

Theorem k53_rule_fvars[local]:
  !n T0 a fvs0 o0 bR fvsR s.
    CL_openPisAtFvars n T0 a = SOME (fvs0,o0) ==>
    (!l. l < n ==> ?ty. oEL l fvsR = SOME (CL_Expr_fvar (bR + l) ty)) ==>
    LENGTH fvsR = n ==>
    CL_ErasedEqs (MAP (CL_Expr_substFvars a bR s) fvs0) fvsR
Proof
  rpt strip_tac >> simp [CL_gk_erasedEqs_iff] >> irule k53_oEL_ext >>
  simp [k53_oEL_map] >> gen_tac >>
  drule CL_Verify_openPisAtFvars_length >> strip_tac >>
  Cases_on `i:num < n` >-
    (first_x_assum (drule_then strip_assume_tac) >>
     `oEL i fvs0 = SOME (EL i fvs0)` by simp [oEL_THM] >>
     drule_then (drule_then strip_assume_tac) CL_openPisAtFvars_index >>
     `a <= a + i` by simp [] >>
     simp [CL_Expr_substFvars_fvar_ge, k53_erase_atoms, ADD_COMM]) >>
  simp [oEL_THM]
QED

Theorem k53_params_bounded[local]:
  CL_targetClassMatch_CheckM ops env p formerTys pfvs lvls ds us pw = CL_Except_ok T ==>
  !x. MEM x pw ==> CL_Expr_looseBVarsBounded 0 x /\ CL_Expr_fvarsBelow (LENGTH pfvs) x
Proof
  disch_then (strip_assume_tac o MATCH_MP CL_targetClassMatch_true) >>
  drule_then strip_assume_tac CL_targetParamsDefEq_true >>
  rw [MEM_EL] >>
  qpat_x_assum `!i a b. _ ==> _ ==> CL_ParamMatch _ _ _ _ _ _ _`
    (qspecl_then [`n`, `EL n ds`, `EL n pw`] mp_tac) >>
  simp [oEL_THM] >>
  simp [CL_ParamMatch_def, CL_Expr_looseBVarsBounded_iff, CL_Expr_fvarsBelow_iff,
        GSYM CL_Expr_bvarB_eq, GSYM CL_Expr_fvarB_eq]
QED

Theorem k53_subst_spine[local]:
  CL_Expr_getAppFn leaf = CL_Expr_const II us ==>
  CL_Expr_substFvars a bR s leaf =
    CL_Expr_mkAppN (CL_Expr_const II us) (MAP (CL_Expr_substFvars a bR s) (CL_Expr_getAppArgs leaf))
Proof
  strip_tac >>
  mp_tac (Q.SPEC `leaf` CL_Expr_mkAppN_getApp) >>
  simp [] >> disch_then (fn th => CONV_TAC (LAND_CONV (RAND_CONV (ONCE_REWRITE_CONV [GSYM th])))) >>
  simp [CL_gk_substFvars_mkAppN, CL_Expr_substFvars_def]
QED

Theorem k53_renamed_spine[local]:
  CL_Expr_getAppFn leaf = CL_Expr_const II us ==>
  CL_Expr_ErasedEq (CL_Expr_substFvars a bR s leaf) leafR ==>
  CL_Expr_getAppFn leafR = CL_Expr_const II us /\
  MAP CL_Expr_eraseFVarTys (CL_Expr_getAppArgs leafR) =
    MAP CL_Expr_eraseFVarTys (MAP (CL_Expr_substFvars a bR s) (CL_Expr_getAppArgs leaf))
Proof
  rpt strip_tac >>
  `CL_Expr_eraseFVarTys leafR =
   CL_Expr_eraseFVarTys (CL_Expr_mkAppN (CL_Expr_const II us)
      (MAP (CL_Expr_substFvars a bR s) (CL_Expr_getAppArgs leaf)))` by
    metis_tac [CL_Expr_eraseFVarTys_eq_iff, k53_subst_spine] >>
  fs [CL_gk_erase_mkAppN, k53_erase_atoms] >>
  (irule CL_gk_erase_eq_const ORELSE ALL_TAC) >>
  simp [GSYM CL_gk_erase_getAppFn, GSYM CL_gk_erase_getAppArgs,
        CL_Expr_getAppFn_mkAppN, CL_Expr_getAppArgs_mkAppN,
        CL_Expr_getAppFn_def, CL_Expr_getAppArgs_def]
QED

Theorem k53_erase_subst_lists[local]:
  MAP CL_Expr_eraseFVarTys xs = MAP CL_Expr_eraseFVarTys ys ==>
  MAP CL_Expr_eraseFVarTys (MAP (CL_Expr_substFvars a bR s) xs) =
  MAP CL_Expr_eraseFVarTys (MAP (CL_Expr_substFvars a bR s) ys)
Proof
  simp [CL_gk_argsSubst_erase]
QED

Theorem k53_unchanged_params[local]:
  (!v. v < a ==> ?ty. s v = CL_Expr_fvar v ty) ==>
  (!x. MEM x pw ==> CL_Expr_fvarsBelow a x) ==>
  MAP CL_Expr_eraseFVarTys (MAP (CL_Expr_substFvars a bR s) pw) = MAP CL_Expr_eraseFVarTys pw
Proof
  rw [MAP_MAP_o] >> irule MAP_CONG >> simp [combinTheory.o_DEF] >>
  metis_tac [CL_substFvars_erasedEq_self, CL_Expr_eraseFVarTys_eq_iff]
QED

(* Lean: ConLeche.k53_rename  Verify_Inductives_GenK53Rename.lean:312 *)
Theorem CL_k53_rename:
  !(ops:CL_CheckerOps_CheckM) (env:CL_Env) (p:CL_BlockShape) (formerTys:CL_Expr list) (Mt:CL_TargetMajor) (n:num) (a:num) (bR:num) (fvs0:CL_Expr list) (fvsR:CL_Expr list) (TT:CL_Expr) (T0:CL_Expr) (o0:CL_Expr) (i:num) (tele:num).
    CL_openPisAtFvars n T0 a = SOME (fvs0, o0) ==>
    (!(l:num). l < n ==> (?(ty:CL_Expr). oEL l fvsR = SOME (CL_Expr_fvar (bR + l) ty))) ==>
    LENGTH fvsR = n ==>
    CL_Expr_fvarsBelow a TT ==>
    CL_Expr_fvarsBelow a T0 ==>
    LENGTH Mt.pfvs <= a ==>
    (!(teleB:CL_Expr list) (leaf:CL_Expr).
       CL_Expr_stripPis tele (CL_Expr_fvarTypeD (CL_List_getD fvs0 i CL_instInhabitedExpr)) =
         SOME (teleB, leaf) ==>
       CL_classLeafAt Mt leaf ==>
       (!(f0:CL_Expr).
          oEL i (CL_Option_getD (CL_targetPiDomsWith fvs0 TT) []) = SOME f0 ==>
          CL_targetK53_CheckM ops env p formerTys Mt teleB leaf f0 = CL_Except_ok T ==>
          (?(ws:CL_Expr list) (teleR:CL_Expr list) (leafR:CL_Expr) (II:CL_Name) (us:CL_Level list) (us':CL_Level list) (Pw:CL_Expr list) (fR:CL_Expr).
             CL_targetPiDomsWith fvsR T0 = SOME ws /\
             CL_Expr_stripPis tele (CL_List_getD ws i CL_instInhabitedExpr) = SOME (teleR, leafR) /\
             CL_Expr_getAppFn leafR = CL_Expr_const II us /\
             II = Mt.ind /\
             oEL i (CL_Option_getD (CL_targetPiDomsWith fvsR TT) []) = SOME fR /\
             CL_Expr_eraseFVarTys fR =
               CL_Expr_eraseFVarTys
                 (CL_Expr_mkPisOf teleR
                    (CL_Expr_mkAppN (CL_Expr_const II us') (Pw ++ DROP Mt.nPc (CL_Expr_getAppArgs leafR)))) /\
             CL_Expr_nestOcc (CL_BlockShape_memberNames p) 0 0 (CL_Expr_mkAppN (CL_Expr_const II us') Pw) /\
             CL_targetClassMatch_CheckM ops env p formerTys Mt.pfvs Mt.lvls Mt.ds us' Pw = CL_Except_ok T /\
             (!(x:CL_Expr). MEM x Pw ==> CL_Expr_looseBVarsBounded 0 x))))
Proof
  rpt strip_tac >>
  qabbrev_tac `s = \v:num. CL_Expr_fvar v (CL_Expr_sort CL_Level_zero)` >>
  `!v. v < a ==> ?ty. s v = CL_Expr_fvar v ty` by
    (rw [Abbr `s`] >> metis_tac []) >>
  `!v. v < a ==> CL_Expr_looseBVarsBounded 0 (s v)` by
    simp [Abbr `s`, CL_Expr_looseBVarsBounded_def] >>
  `LENGTH fvs0 = n` by metis_tac [CL_Verify_openPisAtFvars_length] >>
  `CL_ErasedEqs (MAP (CL_Expr_substFvars a bR s) fvs0) fvsR` by
    metis_tac [k53_rule_fvars] >>
  `CL_targetPiDomsWith fvs0 T0 = SOME (MAP CL_Expr_fvarTypeD fvs0)` by
    metis_tac [CL_openPisAtFvars_targetPiDomsWith] >>
  `?wT. CL_targetPiDomsWith fvs0 TT = SOME wT /\ oEL i wT = SOME f0` by
    (Cases_on `CL_targetPiDomsWith fvs0 TT` >>
     gvs [CL_Option_getD_def, oEL_def]) >>
  `i < n` by metis_tac [CL_targetPiDomsWith_length, oEL_EQ_EL] >>
  `!e w. CL_Expr_fvarsBelow a e ==> CL_targetPiDomsWith fvs0 e = SOME w ==>
     ?wR. CL_targetPiDomsWith fvsR e = SOME wR /\
          CL_ErasedEqs (MAP (CL_Expr_substFvars a bR s) w) wR` by
    (rpt strip_tac >>
     `CL_Expr_ErasedEq (CL_Expr_substFvars a bR s e) e` by
       metis_tac [Q.SPECL [`a`,`bR`,`s`] CL_substFvars_erasedEq_self] >>
     `CL_targetPiDomsWith (MAP (CL_Expr_substFvars a bR s) fvs0) (CL_Expr_substFvars a bR s e) =
        SOME (MAP (CL_Expr_substFvars a bR s) w)` by
       metis_tac [Q.SPECL [`a`,`bR`,`s`] CL_targetPiDomsWith_substFvars] >>
     metis_tac [CL_targetPiDomsWith_erasedEq]) >>
  `?wR. CL_targetPiDomsWith fvsR TT = SOME wR /\
        CL_ErasedEqs (MAP (CL_Expr_substFvars a bR s) wT) wR` by metis_tac [] >>
  `?fR. oEL i wR = SOME fR /\ CL_Expr_ErasedEq (CL_Expr_substFvars a bR s f0) fR` by
    (drule_then irule CL_gk_erasedEqs_get >> simp [k53_oEL_map]) >>
  `?ws. CL_targetPiDomsWith fvsR T0 = SOME ws /\
        CL_ErasedEqs (MAP (CL_Expr_substFvars a bR s) (MAP CL_Expr_fvarTypeD fvs0)) ws` by
    metis_tac [] >>
  `oEL i fvs0 = SOME (CL_List_getD fvs0 i CL_instInhabitedExpr)` by
    simp [CL_List_getD_def, CL_Option_getD_def, oEL_THM] >>
  qabbrev_tac `dom0 = CL_Expr_fvarTypeD (CL_List_getD fvs0 i CL_instInhabitedExpr)` >>
  `?wi. oEL i ws = SOME wi /\ CL_Expr_ErasedEq (CL_Expr_substFvars a bR s dom0) wi` by
    (drule_then irule CL_gk_erasedEqs_get >> simp [k53_oEL_map, Abbr `dom0`]) >>
  `CL_List_getD ws i CL_instInhabitedExpr = wi` by simp [CL_List_getD_def, CL_Option_getD_def] >>
  `CL_Expr_stripPis tele (CL_Expr_substFvars a bR s dom0) =
     SOME (MAP (CL_Expr_substFvars a bR s) teleB, CL_Expr_substFvars a bR s leaf)` by
    (qpat_x_assum `!v. v < a ==> ?ty. s v = CL_Expr_fvar v ty`
      (qspecl_then [`tele`,`dom0`] mp_tac o
       MATCH_MP (Q.SPECL [`a`,`bR`,`s`] CL_stripPis_substFvars)) >> simp []) >>
  qpat_x_assum `CL_Expr_ErasedEq (CL_Expr_substFvars a bR s dom0) wi`
    (drule_then strip_assume_tac o MATCH_MP CL_stripPis_erasedEq) >>
  drule_then strip_assume_tac CL_targetK53_true >>
  `II = Mt.ind` by fs [CL_classLeafAt_def] >>
  qabbrev_tac `Pw = TAKE Mt.nPc (CL_Expr_getAppArgs leafW)` >>
  `!x. MEM x Pw ==> CL_Expr_looseBVarsBounded 0 x /\ CL_Expr_fvarsBelow a x` by
    (drule_then (mp_tac o REWRITE_RULE [CL_Expr_fvarsBelow_iff]) k53_params_bounded >>
     simp [CL_Expr_fvarsBelow_iff] >> metis_tac [LESS_EQ_TRANS]) >>
  `CL_Expr_getAppFn lB = CL_Expr_const II us /\
   MAP CL_Expr_eraseFVarTys (CL_Expr_getAppArgs lB) =
     MAP CL_Expr_eraseFVarTys (MAP (CL_Expr_substFvars a bR s) (CL_Expr_getAppArgs leaf))` by
    metis_tac [k53_renamed_spine] >>
  `MAP CL_Expr_eraseFVarTys (MAP (CL_Expr_substFvars a bR s) teleW) = MAP CL_Expr_eraseFVarTys tB` by
    (irule EQ_TRANS >> qexists_tac `MAP CL_Expr_eraseFVarTys (MAP (CL_Expr_substFvars a bR s) teleB)` >>
     conj_tac >- metis_tac [k53_erase_subst_lists] >> metis_tac [CL_gk_teleMap_eq]) >>
  `MAP CL_Expr_eraseFVarTys (MAP (CL_Expr_substFvars a bR s) (DROP Mt.nPc (CL_Expr_getAppArgs leafW))) =
   MAP CL_Expr_eraseFVarTys (DROP Mt.nPc (CL_Expr_getAppArgs lB))` by
    (irule EQ_TRANS >> qexists_tac `MAP CL_Expr_eraseFVarTys
      (MAP (CL_Expr_substFvars a bR s) (DROP Mt.nPc (CL_Expr_getAppArgs leaf)))` >>
     conj_tac >- metis_tac [k53_erase_subst_lists] >>
     simp [MAP_DROP]) >>
  `MAP CL_Expr_eraseFVarTys (MAP (CL_Expr_substFvars a bR s) Pw) = MAP CL_Expr_eraseFVarTys Pw` by
    (irule k53_unchanged_params >> metis_tac []) >>
  `f0 = CL_Expr_mkPisOf teleW leafW` by metis_tac [CL_gk_stripPis_eq_mkPisOf] >>
  `CL_Expr_eraseFVarTys fR = CL_Expr_eraseFVarTys (CL_Expr_substFvars a bR s f0)` by
    metis_tac [CL_Expr_eraseFVarTys_eq_iff] >>
  `CL_Expr_substFvars a bR s leafW =
     CL_Expr_mkAppN (CL_Expr_const II us') (MAP (CL_Expr_substFvars a bR s) (CL_Expr_getAppArgs leafW))` by
    metis_tac [k53_subst_spine] >>
  `CL_Expr_getAppArgs leafW = Pw ++ DROP Mt.nPc (CL_Expr_getAppArgs leafW)` by
    simp [Abbr `Pw`, TAKE_DROP] >>
  `CL_Expr_eraseFVarTys fR = CL_Expr_eraseFVarTys
    (CL_Expr_mkPisOf tB (CL_Expr_mkAppN (CL_Expr_const II us') (Pw ++ DROP Mt.nPc (CL_Expr_getAppArgs lB))))` by
    (simp [CL_Expr_substFvars_mkPisOf, CL_gk_erase_mkPisOf, CL_gk_erase_mkAppN, k53_erase_atoms] >>
     pop_assum (fn th => CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [th]))) >> simp [MAP_APPEND]) >>
  qexistsl_tac [`ws`,`tB`,`lB`,`II`,`us`,`us'`,`Pw`,`fR`] >>
  simp [CL_Option_getD_def] >> rpt strip_tac >> metis_tac []
QED
