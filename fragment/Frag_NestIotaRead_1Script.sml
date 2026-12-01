Theory Frag_NestIotaRead_1
Libs intLib

Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Lib_1 Frag_Lib_2 Frag_Lib_3
  Frag_Lib_4 Frag_Lib_5 Frag_Syntax_1 Frag_Syntax_2 Frag_Interp_1 Frag_Interp_2 Frag_Univ_1 Frag_Univ_2
  Frag_IndLib_1 Frag_LfpSet_1 Frag_Spec_1 Frag_WellDenoted_1 Frag_Access_1 Frag_Access_2 Frag_Env_1
  Frag_Hygiene_1 Frag_Hygiene_2 Frag_Hygiene_3 Frag_EnvModel_1 Frag_Motive_1 Frag_ScopeOfInfer_1 Frag_Tele_1
  Frag_Tele_2 Frag_Tele_3 Frag_Decl_1 Frag_Sound_1 Frag_Sound_2 Frag_Sound_3 Frag_Sound_4 Frag_Sound_5
  Frag_Sound_6 Frag_Sound_7 Frag_Sound_8 Frag_Sound_9 Frag_Sound_10 Frag_Sound_11 Frag_Sound_12 Frag_Sound_13
  Frag_Sound_14 Frag_Sound_15 Frag_Ctx_1 Frag_Ctx_2 Frag_Ctx_3 Frag_GenScope_1 Frag_GenScope_2 Frag_IndCommon_1
  Frag_IndCommon_2 Frag_IndCommon_3 Frag_IndSem_1 Frag_IndSem_2 Frag_IndSem_3 Frag_IndSem_4 Frag_IndSem_5
  Frag_IndSem_6 Frag_IndSem_7 Frag_IndSem_8 Frag_InstallDef_1 Frag_InstallDef_2 Frag_InstallDef_3 Frag_IndRec_1
  Frag_NestRec_1 Frag_NestRec_2 Frag_NestRec_3 Frag_NestRec_4 Frag_NestSem_1 Frag_NestSem_2 Frag_NestSem_3
  Frag_NestSem_4 Frag_NestSem_5 Frag_NestClass_1 Frag_NestClass_2 Frag_Read_1 Frag_Read_2 Frag_Read_3
  Frag_Read_4 Frag_Read_5 Frag_Read_6 Frag_Read_7 Frag_Uniq_1 Frag_InstallRead1_1 Frag_InstallRead2_1
  Frag_InstallRead2_2 Frag_InstallScope_1 Frag_InstallScope_2 Frag_InstallScope_3 Frag_InstallScope_4
  Frag_InstallScope_5 Frag_InstallRead3_1 Frag_InstallRead3_2 Frag_NestRead_1 Frag_NestRead_2 Frag_NestRead_3
  Frag_NestRead_4 Frag_NestRead_5 Frag_NestRead_6 Frag_NestRead_7 Frag_NestRead_8 Frag_InstallInd_1
  Frag_InstallInd_2 Frag_InstallInd_3 Frag_InstallInd_4 Frag_InstallInd_5 Frag_InstallInd_6 Frag_NestScope_1
  Frag_NestScope_2 Frag_NestScope_3 Frag_NestScope_4 Frag_InstallIota_1 Frag_InstallIota_2 Frag_InstallIota_3
  Frag_InstallIota_4 Frag_InstallIota_5 Frag_InstallIota_6 Frag_InstallIota_7 Frag_InstallIota_8 Frag_Install_1
  Frag_IotaRead_1 Frag_IotaRead_2 Frag_IotaRead_3 Frag_BlockModel_1 Frag_BlockModel_2 Frag_BlockModel_3
  Frag_BlockModel_4 Frag_InstallNest_1 Frag_InstallNest_2 Frag_InstallNest_3 Frag_InstallNest_4
  Frag_InstallNest_5 Frag_InstallNest_6 Frag_InstallNest_7 Frag_InstallNest_8 Frag_NestIota_1 Frag_NestIota_2
  Frag_NestIota_3 Frag_NestIota_4 Frag_NestIota_5 Frag_NestIota_6 Frag_NestIota_7 Frag_NestIota_8
  Frag_NestIota_9 Frag_NestIota_10 Frag_NestIota_11 Frag_NestIota_12 Frag_NestIota_13 Frag_NestIota_14
  Frag_NestIota_15 Frag_NestIota_16 Frag_NestIota_17 Frag_NestIota_18 Frag_NestIota_19

(* Lean: Fragment.IndSpec.extrasN_params_reverse  NestIotaRead.lean:36 *)
Theorem IndSpec_extrasN_params_reverse:
  REVERSE (IndSpec_extrasN SS N ++ SS.toIndBase.params) =
    REVERSE SS.toIndBase.params ++ [IndSpec_motiveTy SS; IndSpec_motiveTy1 SS N] ++
    MAP (\j. IndSpec_minorTyN SS
      (List_getD SS.toIndBase.ctors j <| name := ""; fields := []; idx := [] |>) j)
      (COUNT_LIST (IndSpec_n SS)) ++
    MAP (\j. IndSpec_minorTyK SS N
      (List_getD N.K.ctors j <| name := ""; fields := []; idx := [] |>) j)
      (COUNT_LIST (NestInfo_nK N))
Proof
  simp[IndSpec_extrasN_def, IndSpec_minorsCtxN_def, IndSpec_minorsCtxK_def,
       REVERSE_APPEND, APPEND_ASSOC]
QED

(* Lean: Fragment.IndSpec.recCtxN_reverse  NestIotaRead.lean:44 *)
Theorem IndSpec_recCtxN_reverse:
  REVERSE (IndSpec_recCtxN SS N) =
    REVERSE (IndSpec_extrasN SS N ++ SS.toIndBase.params) ++
    (REVERSE (IndSpec_indicesAt SS (IndSpec_oN SS N)) ++
      [IndSpec_famVars SS (IndSpec_oN SS N)])
Proof
  simp[IndSpec_recCtxN_def, REVERSE_APPEND, APPEND_ASSOC]
QED

(* Lean: Fragment.IndSpec.rec1Ctx_reverse  NestIotaRead.lean:50 *)
Theorem IndSpec_rec1Ctx_reverse:
  REVERSE (IndSpec_rec1Ctx SS N) =
    REVERSE (IndSpec_extrasN SS N ++ SS.toIndBase.params) ++
    [IndSpec_classTy SS N (IndSpec_oN SS N)]
Proof
  simp[IndSpec_rec1Ctx_def, REVERSE_APPEND, APPEND_ASSOC]
QED

Theorem nest_iota_oEL_minorN[local]:
  j < n ==>
  oEL (LENGTH xs + 2 + j)
    (REVERSE xs ++ [a;b] ++ MAP f (COUNT_LIST n) ++ MAP g (COUNT_LIST m)) =
    SOME (f j)
Proof
  strip_tac >> asm_simp_tac (srw_ss() ++ numSimps.ARITH_ss)
    [GSYM APPEND_ASSOC, oEL_EQ_EL, EL_APPEND_EQN, LENGTH_COUNT_LIST,
     EL_MAP, EL_COUNT_LIST, EL]
QED

(* Lean: Fragment.IndSpec.extras_at_minorN  NestIotaRead.lean:55 *)
Theorem IndSpec_extras_at_minorN:
  j < IndSpec_n SS ==>
  oEL (IndSpec_nP SS + 2 + j) (REVERSE (IndSpec_extrasN SS N ++ SS.toIndBase.params)) =
    SOME (IndSpec_minorTyN SS
      (List_getD SS.toIndBase.ctors j <| name := ""; fields := []; idx := [] |>) j)
Proof
  strip_tac >> PURE_REWRITE_TAC[IndSpec_extrasN_params_reverse, IndSpec_nP_def] >>
  asm_simp_tac std_ss [nest_iota_oEL_minorN]
QED

Theorem nest_iota_oEL_minorK[local]:
  j < m ==>
  oEL (LENGTH xs + 2 + n + j)
    (REVERSE xs ++ [a;b] ++ MAP f (COUNT_LIST n) ++ MAP g (COUNT_LIST m)) =
    SOME (g j)
Proof
  strip_tac >> asm_simp_tac (srw_ss() ++ numSimps.ARITH_ss)
    [GSYM APPEND_ASSOC, oEL_EQ_EL, EL_APPEND_EQN, LENGTH_COUNT_LIST,
     EL_MAP, EL_COUNT_LIST, EL]
QED

(* Lean: Fragment.IndSpec.extras_at_minorK  NestIotaRead.lean:63 *)
Theorem IndSpec_extras_at_minorK:
  j < NestInfo_nK N ==>
  oEL (IndSpec_nP SS + 2 + IndSpec_n SS + j)
    (REVERSE (IndSpec_extrasN SS N ++ SS.toIndBase.params)) =
    SOME (IndSpec_minorTyK SS N
      (List_getD N.K.ctors j <| name := ""; fields := []; idx := [] |>) j)
Proof
  strip_tac >> PURE_REWRITE_TAC[IndSpec_extrasN_params_reverse, IndSpec_nP_def] >>
  asm_simp_tac std_ss [nest_iota_oEL_minorK]
QED

Theorem nest_iota_oEL_motive1[local]:
  oEL (LENGTH xs + 1)
    (REVERSE xs ++ [a;b] ++ MAP f (COUNT_LIST n) ++ MAP g (COUNT_LIST m)) =
    SOME (b)
Proof
  asm_simp_tac (srw_ss() ++ numSimps.ARITH_ss)
    [GSYM APPEND_ASSOC, oEL_EQ_EL, EL_APPEND_EQN, LENGTH_COUNT_LIST,
     EL_MAP, EL_COUNT_LIST, EL]
QED

(* Lean: Fragment.IndSpec.extras_at_motive1  NestIotaRead.lean:76 *)
Theorem IndSpec_extras_at_motive1:
  oEL (IndSpec_nP SS + 1) (REVERSE (IndSpec_extrasN SS N ++ SS.toIndBase.params)) =
    SOME (IndSpec_motiveTy1 SS N)
Proof
  PURE_REWRITE_TAC[IndSpec_extrasN_params_reverse, IndSpec_nP_def] >>
  asm_simp_tac std_ss [nest_iota_oEL_motive1]
QED

(* Lean: Fragment.IndSpec.length_extras_params  NestIotaRead.lean:83 *)
Theorem IndSpec_length_extras_params:
  LENGTH (IndSpec_extrasN SS N ++ SS.toIndBase.params) =
    IndSpec_nP SS + 2 + (IndSpec_n SS + NestInfo_nK N)
Proof
  simp[IndSpec_length_extrasN, IndSpec_oN_def, IndSpec_nP_def] >>
  intLib.ARITH_TAC
QED

(* Lean: Fragment.IndSpec.minorTyN_shape  NestIotaRead.lean:87 *)
Theorem IndSpec_minorTyN_shape:
  IndSpec_minorTyN SS c j =
    Expr_mkPis (IndSpec_fieldCtxAt SS c (2 + j))
      (Expr_mkPis (IndSpec_ihCtxAt c (2 + j))
        (Expr_mkAppN (Expr_bvar (LENGTH (CtorSpec_recFields c) + LENGTH c.fields + (2 + j) - 1))
          (MAP (Expr_atCtx (LENGTH c.fields) (LENGTH c.fields)
            (LENGTH (CtorSpec_recFields c)) (2 + j) 0) c.idx ++
           [Expr_mkAppN (Expr_const c.name (IndSpec_lvls SS))
             (Expr_varsAt (LENGTH (CtorSpec_recFields c) + LENGTH c.fields + (2 + j))
                (IndSpec_nP SS) ++
              Expr_varsAt (LENGTH (CtorSpec_recFields c)) (LENGTH c.fields))])))
Proof
  simp[IndSpec_minorTyN_def, Expr_mkPis_append]
QED

(* Lean: Fragment.IndSpec.minorTyK_shape  NestIotaRead.lean:98 *)
Theorem IndSpec_minorTyK_shape:
  IndSpec_minorTyK SS N c j =
    Expr_mkPis (IndSpec_fieldCtxAt SS (IndSpec_classCtor SS N c) (2 + IndSpec_n SS + j))
      (Expr_mkPis (IndSpec_ihCtxAt (IndSpec_classCtor SS N c) (2 + IndSpec_n SS + j))
        (Expr_mkAppN (Expr_bvar (LENGTH (CtorSpec_recFields (IndSpec_classCtor SS N c)) +
          LENGTH (IndSpec_classCtor SS N c).fields + (2 + IndSpec_n SS + j) - 2))
          [Expr_mkAppN (Expr_const c.name N.lsK)
            (IndSpec_classArgs SS N (LENGTH (CtorSpec_recFields (IndSpec_classCtor SS N c)) +
              LENGTH (IndSpec_classCtor SS N c).fields + (2 + IndSpec_n SS + j)) ++
             Expr_varsAt (LENGTH (CtorSpec_recFields (IndSpec_classCtor SS N c)))
               (LENGTH (IndSpec_classCtor SS N c).fields))]))
Proof
  simp[IndSpec_minorTyK_def, Expr_mkPis_append]
QED

(* Lean: Fragment.IndSpec.length_ihCtxAt  NestIotaRead.lean:110 *)
Theorem IndSpec_length_ihCtxAt:
  LENGTH (IndSpec_ihCtxAt c oo) = LENGTH (CtorSpec_recFields c)
Proof
  simp[IndSpec_ihCtxAt_def, indexedListsTheory.LENGTH_MAPi]
QED

(* Lean: Fragment.IndSpec.motivePos_recTypeN  NestIotaRead.lean:114 *)
Theorem IndSpec_motivePos_recTypeN:
  Expr_motivePos (IndSpec_recTypeN SS N) = SOME (IndSpec_nP SS)
Proof
  simp[IndSpec_recTypeN_def, Expr_motivePos_def, Expr_piCount_mkPis,
       Expr_piConcl_mkPis, Expr_piConcl_mkAppN_bvar, Expr_headVarQ_mkAppN_bvar,
       Expr_piCount_mkAppN_bvar, IndSpec_length_recCtxN] >>
  intLib.ARITH_TAC
QED

(* Lean: Fragment.IndSpec.motivePos_rec1Type  NestIotaRead.lean:122 *)
Theorem IndSpec_motivePos_rec1Type:
  Expr_motivePos (IndSpec_rec1Type SS N) = SOME (IndSpec_nP SS + 1)
Proof
  simp[IndSpec_rec1Type_def, Expr_motivePos_def, Expr_piCount_mkPis,
       Expr_piConcl_mkPis, Expr_piConcl_mkAppN_bvar, Expr_headVarQ_mkAppN_bvar,
       Expr_piCount_mkAppN_bvar, IndSpec_length_rec1Ctx, IndSpec_oN_def] >>
  intLib.ARITH_TAC
QED

Theorem nest_iota_oEL_append_left[local]:
  !xs ys q. q < LENGTH xs ==> oEL q (xs ++ ys) = oEL q xs
Proof
  rpt strip_tac >>
  `q < LENGTH (xs ++ ys)` by (simp[] >> intLib.ARITH_TAC) >>
  asm_simp_tac std_ss [oEL_THM, EL_APPEND_EQN]
QED

(* Lean: Fragment.IndSpec.piDom?_prefix  NestIotaRead.lean:131 *)
Theorem IndSpec_piDomQ_prefix:
  (TT = Expr_mkPis (IndSpec_recCtxN SS N)
    (Expr_mkAppN (Expr_bvar (IndSpec_nI SS + IndSpec_oN SS N))
      (Expr_varsAt 1 (IndSpec_nI SS) ++ [Expr_bvar 0])) \/
   TT = Expr_mkPis (IndSpec_rec1Ctx SS N)
     (Expr_mkAppN (Expr_bvar (IndSpec_oN SS N - 1)) [Expr_bvar 0])) ==>
  !q. q < IndSpec_nP SS + 2 + (IndSpec_n SS + NestInfo_nK N) ==>
    Expr_piDomQ TT q = oEL q (REVERSE (IndSpec_extrasN SS N ++ SS.toIndBase.params))
Proof
  rpt strip_tac >> gvs[] >>
  `q < LENGTH (REVERSE (IndSpec_extrasN SS N ++ SS.toIndBase.params))`
    by simp[IndSpec_length_extras_params]
  >- (`q < LENGTH (IndSpec_recCtxN SS N)` by
        (simp[IndSpec_length_recCtxN, IndSpec_oN_def] >> intLib.ARITH_TAC) >>
      asm_simp_tac std_ss
        [Expr_piDomQ_mkPis_lt, IndSpec_recCtxN_reverse, nest_iota_oEL_append_left]) >>
  `q < LENGTH (IndSpec_rec1Ctx SS N)` by
    (simp[IndSpec_length_rec1Ctx, IndSpec_oN_def] >> intLib.ARITH_TAC) >>
  asm_simp_tac std_ss
    [Expr_piDomQ_mkPis_lt, IndSpec_rec1Ctx_reverse, nest_iota_oEL_append_left]
QED

(* Lean: Fragment.IndSpec.headVar_minorTyN  NestIotaRead.lean:144 *)
Theorem IndSpec_headVar_minorTyN:
  Expr_headVarQ (Expr_piConcl (IndSpec_minorTyN SS c j)) =
    SOME (LENGTH (CtorSpec_recFields c) + LENGTH c.fields + (2 + j) - 1) /\
  Expr_piCount (IndSpec_minorTyN SS c j) = LENGTH (CtorSpec_recFields c) + LENGTH c.fields
Proof
  simp[IndSpec_minorTyN_shape, Expr_piConcl_mkPis, Expr_piCount_mkPis,
       Expr_piConcl_mkAppN_bvar, Expr_headVarQ_mkAppN_bvar, Expr_piCount_mkAppN_bvar,
       IndSpec_length_ihCtxAt, IndSpec_length_fieldCtxAt]
QED
