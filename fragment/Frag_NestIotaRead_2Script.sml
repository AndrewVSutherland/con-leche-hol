Theory Frag_NestIotaRead_2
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
  Frag_NestIota_15 Frag_NestIota_16 Frag_NestIota_17 Frag_NestIota_18 Frag_NestIota_19 Frag_NestIotaRead_1

(* Lean: Fragment.IndSpec.headVar_minorTyK  NestIotaRead.lean:152 *)
Theorem IndSpec_headVar_minorTyK:
  Expr_headVarQ (Expr_piConcl (IndSpec_minorTyK SS N c j)) =
    SOME (LENGTH (CtorSpec_recFields (IndSpec_classCtor SS N c)) +
      LENGTH (IndSpec_classCtor SS N c).fields + (2 + IndSpec_n SS + j) - 2) /\
  Expr_piCount (IndSpec_minorTyK SS N c j) =
    LENGTH (CtorSpec_recFields (IndSpec_classCtor SS N c)) + LENGTH (IndSpec_classCtor SS N c).fields
Proof
  simp[IndSpec_minorTyK_shape, Expr_piConcl_mkPis, Expr_piCount_mkPis,
    Expr_piConcl_mkAppN_bvar, Expr_headVarQ_mkAppN_bvar,
    Expr_piCount_mkAppN_bvar, IndSpec_length_ihCtxAt, IndSpec_length_fieldCtxAt]
QED

(* Lean: Fragment.IndSpec.headVar_motiveTy1  NestIotaRead.lean:161 *)
Theorem IndSpec_headVar_motiveTy1:
  Expr_headVarQ (Expr_piConcl (IndSpec_motiveTy1 SS N)) = NONE
Proof
  simp[IndSpec_motiveTy1_def, Expr_piConcl_mkPis, Expr_piConcl_def,
    Expr_headVarQ_def, Expr_head_def]
QED

Theorem nested_read_dom_N[local]:
  q < IndSpec_nP SS + 2 + (IndSpec_n SS + NestInfo_nK N) ==>
  Expr_piDomQ (IndSpec_recTypeN SS N) q =
    oEL q (REVERSE (IndSpec_extrasN SS N ++ SS.toIndBase.params))
Proof
  strip_tac >>
  mp_tac (Q.INST [`TT` |-> `IndSpec_recTypeN SS N`] IndSpec_piDomQ_prefix) >>
  simp[IndSpec_recTypeN_def] >> metis_tac[]
QED

Theorem nested_read_dom_1[local]:
  q < IndSpec_nP SS + 2 + (IndSpec_n SS + NestInfo_nK N) ==>
  Expr_piDomQ (IndSpec_rec1Type SS N) q =
    oEL q (REVERSE (IndSpec_extrasN SS N ++ SS.toIndBase.params))
Proof
  strip_tac >>
  mp_tac (Q.INST [`TT` |-> `IndSpec_rec1Type SS N`] IndSpec_piDomQ_prefix) >>
  simp[IndSpec_rec1Type_def] >> metis_tac[]
QED

Theorem nested_read_filter_end[local]:
  !p a n. (!q. q < a ==> ~p q) ==> (!j. j < n ==> p (a + j)) ==>
    FILTER p (COUNT_LIST (a + n)) = MAP (\x. a + x) (COUNT_LIST n)
Proof
  rpt gen_tac >>
  mp_tac (Q.SPECL [`p`, `a`, `n`, `0`] filter_range_interval) >> simp[]
QED

(* Lean: Fragment.IndSpec.minorsOf_recTypeN  NestIotaRead.lean:165 *)
Theorem IndSpec_minorsOf_recTypeN:
  minorsOf (IndSpec_recTypeN SS N) (IndSpec_nP SS + 2 + (IndSpec_n SS + NestInfo_nK N))
    (IndSpec_nP SS) = MAP (\x. IndSpec_nP SS + 2 + x) (COUNT_LIST (IndSpec_n SS))
Proof
  simp_tac bool_ss [minorsOf_def, ADD_ASSOC] >>
  irule filter_range_interval >> rpt conj_tac >> rpt gen_tac >> disch_tac
  >- (Cases_on `q = IndSpec_nP SS + 1`
      >- (`IndSpec_nP SS + 1 < IndSpec_nP SS + 2 + (IndSpec_n SS + NestInfo_nK N)` by
            intLib.ARITH_TAC >>
          asm_simp_tac bool_ss[option_CLAUSES, nested_read_dom_N, IndSpec_extras_at_motive1,
            IndSpec_headVar_motiveTy1]) >>
      `~(IndSpec_nP SS < q)` by intLib.ARITH_TAC >> simp[])
  >- (`IndSpec_nP SS + 2 + IndSpec_n SS + j < IndSpec_nP SS + 2 + (IndSpec_n SS + NestInfo_nK N)` by
        intLib.ARITH_TAC >>
      asm_simp_tac bool_ss[option_CLAUSES, nested_read_dom_N, IndSpec_extras_at_minorK,
        IndSpec_headVar_minorTyK] >> intLib.ARITH_TAC)
  >- (`IndSpec_nP SS + 2 + j < IndSpec_nP SS + 2 + (IndSpec_n SS + NestInfo_nK N)` by
        intLib.ARITH_TAC >>
      asm_simp_tac bool_ss[option_CLAUSES, nested_read_dom_N, IndSpec_extras_at_minorN,
        IndSpec_headVar_minorTyN] >> intLib.ARITH_TAC)
QED

(* Lean: Fragment.IndSpec.minorsOf_rec1Type  NestIotaRead.lean:191 *)
Theorem IndSpec_minorsOf_rec1Type:
  minorsOf (IndSpec_rec1Type SS N) (IndSpec_nP SS + 2 + (IndSpec_n SS + NestInfo_nK N))
    (IndSpec_nP SS + 1) = MAP (\x. IndSpec_nP SS + 2 + IndSpec_n SS + x) (COUNT_LIST (NestInfo_nK N))
Proof
  simp_tac bool_ss [minorsOf_def, ADD_ASSOC] >>
  irule nested_read_filter_end >> rpt conj_tac >> rpt gen_tac >> disch_tac
  >- (Cases_on `IndSpec_nP SS + 1 < q` >> simp[] >>
      `?j. q = IndSpec_nP SS + 2 + j` by
        (qexists_tac `q - (IndSpec_nP SS + 2)` >> intLib.ARITH_TAC) >>
      `j < IndSpec_n SS` by intLib.ARITH_TAC >>
      `IndSpec_nP SS + 2 + j < IndSpec_nP SS + 2 + (IndSpec_n SS + NestInfo_nK N)` by
        intLib.ARITH_TAC >>
      qpat_x_assum `q = _` SUBST_ALL_TAC >>
      asm_simp_tac bool_ss[option_CLAUSES, nested_read_dom_1, IndSpec_extras_at_minorN,
        IndSpec_headVar_minorTyN] >> intLib.ARITH_TAC)
  >- (`IndSpec_nP SS + 2 + IndSpec_n SS + j < IndSpec_nP SS + 2 + (IndSpec_n SS + NestInfo_nK N)` by
        intLib.ARITH_TAC >>
      asm_simp_tac bool_ss[option_CLAUSES, nested_read_dom_1, IndSpec_extras_at_minorK,
        IndSpec_headVar_minorTyK] >> intLib.ARITH_TAC)
QED

(* Lean: Fragment.IndSpec.split_prefixN  NestIotaRead.lean:216 *)
Theorem IndSpec_split_prefixN:
  LENGTH (xs : 'V list) = IndSpec_nP SS + 2 + (IndSpec_n SS + NestInfo_nK N) ==>
  ?ps m' m1 mins minsK.
    xs = REVERSE ps ++ [m'; m1] ++ REVERSE mins ++ REVERSE minsK /\
    LENGTH ps = IndSpec_nP SS /\ LENGTH mins = IndSpec_n SS /\ LENGTH minsK = NestInfo_nK N
Proof
  strip_tac >>
  `LENGTH (DROP (IndSpec_nP SS) xs) = 2 + (IndSpec_n SS + NestInfo_nK N)` by
    (simp[LENGTH_DROP] >> intLib.ARITH_TAC) >>
  Cases_on `DROP (IndSpec_nP SS) xs` >> fs[] >>
  Cases_on `t` >> fs[] >> TRY intLib.ARITH_TAC >>
  qexistsl_tac [`REVERSE (TAKE (IndSpec_nP SS) xs)`, `h`, `h'`,
    `REVERSE (TAKE (IndSpec_n SS) t')`, `REVERSE (DROP (IndSpec_n SS) t')`] >>
  conj_tac
  >- (simp_tac bool_ss [REVERSE_REVERSE, GSYM APPEND_ASSOC, APPEND, TAKE_DROP] >>
      qpat_x_assum `DROP _ _ = _` (fn th => PURE_ONCE_REWRITE_TAC [GSYM th] >> simp[])) >>
  simp[LENGTH_TAKE_EQ, LENGTH_DROP] >> intLib.ARITH_TAC
QED
