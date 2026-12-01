Theory Frag_NestIota_8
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
  Frag_BlockModel_1 Frag_BlockModel_2 Frag_BlockModel_3 Frag_BlockModel_4 Frag_InstallNest_1 Frag_InstallNest_2
  Frag_InstallNest_3 Frag_InstallNest_4 Frag_InstallNest_5 Frag_InstallNest_6 Frag_InstallNest_7
  Frag_InstallNest_8 Frag_NestIota_1 Frag_NestIota_2 Frag_NestIota_3 Frag_NestIota_4 Frag_NestIota_5
  Frag_NestIota_6 Frag_NestIota_7

Theorem indspec_ihtypedn_irrel_minorsk:
  IndSpec_IhTypedN L SS M ls ps
    <|m := m'; m1 := m1; mins := mins; minsK := minsK|> fs =
  IndSpec_IhTypedN L SS M ls ps
    <|m := m'; m1 := m1; mins := mins; minsK := []|> fs
Proof
  rw[FUN_EQ_THM] >> PairCases_on `x` >> Cases_on `x1` >>
  simp[IndSpec_IhTypedN_def]
QED

Theorem indspec_mem_oel:
  MEM x xs <=> ?j. oEL j xs = SOME x
Proof
  simp[listTheory.MEM_EL, listTheory.oEL_THM] >> metis_tac[]
QED

val recs_model = `IndSpec_M3N L SS M N`;
val recs_ls = `MAP phir SS.toIndBase.lparams`;
val recs_ex = `<|m := m'; m1 := m1; mins := mins; minsK := minsK|>`;

(* Specialise a theorem, discharging intervening hypotheses from the context. *)
fun recs_use th args n finish (asl,w) =
  let
    fun libvar vs = List.find (fn v => fst (dest_var v) = "L") vs
    fun realtype h =
      case (libvar (free_vars (concl h)), libvar (free_varsl asl)) of
        (SOME x, SOME y) => INST_TYPE (match_type (type_of x) (type_of y)) h
      | _ => h
    fun discharge h =
      let val (ant,_) = dest_imp (concl h)
      in MP h (TAC_PROOF ((asl,ant),
        REPEAT CONJ_TAC >> FIRST_ASSUM ACCEPT_TAC))
        handle HOL_ERR _ => raise Fail ("Undischarged: " ^ term_to_string ant)
      end
    fun specs h [] = h
      | specs h (a::rest) =
          if is_forall (concl h) then
            specs (realtype (PURE_REWRITE_RULE [RecEx_accfupds, combinTheory.K_THM]
                              (Q.SPEC a h))) rest
          else specs (discharge h) (a::rest)
    fun mps h 0 = h
      | mps h k = mps (discharge h) (k-1)
  in finish (mps (specs (realtype th) args) n) (asl,w) end;

fun recs_add th args n = recs_use th args n (MAP_EVERY ASSUME_TAC o CONJUNCTS);

(* Lean: Fragment.IndSpec.recs_typed  NestIota.lean:1272 *)
Theorem IndSpec_recs_typed:
  (IndLib (L : 'V lib) /\ LevelOracle lo) ==>
  !env SS N. Env_Scoped env ==>
  !M. BlockModel L env M ==>
  IndSpec_OkN lo SS N env ==>
  !phir rho ps m1 m' mins minsK. (LENGTH ps = IndSpec_nP SS) ==>
  FitsVals L M (IndSpec_psi SS (MAP phir SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps ==>
  L.Mem m' (interp L (IndSpec_M3N L SS M N) phir (consList ps rho) (IndSpec_motiveTy SS)) ==> L.Mem m1 (interp
    L (IndSpec_M3N L SS M N) phir (cons m' (consList ps rho)) (IndSpec_motiveTy1 SS N)) ==> (LENGTH mins =
    IndSpec_n SS) ==> (LENGTH minsK = NestInfo_nK N) ==> FitsVals L (IndSpec_M3N L SS M N) phir (consList [m1;
    m'] (consList ps rho)) (IndSpec_minorsCtxN SS) mins ==> FitsVals L (IndSpec_M3N L SS M N) phir (consList
    (mins ++ [m1; m']) (consList ps rho)) (IndSpec_minorsCtxK SS N) minsK ==> CtxWD L (IndSpec_M3N L SS M N)
    phir (consList ps rho) (IndSpec_extrasN SS N) ==> ((~(IndSpec_qv SS phir) ==> ((!iss t. L.Mem t
    (IndSpec_Fam L SS M (MAP phir SS.toIndBase.lparams) ps iss) ==> L.Mem (IndSpec_recSemN L SS M (MAP phir
    SS.toIndBase.lparams) N ps <| m := m'; m1 := m1; mins := mins; minsK := minsK |> iss t) (appList L m'
    (REVERSE iss ++ [t]))) /\ (!t. L.Mem t (IndSpec_classAt L SS M (MAP phir SS.toIndBase.lparams) N ps) ==>
    L.Mem (IndSpec_rec1Sem L SS M (MAP phir SS.toIndBase.lparams) N ps <| m := m'; m1 := m1; mins := mins;
    minsK := minsK |> t) (appList L m1 [t])))) /\ ((IndSpec_qv SS phir ==> ((!iss t. L.Mem t (IndSpec_Fam L SS
    M (MAP phir SS.toIndBase.lparams) ps iss) ==> (appList L m' (REVERSE iss ++ [t]) = L.one)) /\ (!t. L.Mem t
    (IndSpec_classAt L SS M (MAP phir SS.toIndBase.lparams) N ps) ==> (appList L m1 [t] = L.one)))) /\ ((!iss
    t. L.Mem t (IndSpec_Fam L SS M (MAP phir SS.toIndBase.lparams) ps iss) ==> SetLib_IsTy L (appList L m'
    (REVERSE iss ++ [t]))) /\ (!t. L.Mem t (IndSpec_classAt L SS M (MAP phir SS.toIndBase.lparams) N ps) ==>
    SetLib_IsTy L (appList L m1 [t])))))
Proof
  disch_tac >> rpt gen_tac >> disch_tac >> gen_tac >> disch_tac >>
  disch_tac >> rpt gen_tac >> NTAC 9 disch_tac >>
  fs[] >>
  `SetLib L` by fs[IndLib_def, UnivLib_def] >>
  recs_add IndSpec_OkN_scoped [] 2 >>
  recs_add IndSpec_OkN_nest [] 2 >>
  recs_add IndSpec_OkN_freshI [] 2 >>
  recs_add IndSpec_K_law [] 3 >>
  recs_add IndSpec_reader3N [`phir`] 0 >>
  recs_add IndSpec_memberIdx_fits [`env`,`SS`,`N`,`M`,`phir`,`ps`] 1 >>
  recs_add IndSpec_nestFit [`phir`] 0 >>
  recs_add IndSpec_nestFacts [`phir`] 0 >>
  recs_add IndSpec_K_ctors_stored [`env`,`SS`,`N`,`M`] 2 >>
  recs_add IndSpec_noRecDepN [] 2 >>
  recs_add IndSpec_domsBounded_ofN [`phir`,`rho`,`ps`] 2 >>
  recs_add IndSpec_contOk [`phir`,`ps`] 1 >>
  recs_add IndSpec_wd_minors_of_extrasN
    [`SS`,`N`,`IndSpec_M3N L SS M N`,`phir`,`ps`,`m1`,`m'`,`mins`,`rho`] 4 >>
  imp_res_tac (iffLR IndSpec_Reader2_def) >>
  `!c. MEM c SS.toIndBase.ctors ==>
    CtxWD L (IndSpec_M3N L SS M N) phir (consList ps rho) (IndSpec_fieldCtx SS c.fields)` by
    (rpt strip_tac >> recs_use IndSpec_wdFieldCtxN [`env`,`SS`,`N`,`M`,`phir`,`rho`,`c`,`ps`] 2 ACCEPT_TAC) >>
  `!c. MEM c N.K.ctors ==> CtxWD L (IndSpec_M3N L SS M N) phir (consList ps rho)
    (IndSpec_fieldCtx SS (IndSpec_classCtor SS N c).fields)` by
    (rpt gen_tac >> simp[indspec_mem_oel] >> strip_tac >>
     recs_use IndSpec_wdFieldCtxK
       [`SS`,`N`,recs_model,`phir`,`ps`,`m1`,`m'`,`mins`,`minsK`,`rho`,`j`,`c`] 1 ACCEPT_TAC) >>
  `!j c. oEL j SS.toIndBase.ctors = SOME c ==> !fs.
    IndSpec_FitsFields L SS M (MAP phir SS.toIndBase.lparams)
      (IndSpec_Fam L SS M (MAP phir SS.toIndBase.lparams) ps) ps c.fields fs ==>
    FitsVals L M (IndSpec_psi SS (MAP phir SS.toIndBase.lparams)) (envP L ps) SS.toIndBase.indices
      (IndSpec_idxVals L SS M (MAP phir SS.toIndBase.lparams) (consList fs (envP L ps)) c.idx)` by
    (rpt strip_tac >> `MEM c SS.toIndBase.ctors` by (simp[indspec_mem_oel] >> metis_tac[]) >>
     recs_add IndSpec_wd_ctorTypeN [`c`,`phir`,`rho`] 0 >>
     recs_add IndSpec_ty_ctorTypeN [`c`,`phir`,`rho`] 0 >>
     recs_use (Q.INST [`phi` |-> `phir`, `phi'` |-> `phir`, `M'` |-> recs_model,
                       `FF` |-> `IndSpec_Fam L SS M`] IndSpec_Reader_idxFit_of_wd) [] 9
       (fn th => recs_use (CONJUNCT2 th) [`fs`] 1 (ACCEPT_TAC o CONJUNCT2 o CONJUNCT2))) >>
  recs_add (Q.INST [`ls` |-> recs_ls] IndSpec_idx_fits_of_mem_Fam) [] 5 >>
  `!iss t. L.Mem t (IndSpec_Fam L SS M (MAP phir SS.toIndBase.lparams) ps iss) ==>
    L.Mem (appList L m' (REVERSE iss ++ [t])) (SetLib_typeU L (Level_eval phir (IndSpec_ell SS)))` by
    (rpt strip_tac >>
     `FitsVals L M (IndSpec_psi SS (MAP phir SS.toIndBase.lparams)) (envP L ps) SS.toIndBase.indices iss`
       by metis_tac[] >>
     recs_use (Q.INST [`phi` |-> `phir`, `phi'` |-> `phir`, `M'` |-> recs_model,
                       `FF` |-> `IndSpec_Fam L SS M`, `m` |-> `m'`] IndSpec_Reader_motiveOk_of_mem)
       [`iss`,`t`] 1 ACCEPT_TAC) >>
  recs_add IndSpec_Reader_motive1Ok_of_mem
    [`SS`,`N`,`L`,`M`,`phir`,`env`,recs_model,`phir`,`ps`,`m'`,`m1`,`rho`] 4 >>
  `!j c. oEL j SS.toIndBase.ctors = SOME c ==>
    IndSpec_MinorOkN L SS M (MAP phir SS.toIndBase.lparams) ps
      <|m := m'; m1 := m1; mins := mins; minsK := minsK|> j c` by
    (simp[IndSpec_MinorOkN_def, indspec_ihtypedn_irrel_minorsk] >> rpt strip_tac >>
     recs_use IndSpec_Reader2_minorOkN_of_fits
       [`SS`,`L`,`M`,`phir`,`env`,recs_model,`phir`,`ps`,`rho`,`m1`,`m'`,`mins`,`j`,`c`,`fs`,`ihs`] 1
       (ACCEPT_TAC o CONJUNCT1)) >>
  `!iss t. L.Mem t (IndSpec_Fam L SS M (MAP phir SS.toIndBase.lparams) ps iss) ==>
      SetLib_IsTy L (appList L m' (REVERSE iss ++ [t]))` by
    (rpt strip_tac >> irule SetLib_IsTy_of_mem_typeU >> metis_tac[]) >>
  `~IndSpec_z SS (MAP phir SS.toIndBase.lparams) ==>
    (!j c. oEL j N.K.ctors = SOME c ==>
      IndSpec_MinorOkK L SS M (MAP phir SS.toIndBase.lparams) N ps
        <|m := m'; m1 := m1; mins := mins; minsK := minsK|> j c)` by
    (simp[IndSpec_MinorOkK_def] >> rpt strip_tac >>
     recs_use IndSpec_Reader2_minorOkK_of_fits
       [`SS`,`N`,`L`,`M`,`phir`,`env`,recs_model,`phir`,`ps`,`rho`,`m1`,`m'`,`mins`,`minsK`,
        `j`,`c`,`fs`,`ihs`] 1 (ACCEPT_TAC o CONJUNCT1)) >>
  conj_tac >-
    (disch_tac >> recs_add IndSpec_z_false_of_q [`phir`,`phir`] 1 >>
     recs_add IndSpec_classLaws [`phir`,`ps`] 1 >>
     `!j c. oEL j N.K.ctors = SOME c ==>
       IndSpec_MinorOkK L SS M (MAP phir SS.toIndBase.lparams) N ps
         <|m := m'; m1 := m1; mins := mins; minsK := minsK|> j c` by metis_tac[] >>
     recs_use (Q.INST [`ls` |-> recs_ls] IndSpec_recSemN_mem) [`ps`,recs_ex] 3 ACCEPT_TAC) >>
  conj_tac >-
    (disch_tac >>
     `Level_eval phir (IndSpec_ell SS) = 0` by metis_tac[IndSpec_q_holds] >>
     `(!iss t. L.Mem t (IndSpec_Fam L SS M (MAP phir SS.toIndBase.lparams) ps iss) ==>
        ?v. L.Mem v (appList L m' (REVERSE iss ++ [t]))) /\
      (!t. L.Mem t (IndSpec_classAt L SS M (MAP phir SS.toIndBase.lparams) N ps) ==>
        ?v. L.Mem v (appList L m1 [t]))` by
       (Cases_on `IndSpec_z SS (MAP phir SS.toIndBase.lparams)` >-
         (recs_add IndSpec_OkN_nestScoped [] 2 >>
          qpat_x_assum `IndSpec_NestScoped SS env` (mp_tac o REWRITE_RULE [IndSpec_NestScoped_def]) >>
          disch_then (qspec_then `N` mp_tac) >> impl_tac >- FIRST_ASSUM ACCEPT_TAC >> strip_tac >>
          `!j c. oEL j N.K.ctors = SOME c ==> !fs.
             IndSpec_FitsFields L SS M (MAP phir SS.toIndBase.lparams)
                (IndSpec_Fam L SS M (MAP phir SS.toIndBase.lparams) ps) ps (IndSpec_classCtor SS N c).fields fs ==>
             !ihs. ListRel (IndSpec_IhTypedN L SS M (MAP phir SS.toIndBase.lparams) ps
                 <|m := m'; m1 := m1; mins := mins; minsK := minsK|> fs)
                 (CtorSpec_recFields (IndSpec_classCtor SS N c)) ihs ==>
             L.Mem (appList L (IndSpec_minorKAt L N minsK j) (REVERSE fs ++ ihs)) (appList L m1 [L.pt])` by
            (rpt strip_tac >> recs_use IndSpec_Reader2_minorOkK_of_fits_prop
              [`env`,`SS`,`N`,`M`,`phir`,recs_model,`phir`,`ps`,`rho`,`m1`,`m'`,`mins`,`minsK`,`j`,`c`,`fs`,`ihs`]
              1 (ACCEPT_TAC o CONJUNCT1)) >>
          recs_use IndSpec_motives_inhabited_prop [`env`,`SS`,`N`,`M`,recs_ls,`ps`,recs_ex] 3 ACCEPT_TAC) >>
        recs_add IndSpec_classLaws [`phir`,`ps`] 1 >>
        `!j c. oEL j N.K.ctors = SOME c ==>
          IndSpec_MinorOkK L SS M (MAP phir SS.toIndBase.lparams) N ps
            <|m := m'; m1 := m1; mins := mins; minsK := minsK|> j c` by metis_tac[] >>
        recs_use (Q.INST [`ls` |-> recs_ls] IndSpec_motive_inhabitedN) [`ps`,recs_ex] 3 ACCEPT_TAC) >>
     conj_tac >> rpt strip_tac >> irule SetLib_eq_one_of_mem_univ_zero >>
     FULL_SIMP_TAC bool_ss [GSYM SetLib_mem_typeU_zero] >> metis_tac[]) >>
  conj_tac >- FIRST_ASSUM ACCEPT_TAC >>
  rpt strip_tac >> irule SetLib_IsTy_of_mem_typeU >> metis_tac[]
QED
