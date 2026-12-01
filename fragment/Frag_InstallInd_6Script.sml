Theory Frag_InstallInd_6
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
  Frag_Read_1 Frag_Read_2 Frag_Read_3 Frag_Read_4 Frag_Read_5 Frag_Read_6 Frag_Read_7 Frag_Uniq_1
  Frag_InstallRead1_1 Frag_InstallRead2_1 Frag_InstallRead2_2 Frag_InstallScope_1 Frag_InstallScope_2
  Frag_InstallScope_3 Frag_InstallScope_4 Frag_InstallScope_5 Frag_InstallRead3_1 Frag_InstallRead3_2
  Frag_InstallInd_1 Frag_InstallInd_2 Frag_InstallInd_3 Frag_InstallInd_4 Frag_InstallInd_5

fun rec_inst qs th =
  Q.INST qs (INST_TYPE (map (fn ty => ty |-> ``:'V``) (type_vars_in_term (concl th))) th)

(* Lean: Fragment.IndSpec.recVal_agree  InstallInd.lean:939 *)
Theorem IndSpec_recVal_agree:
  LENGTH lsr = LENGTH (IndSpec_recLparams SS) ==> !n. MEM n (IndSpec_recLparams SS) ==> valOf (IndSpec_recLparams SS) (MAP (Level_eval phi) lsr) n = Level_substVal phi (IndSpec_recLparams SS) lsr n
Proof
  simp[valOf_map_eval]
QED

(* Lean: Fragment.IndSpec.block_levels_eq  InstallInd.lean:947 *)
Theorem IndSpec_block_levels_eq:
  LENGTH lsr = LENGTH (IndSpec_recLparams SS) ==> MAP (valOf (IndSpec_recLparams SS) (MAP (Level_eval phi) lsr)) SS.toIndBase.lparams = MAP (Level_substVal phi (IndSpec_recLparams SS) lsr) SS.toIndBase.lparams
Proof
  strip_tac >> irule MAP_CONG >> simp[] >>
  metis_tac[IndSpec_recVal_agree, IndSpec_lparams_sub_recLparams]
QED

(* Lean: Fragment.IndSpec.recAgree_of  InstallInd.lean:954 *)
Theorem IndSpec_recAgree_of:
  LENGTH lsr = LENGTH (IndSpec_recLparams SS) ==> IndSpec_RecAgree (valOf (IndSpec_recLparams SS) (MAP (Level_eval phi) lsr)) (Level_substVal phi (IndSpec_recLparams SS) lsr) SS
Proof
  rw[IndSpec_RecAgree_def] >> irule Level_eval_congr >>
  qexists_tac `IndSpec_recLparams SS` >>
  simp[IndSpec_recVal_agree, IndSpec_ell_paramsIn]
QED

Theorem rec_read_shift:
  LENGTH (xs : 'V list) = k ==> shiftE k 0 (consList (xs ++ ys) rho) = consList ys rho
Proof
  strip_tac >> gvs[consList_append, shiftE_consList]
QED

Theorem rec_read_prefix:
  consList (xs ++ (m : 'V) :: ys) rho (LENGTH xs) = m
Proof
  simp[consList_append] >>
  qspecl_then [`xs`, `consList (m::ys) rho`, `0`] mp_tac consList_ge >>
  simp[consList_def,cons_def]
QED

Theorem rec_read_ctx:
  LENGTH iss = ni /\ LENGTH mins = nm ==>
  let EE = consList ((t : 'V) :: (iss ++ mins ++ [m] ++ ps)) XX in
  shiftE 1 0 EE = consList iss (consList mins (cons m (consList ps XX))) /\
  shiftE (1 + ni) 0 EE = consList mins (cons m (consList ps XX)) /\
  shiftE (1 + ni + nm + 1) 0 EE = consList ps XX /\
  EE (1 + ni + nm) = m /\ EE 0 = t
Proof
  strip_tac >> SIMP_TAC std_ss [LET_THM] >> rpt conj_tac
  >- simp[consList_def,consList_append,shiftE_def,FUN_EQ_THM,GSYM ADD1,cons_def]
  >- (mp_tac (rec_inst [`xs` |-> `t::iss`, `ys` |-> `mins ++ [m] ++ ps`,
                      `rho` |-> `XX`, `k` |-> `1 + ni`] rec_read_shift) >>
      impl_tac >- (simp[ADD1] >> decide_tac) >>
      simp[consList_def,consList_append])
  >- (mp_tac (rec_inst [`xs` |-> `(t::iss) ++ mins ++ [m]`, `ys` |-> `ps`,
                      `rho` |-> `XX`, `k` |-> `1 + ni + nm + 1`] rec_read_shift) >>
      impl_tac >- (simp[ADD1] >> decide_tac) >>
      simp[APPEND_ASSOC,consList_append,consList_def])
  >- (`LENGTH ((t::iss) ++ mins) = 1 + ni + nm` by (simp[ADD1] >> decide_tac) >>
      mp_tac (rec_inst [`xs` |-> `(t::iss) ++ mins`, `ys` |-> `ps`,
                      `rho` |-> `XX`] rec_read_prefix) >>
      simp[APPEND_ASSOC,consList_append,consList_def])
  >- simp[cons_def,consList_def]
QED

(* Lean: Fragment.IndSpec.recF_read  InstallInd.lean:960 *)
Theorem IndSpec_recF_read:
  IndLib (L : 'V lib) ==> LENGTH iss = IndSpec_nI SS ==> LENGTH mins = IndSpec_n SS ==> LENGTH ps = IndSpec_nP SS ==> !XX. IndSpec_recSem L SS M' ls
    (readEnv (IndSpec_nP SS) (shiftE (1 + IndSpec_nI SS + IndSpec_n SS + 1) 0 (consList (t :: (iss ++ mins ++ [m] ++ ps)) XX)))
    (consList (t :: (iss ++ mins ++ [m] ++ ps)) XX (1 + IndSpec_nI SS + IndSpec_n SS))
    (readEnv (IndSpec_n SS) (shiftE (1 + IndSpec_nI SS) 0 (consList (t :: (iss ++ mins ++ [m] ++ ps)) XX)))
    (readEnv (IndSpec_nI SS) (shiftE 1 0 (consList (t :: (iss ++ mins ++ [m] ++ ps)) XX)))
    (consList (t :: (iss ++ mins ++ [m] ++ ps)) XX 0) = IndSpec_recSem L SS M' ls ps m mins iss t
Proof
  rpt strip_tac >>
  `shiftE 1 0 (consList (t::(iss ++ mins ++ [m] ++ ps)) XX) =
    consList iss (consList mins (cons m (consList ps XX))) /\
   shiftE (1 + IndSpec_nI SS) 0 (consList (t::(iss ++ mins ++ [m] ++ ps)) XX) =
    consList mins (cons m (consList ps XX)) /\
   shiftE (1 + IndSpec_nI SS + IndSpec_n SS + 1) 0 (consList (t::(iss ++ mins ++ [m] ++ ps)) XX) = consList ps XX /\
   consList (t::(iss ++ mins ++ [m] ++ ps)) XX (1 + IndSpec_nI SS + IndSpec_n SS) = m /\
   consList (t::(iss ++ mins ++ [m] ++ ps)) XX 0 = t`
   by (irule (SIMP_RULE std_ss [LET_THM] rec_read_ctx) >> simp[]) >>
  simp[readEnv_consList]
QED

(* Lean: Fragment.IndSpec.read_recBody  InstallInd.lean:991 *)
Theorem IndSpec_read_recBody:
  IndLib (L : 'V lib) ==> LENGTH iss = IndSpec_nI SS ==> LENGTH mins = IndSpec_n SS ==> !XX. interp L M' phi' (consList (t :: (iss ++ mins ++ [m] ++ ps)) XX)
    (Expr_mkAppN (Expr_bvar (1 + IndSpec_nI SS + IndSpec_n SS))
      (Expr_varsAt 1 (IndSpec_nI SS) ++ [Expr_bvar 0])) = appList L m (REVERSE iss ++ [t])
Proof
  rpt strip_tac >>
  `SetLib L` by fs[IndLib_def,UnivLib_def] >>
  `shiftE 1 0 (consList (t::(iss ++ mins ++ [m] ++ ps)) XX) =
    consList iss (consList mins (cons m (consList ps XX))) /\
   shiftE (1 + IndSpec_nI SS) 0 (consList (t::(iss ++ mins ++ [m] ++ ps)) XX) =
    consList mins (cons m (consList ps XX)) /\
   shiftE (1 + IndSpec_nI SS + IndSpec_n SS + 1) 0 (consList (t::(iss ++ mins ++ [m] ++ ps)) XX) = consList ps XX /\
   consList (t::(iss ++ mins ++ [m] ++ ps)) XX (1 + IndSpec_nI SS + IndSpec_n SS) = m /\
   consList (t::(iss ++ mins ++ [m] ++ ps)) XX 0 = t`
   by (irule (SIMP_RULE std_ss [LET_THM] rec_read_ctx) >> simp[]) >>
  simp[interp_mkAppN_appList,interp_bvar,MAP_APPEND,interp_varsAt,readEnv_consList]
QED

Theorem rec_ctx_append:
  !aa bb L MM ph EE.
  SetLib L /\ CtxWD L MM ph EE (aa ++ bb) ==>
  CtxWD L MM ph EE bb /\
  (!ws. FitsVals L MM ph EE bb ws ==> CtxWD L MM ph (consList ws EE) aa)
Proof
  Induct >> simp[CtxWD_def] >> rpt gen_tac >> strip_tac >>
  first_x_assum (drule_all_then strip_assume_tac) >> simp[] >>
  rpt strip_tac >>
  `LENGTH vs = LENGTH aa` by metis_tac[FitsVals_length] >>
  `FitsVals L MM ph EE (aa ++ bb) (vs ++ ws)` by simp[FitsVals_append] >>
  metis_tac[consList_append]
QED

(* Lean: Fragment.IndSpec.minorOk_of_fits  InstallInd.lean:1012 *)
Theorem IndSpec_minorOk_of_fits:
  IndLib (L : 'V lib) /\ LevelOracle lo ==> SS.nest = NONE ==> Env_Scoped env ==>
  EnvModel L env M ==> IndSpec_Ok lo SS env ==>
  !phir rho ps. LENGTH ps = IndSpec_nP SS ==> FitsVals L M (IndSpec_psi SS (MAP phir SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps ==>
  !m'. L.Mem m' (interp L (IndSpec_M3 L SS M) phir (consList ps rho) (IndSpec_motiveTy SS)) ==>
  !mins. LENGTH mins = IndSpec_n SS ==>
  FitsVals L (IndSpec_M3 L SS M) phir (cons m' (consList ps rho)) (IndSpec_minorsCtx SS) mins ==>
  !j c. oEL j SS.toIndBase.ctors = SOME c ==> !fs. IndSpec_FitsFields L SS M (MAP phir SS.toIndBase.lparams) (IndSpec_Fam L SS M (MAP phir SS.toIndBase.lparams) ps) ps c.fields fs ==>
  !ihs. ListRel (IndSpec_IhTyped L SS M (MAP phir SS.toIndBase.lparams) ps m' fs) (CtorSpec_recFields c) ihs ==>
  L.Mem (appList L (IndSpec_minorAt L SS mins j) (REVERSE fs ++ ihs))
    (appList L m' (REVERSE (IndSpec_idxVals L SS M (MAP phir SS.toIndBase.lparams) (consList fs (envP L ps)) c.idx) ++
                    [IndSpec_ctorVal L SS (MAP phir SS.toIndBase.lparams) j fs])) /\
  SpineOk L (IndSpec_minorAt L SS mins j) (REVERSE fs ++ ihs)
Proof
  rpt (gen_tac ORELSE (disch_then strip_assume_tac)) >>
  `SetLib L` by fs[IndLib_def, UnivLib_def] >>
  `IndSpec_Scoped SS env` by metis_tac[IndSpec_Ok_scoped] >>
  `Env_findQ env SS.toIndBase.name = NONE` by metis_tac[IndSpec_Ok_freshI] >>
  `IndSpec_Reader2 L env SS M phir (IndSpec_M3 L SS M) phir` by metis_tac[IndSpec_reader3] >>
  `IndSpec_Reader L SS env M phir (IndSpec_Fam L SS M) (IndSpec_M3 L SS M) phir`
    by fs[IndSpec_Reader2_def] >>
  `MEM c SS.toIndBase.ctors /\ j < IndSpec_n SS` by
    (fs[oEL_EQ_EL, IndSpec_n_def] >> metis_tac[MEM_EL]) >>
  `LENGTH (DROP (IndSpec_n SS - j) mins) = j` by (simp[LENGTH_DROP] >> decide_tac) >>
  `WellDenoted L (IndSpec_M3 L SS M) phir rho (IndSpec_ctorType SS c)` by metis_tac[IndSpec_wd_ctorType] >>
  `SetLib_IsTy L (interp L (IndSpec_M3 L SS M) phir rho (IndSpec_ctorType SS c))`
    by metis_tac[IndSpec_ty_ctorType] >>
  `IndSpec_NestFit L SS M phir` by metis_tac[IndSpec_NestFit_of_plain] >>
  `CtxWD L (IndSpec_M3 L SS M) phir (consList ps rho) (IndSpec_fieldCtx SS c.fields)` by
    (mp_tac (rec_inst [`phi` |-> `phir`, `phi'` |-> `phir`, `M'` |-> `IndSpec_M3 L SS M`,
                      `FF` |-> `IndSpec_Fam L SS M`] IndSpec_Reader_idxFit_of_wd) >> simp[]) >>
  `CtxWD L (IndSpec_M3 L SS M) phir rho (IndSpec_recCtx SS)` by
    (sg `WellDenoted L (IndSpec_M3 L SS M) phir rho (IndSpec_recType SS)`
     >- metis_tac[IndSpec_wd_recType] >> pop_assum mp_tac >> simp[IndSpec_recType_eq, WellDenoted_mkPis]) >>
  `FitsVals L (IndSpec_M3 L SS M) phir rho SS.toIndBase.params ps` by
    (mp_tac (rec_inst [`phi` |-> `phir`, `phi'` |-> `phir`, `M'` |-> `IndSpec_M3 L SS M`,
                      `FF` |-> `IndSpec_Fam L SS M`] IndSpec_Reader_fits_params) >> simp[]) >>
  qabbrev_tac `pre = IndSpec_famVars SS (IndSpec_n SS + 1) :: IndSpec_indicesAt SS (IndSpec_n SS + 1)` >>
  `IndSpec_recCtx SS = ((pre ++ IndSpec_minorsCtx SS) ++ [IndSpec_motiveTy SS]) ++ SS.toIndBase.params`
    by simp[Abbr`pre`, IndSpec_recCtx_def, APPEND_ASSOC] >>
  `CtxWD L (IndSpec_M3 L SS M) phir (consList ps rho)
         ((pre ++ IndSpec_minorsCtx SS) ++ [IndSpec_motiveTy SS])` by metis_tac[rec_ctx_append] >>
  `FitsVals L (IndSpec_M3 L SS M) phir (consList ps rho) [IndSpec_motiveTy SS] [m']`
    by simp[FitsVals_def,consList_def] >>
  `CtxWD L (IndSpec_M3 L SS M) phir (cons m' (consList ps rho)) (IndSpec_minorsCtx SS)` by
    (`CtxWD L (IndSpec_M3 L SS M) phir (consList [m'] (consList ps rho)) (pre ++ IndSpec_minorsCtx SS)`
      by metis_tac[rec_ctx_append] >> fs[consList_def] >> metis_tac[rec_ctx_append]) >>
  fs[IndSpec_minorsCtx_eq] >>
  `L.Mem (IndSpec_minorAt L SS mins j)
     (interp L (IndSpec_M3 L SS M) phir (consList (DROP (IndSpec_n SS - j) mins) (cons m' (consList ps rho)))
       (IndSpec_minorTy SS c j))` by
    (mp_tac (rec_inst [`M'` |-> `IndSpec_M3 L SS M`, `phi'` |-> `phir`, `EE` |-> `cons m' (consList ps rho)`,
          `cs` |-> `SS.toIndBase.ctors`, `j` |-> `0`, `i` |-> `j`, `minsI` |-> `mins`] IndSpec_fits_minorsFrom) >>
     simp[IndSpec_minorAt_def, IndSpec_n_def]) >>
  `WellDenoted L (IndSpec_M3 L SS M) phir (consList (DROP (IndSpec_n SS - j) mins) (cons m' (consList ps rho)))
      (IndSpec_minorTy SS c j)` by
    (mp_tac (rec_inst [`M'` |-> `IndSpec_M3 L SS M`, `phi'` |-> `phir`, `EE` |-> `cons m' (consList ps rho)`,
          `cs` |-> `SS.toIndBase.ctors`, `j` |-> `0`, `i` |-> `j`, `minsI` |-> `mins`] IndSpec_wd_minorsFrom) >>
     simp[IndSpec_n_def]) >>
  mp_tac (rec_inst [`M'` |-> `IndSpec_M3 L SS M`, `phi` |-> `phir`, `phi'` |-> `phir`, `m` |-> `m'`,
       `minsE` |-> `DROP (IndSpec_n SS - j) mins`, `mj` |-> `IndSpec_minorAt L SS mins j`] IndSpec_Reader2_minorOk) >>
  simp[]
QED

(* Lean: Fragment.IndSpec.recSet_mem  InstallInd.lean:1053 *)
Theorem IndSpec_recSet_mem:
  IndLib (L : 'V lib) /\ LevelOracle lo ==> SS.nest = NONE ==> Env_Scoped env ==>
  EnvModel L env M ==> IndSpec_Ok lo SS env ==>
  !phi rho lsr. LENGTH lsr = LENGTH (IndSpec_recLparams SS) ==>
  L.Mem (IndSpec_recSet L SS M (MAP (Level_eval phi) lsr)) (interp L (IndSpec_M3 L SS M) (Level_substVal phi (IndSpec_recLparams SS) lsr) rho (IndSpec_recType SS))
Proof
  rpt (gen_tac ORELSE (disch_then strip_assume_tac)) >>
  `SetLib L` by fs[IndLib_def, UnivLib_def] >>
  qabbrev_tac `pv = valOf (IndSpec_recLparams SS) (MAP (Level_eval phi) lsr)` >>
  qabbrev_tac `qv = Level_substVal phi (IndSpec_recLparams SS) lsr` >>
  `IndSpec_Scoped SS env` by metis_tac[IndSpec_Ok_scoped] >>
  `Env_findQ env SS.toIndBase.name = NONE` by metis_tac[IndSpec_Ok_freshI] >>
  `IndSpec_NoRecDep SS` by metis_tac[IndSpec_noRecDep] >>
  `IndSpec_RecAgree pv qv SS` by simp[Abbr`pv`, Abbr`qv`, IndSpec_recAgree_of] >>
  `MAP pv SS.toIndBase.lparams = MAP qv SS.toIndBase.lparams`
    by simp[Abbr`pv`, Abbr`qv`, IndSpec_block_levels_eq] >>
  `IndSpec_qv SS pv = IndSpec_qv SS qv` by metis_tac[IndSpec_RecAgree_q_holds] >>
  `!n. MEM n SS.toIndBase.lparams ==> pv n = qv n` by
    (simp[Abbr`pv`, Abbr`qv`] >> metis_tac[IndSpec_recVal_agree, IndSpec_lparams_sub_recLparams]) >>
  `IndSpec_Reader2 L env SS M qv (IndSpec_M2 L SS M) pv` by metis_tac[IndSpec_reader2] >>
  `IndSpec_Reader2 L env SS M qv (IndSpec_M3 L SS M) qv` by metis_tac[IndSpec_reader3] >>
  `IndSpec_Reader L SS env M qv (IndSpec_Fam L SS M) (IndSpec_M3 L SS M) qv`
    by fs[IndSpec_Reader2_def] >>
  `IndSpec_NestFit L SS M qv` by metis_tac[IndSpec_NestFit_of_plain] >>
  `!c ps. MEM c SS.toIndBase.ctors ==> LENGTH ps = IndSpec_nP SS ==>
      FitsVals L M (IndSpec_psi SS (MAP qv SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps ==>
      CtxWD L (IndSpec_M3 L SS M) qv (consList ps rho) (IndSpec_fieldCtx SS c.fields) /\
      (!fs. IndSpec_FitsFields L SS M (MAP qv SS.toIndBase.lparams)
              (IndSpec_Fam L SS M (MAP qv SS.toIndBase.lparams) ps) ps c.fields fs ==>
            FitsVals L M (IndSpec_psi SS (MAP qv SS.toIndBase.lparams)) (envP L ps) SS.toIndBase.indices
              (IndSpec_idxVals L SS M (MAP qv SS.toIndBase.lparams) (consList fs (envP L ps)) c.idx))` by
    (rpt (gen_tac ORELSE disch_tac) >>
     `WellDenoted L (IndSpec_M3 L SS M) qv rho (IndSpec_ctorType SS c)` by metis_tac[IndSpec_wd_ctorType] >>
     `SetLib_IsTy L (interp L (IndSpec_M3 L SS M) qv rho (IndSpec_ctorType SS c))`
       by metis_tac[IndSpec_ty_ctorType] >>
     mp_tac (rec_inst [`phi` |-> `qv`, `phi'` |-> `qv`, `M'` |-> `IndSpec_M3 L SS M`,
                     `FF` |-> `IndSpec_Fam L SS M`] IndSpec_Reader_idxFit_of_wd) >>
     simp[] >> metis_tac[]) >>
  `CtxAgree L (IndSpec_M2 L SS M) (IndSpec_M3 L SS M) pv qv (base L) rho (IndSpec_recCtx SS)` by
    (qspec_then `L` mp_tac IndSpec_Reader2_agree_recCtx >>
     asm_rewrite_tac[] >> disch_then (qspecl_then [`SS`,`M`,`qv`,`env`] mp_tac) >>
     asm_rewrite_tac[] >> disch_then (qspecl_then [`IndSpec_M2 L SS M`,`IndSpec_M3 L SS M`,`pv`,`qv`] mp_tac) >>
     asm_rewrite_tac[] >> disch_then (qspecl_then [`base L`,`rho`] mp_tac) >> metis_tac[]) >>
  PURE_REWRITE_TAC [IndSpec_recSet_def, LET_THM, GSYM IndSpec_recCtx_def, IndSpec_recType_eq] >>
  asm_simp_tac std_ss [interp_mkPis] >>
  qunabbrev_tac `pv` >> qunabbrev_tac `qv` >>
  asm_simp_tac std_ss [] >>
  qabbrev_tac `pv = valOf (IndSpec_recLparams SS) (MAP (Level_eval phi) lsr)` >>
  qabbrev_tac `qv = Level_substVal phi (IndSpec_recLparams SS) lsr` >>
  qabbrev_tac `RR = \EE. IndSpec_recSem L SS M (MAP qv SS.toIndBase.lparams)
     (readEnv (IndSpec_nP SS) (shiftE (1 + IndSpec_nI SS + IndSpec_n SS + 1) 0 EE))
     (EE (1 + IndSpec_nI SS + IndSpec_n SS))
     (readEnv (IndSpec_n SS) (shiftE (1 + IndSpec_nI SS) 0 EE))
     (readEnv (IndSpec_nI SS) (shiftE 1 0 EE)) (EE 0)` >>
  `lamCtx L (IndSpec_M2 L SS M) pv (base L) (IndSpec_recCtx SS) (\EE. if IndSpec_qv SS qv then L.pt else RR EE) =
   lamCtx L (IndSpec_M3 L SS M) qv rho (IndSpec_recCtx SS) (\EE. if IndSpec_qv SS qv then L.pt else RR EE)` by
    (irule lamCtx_congr2 >> asm_simp_tac std_ss [] >> rpt strip_tac >>
     drule_all IndSpec_fits_recCtx_split >> strip_tac >> asm_simp_tac std_ss [Abbr`RR`, IndSpec_recF_read]) >>
  asm_simp_tac std_ss [] >>
  `!ps. LENGTH ps = IndSpec_nP SS ==>
    FitsVals L M (IndSpec_psi SS (MAP qv SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps ==>
    IndSpec_DomsBounded L SS M (MAP qv SS.toIndBase.lparams) ps` by metis_tac[IndSpec_domsBounded_of] >>
  `!ps m. LENGTH ps = IndSpec_nP SS ==>
     FitsVals L M (IndSpec_psi SS (MAP qv SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps ==>
     L.Mem m (interp L (IndSpec_M3 L SS M) qv (consList ps rho) (IndSpec_motiveTy SS)) ==>
     !iss t. L.Mem t (IndSpec_Fam L SS M (MAP qv SS.toIndBase.lparams) ps iss) ==>
       L.Mem (appList L m (REVERSE iss ++ [t])) (SetLib_typeU L (Level_eval qv (IndSpec_ell SS)))` by
    (rpt (gen_tac ORELSE disch_tac) >>
     `IndSpec_ContOk L SS M (MAP qv SS.toIndBase.lparams) ps` by simp[IndSpec_contOk_of_plain] >>
     `FitsVals L M (IndSpec_psi SS (MAP qv SS.toIndBase.lparams)) (envP L ps) SS.toIndBase.indices iss` by
       (mp_tac (rec_inst [`ls` |-> `MAP qv SS.toIndBase.lparams`] IndSpec_idx_fits_of_mem_Fam) >>
        simp[] >> impl_tac
        >- (rpt strip_tac >> `MEM c SS.toIndBase.ctors` by metis_tac[oEL_EQ_EL, MEM_EL] >> metis_tac[]) >>
        disch_then (qspecl_then [`iss`,`t`] mp_tac) >> simp[]) >>
     mp_tac (rec_inst [`phi` |-> `qv`, `phi'` |-> `qv`, `M'` |-> `IndSpec_M3 L SS M`,
                      `FF` |-> `IndSpec_Fam L SS M`] IndSpec_Reader_motiveOk_of_mem) >>
     simp[] >> disch_then (qspec_then `iss` mp_tac) >> simp[] >> disch_then (qspec_then `t` mp_tac) >> simp[]) >>
  irule lamCtx_mem_piCtx_if >> asm_simp_tac std_ss [] >>
  rpt conj_tac >> rpt (gen_tac ORELSE disch_tac) >>
  drule_all IndSpec_fits_recCtx_split >> strip_tac >>
  `FitsVals L (IndSpec_M3 L SS M) qv rho (IndSpec_recCtx SS) (t::(isv ++ mins ++ [m] ++ ps))`
    by fs[] >>
  mp_tac (rec_inst [`phi` |-> `qv`, `phi'` |-> `qv`, `M'` |-> `IndSpec_M3 L SS M`,
                    `FF` |-> `IndSpec_Fam L SS M`] IndSpec_Reader_fits_recCtx_iff) >>
  asm_simp_tac std_ss [] >> disch_then strip_assume_tac >>
  asm_simp_tac std_ss [Abbr`RR`, IndSpec_recF_read, IndSpec_read_recBody] >>
  `!i u. L.Mem u (IndSpec_Fam L SS M (MAP qv SS.toIndBase.lparams) ps i) ==>
     SetLib_IsTy L (appList L m (REVERSE i ++ [u]))` by metis_tac[SetLib_IsTy_of_mem_typeU]
  >~ [`SetLib_IsTy L _`] >- metis_tac[] >>
  `!j c. oEL j SS.toIndBase.ctors = SOME c ==> IndSpec_MinorOk L SS M (MAP qv SS.toIndBase.lparams) ps m mins j c` by
    (simp[IndSpec_MinorOk_def] >> rpt (gen_tac ORELSE disch_tac) >>
     mp_tac (rec_inst [] IndSpec_minorOk_of_fits) >>
     asm_rewrite_tac[] >> disch_then (qspecl_then [`qv`,`rho`,`ps`] mp_tac) >>
     simp[] >> disch_then (qspec_then `m` mp_tac) >> simp[] >>
     disch_then (qspec_then `mins` mp_tac) >> simp[] >>
     disch_then (qspecl_then [`j`,`c`] mp_tac) >> simp[] >>
     disch_then (qspec_then `fs` mp_tac) >> simp[] >>
     disch_then (qspec_then `ihs` mp_tac) >> simp[]) >>
  `IndSpec_DomsBounded L SS M (MAP qv SS.toIndBase.lparams) ps` by metis_tac[]
  >~ [`L.Mem (IndSpec_recSem L SS M _ _ _ _ _ _) _`]
  >- (`IndSpec_Uniq L SS M (MAP qv SS.toIndBase.lparams)` by
        (simp[IndSpec_Uniq_def] >> strip_tac >>
         `SS.toIndBase.large` by metis_tac[IndSpec_large_of_q_false] >>
         `IndSpec_Uniq L SS M (MAP qv SS.toIndBase.lparams)` by metis_tac[IndSpec_uniq_of] >>
         pop_assum (mp_tac o REWRITE_RULE [IndSpec_Uniq_def]) >> metis_tac[]) >>
      mp_tac (rec_inst [`ls` |-> `MAP qv SS.toIndBase.lparams`] IndSpec_recSem_mem) >>
      simp[] >> disch_then (qspecl_then [`m`,`mins`] mp_tac) >> simp[] >> metis_tac[])
  >- (`Level_eval qv (IndSpec_ell SS) = 0` by fs[IndSpec_q_holds] >>
      `L.Mem (appList L m (REVERSE isv ++ [t])) (L.univv 0)` by
        metis_tac[SetLib_mem_typeU_zero] >>
      `?v. L.Mem v (appList L m (REVERSE isv ++ [t]))` by
        (mp_tac (rec_inst [`ls` |-> `MAP qv SS.toIndBase.lparams`] IndSpec_motive_inhabited) >>
         simp[] >> disch_then (qspecl_then [`m`,`mins`] mp_tac) >> simp[] >> metis_tac[]) >>
      metis_tac[SetLib_eq_pt_of_mem_univ_zero])
QED

(* Lean: Fragment.IndSpec.type_ok_rec  InstallInd.lean:1131 *)
Theorem IndSpec_type_ok_rec:
  IndLib (L : 'V lib) /\ LevelOracle lo ==> SS.nest = NONE ==> Env_Scoped env ==>
  EnvModel L env M ==> IndSpec_Ok lo SS env ==>
  !phi rho ls. LENGTH ls = LENGTH (IndSpec_recInfo SS).lparams ==>
  WellDenoted L (IndSpec_M3 L SS M) phi rho (Expr_instL (IndSpec_recInfo SS).lparams ls (IndSpec_recInfo SS).type) /\
  SetLib_IsTy L (interp L (IndSpec_M3 L SS M) phi rho (Expr_instL (IndSpec_recInfo SS).lparams ls (IndSpec_recInfo SS).type)) /\
  L.Mem (IndSpec_M3 L SS M SS.toIndBase.recName (MAP (Level_eval phi) ls)) (interp L (IndSpec_M3 L SS M) phi rho (Expr_instL (IndSpec_recInfo SS).lparams ls (IndSpec_recInfo SS).type))
Proof
  rpt (gen_tac ORELSE (disch_then strip_assume_tac)) >>
  `SetLib L` by fs[IndLib_def, UnivLib_def] >>
  fs[IndSpec_recInfo_def] >>
  `IndSpec_M3 L SS M SS.toIndBase.recName (MAP (Level_eval phi) ls) =
      IndSpec_recSet L SS M (MAP (Level_eval phi) ls)` by simp[IndSpec_M3_def] >>
  simp[WellDenoted_instL, interp_instL] >>
  rpt conj_tac
  >- (irule IndSpec_wd_recType >> metis_tac[]) 
  >- (simp[IndSpec_recType_eq] >> irule IsTy_interp_mkPis >> simp[IndSpec_recCtx_def])
  >- (irule IndSpec_recSet_mem >> metis_tac[])

QED
