Theory Frag_InstallIota_4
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
  Frag_InstallInd_1 Frag_InstallInd_2 Frag_InstallInd_3 Frag_InstallInd_4 Frag_InstallInd_5 Frag_InstallInd_6
  Frag_InstallIota_1 Frag_InstallIota_2 Frag_InstallIota_3

(* Lean: Fragment.IndSpec.ihVal_ok  InstallIota.lean:508 *)
Theorem IndSpec_ihVal_ok:
  !(L : 'V lib) lo env SS.
    IndLib L /\ LevelOracle lo ==>
    SS.nest = NONE ==> Env_Scoped env ==>
    !M. EnvModel L env M ==> IndSpec_Ok lo SS env ==>
    !phi rho us. LENGTH us = LENGTH (IndSpec_recLparams SS) ==>
    !c. MEM c SS.toIndBase.ctors ==> !kf. MEM kf (CtorSpec_recFields c) ==>
    !fs mins m' ps. LENGTH fs = LENGTH c.fields ==> LENGTH mins = IndSpec_n SS ==> LENGTH ps = IndSpec_nP SS ==>
    FitsVals L M (IndSpec_psi SS (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams)) (base L)
      SS.toIndBase.params ps ==>
    L.Mem m' (interp L (IndSpec_M3 L SS M) (Level_substVal phi (IndSpec_recLparams SS) us) (consList ps rho) (IndSpec_motiveTy SS)) ==>
    FitsVals L (IndSpec_M3 L SS M) (Level_substVal phi (IndSpec_recLparams SS) us) (cons m' (consList ps rho))
      (IndSpec_minorsCtx SS) mins ==>
    IndSpec_FitsFields L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) (IndSpec_Fam L SS M
      (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) ps) ps c.fields fs ==>
    WellDenoted L (IndSpec_M3 L SS M) (Level_substVal phi (IndSpec_recLparams SS) us) (consList fs (consList (mins ++ [m'])
      (consList ps rho))) (IndSpec_ihVal SS (LENGTH c.fields) (FST kf) (SND kf)) /\
    IndSpec_IhTyped L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) ps m' fs kf (interp L
      (IndSpec_M3 L SS M) (Level_substVal phi (IndSpec_recLparams SS) us) (consList fs (consList (mins ++ [m']) (consList ps
      rho))) (IndSpec_ihVal SS (LENGTH c.fields) (FST kf) (SND kf))) /\
    (~IndSpec_qv SS (Level_substVal phi (IndSpec_recLparams SS) us) ==> interp L (IndSpec_M3 L SS M) (Level_substVal phi
      (IndSpec_recLparams SS) us) (consList fs (consList (mins ++ [m']) (consList ps rho))) (IndSpec_ihVal SS (LENGTH
      c.fields) (FST kf) (SND kf)) =
      IndSpec_ihSem L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) ps m' mins fs kf)
Proof
  rpt (gen_tac ORELSE disch_tac)
  >> qpat_x_assum ‘IndLib L /\ _’ strip_assume_tac
  >> ‘SetLib L’ by fs[IndLib_def, UnivLib_def]
  >> ‘IndLib L /\ LevelOracle lo’ by simp[]
  >> ‘IndSpec_Scoped SS env’ by metis_tac[IndSpec_Ok_scoped]
  >> qabbrev_tac ‘phir = Level_substVal phi (IndSpec_recLparams SS) us’
  >> qabbrev_tac ‘M3 = IndSpec_M3 L SS M’
  >> ‘IndSpec_Reader L SS env M phir (IndSpec_Fam L SS M) M3 phir’ by
    (mp_tac (IndSpec_reader3 |> UNDISCH |> UNDISCH |> UNDISCH
                             |> Q.SPECL [‘M’,‘phir’] |> DISCH_ALL)
     >> simp[IndSpec_Reader2_def, Abbr‘M3’])
  >> PairCases_on ‘kf’ >> rename1 ‘MEM (k,f) (CtorSpec_recFields c)’
  >> drule mem_recFields >> simp[] >> strip_tac
  >> ‘k <= LENGTH c.fields’ by decide_tac
  >> ‘LENGTH c.fields - ((LENGTH c.fields - (k + 1)) + 1) = k’ by decide_tac
  >> ‘IndSpec_fieldScoped SS env k f’ by
    (fs[IndSpec_Scoped_def] >> metis_tac[])
  >> ‘LENGTH (mins ++ [m']) = IndSpec_n SS + 1’ by simp[]
  >> ‘LENGTH (IndSpec_earlier fs k) = k’ by
    (simp[IndSpec_earlier_def, LENGTH_DROP] >> decide_tac)
  >> ‘DROP (LENGTH c.fields - k) fs = IndSpec_earlier fs k’ by
    simp[IndSpec_earlier_def]

  >> Cases_on ‘f’
  >| [fs[Field_isRec_def], ALL_TAC,
      qpat_x_assum ‘IndSpec_fieldScoped _ _ _ Field_container’ mp_tac >> simp[IndSpec_fieldScoped_def]]
  >> rename1 ‘oEL _ c.fields = SOME (Field_reflexive tele es)’
  >> fs[IndSpec_fieldScoped_def]
  >> qabbrev_tac ‘ls = MAP phir SS.toIndBase.lparams’
  >> qabbrev_tac ‘rhoF = consList fs (consList (mins ++ [m']) (consList ps rho))’
  >> qabbrev_tac ‘rhoE = consList (IndSpec_earlier fs k) (consList ps rho)’
  >> qabbrev_tac ‘rhoB = consList (IndSpec_earlier fs k) (envP L ps)’
  >> qabbrev_tac ‘Gamma = Expr_liftCtx (\t TT. Expr_atCtx (LENGTH c.fields) k 0 (IndSpec_n SS + 1) t TT) tele’
  >> ‘CtxAgree L M3 M phir (IndSpec_psi SS ls) rhoE rhoB tele’ by
    (simp[Abbr‘ls’, Abbr‘rhoE’, Abbr‘rhoB’] >> irule IndSpec_Reader_agree_tele
     >> simp[] >> qexistsl_tac [‘IndSpec_Fam L SS M’,‘env’]
     >> fs[AC ADD_ASSOC ADD_COMM])
  >> ‘!ys. FitsVals L M3 phir rhoF Gamma ys <=> FitsVals L M (IndSpec_psi SS ls) rhoB tele ys’ by
    (gen_tac
     >> qspecl_then [‘M3’,‘phir’,‘LENGTH c.fields’,‘k’,‘0’,‘IndSpec_n SS + 1’,‘[]’,‘fs’,‘mins ++ [m']’,‘ps’,‘rho’,‘tele’,‘ys’]
          mp_tac (MATCH_MP FitsVals_liftCtx_atCtx (ASSUME “SetLib (L:'V lib)”))
     >> simp[consList_nil, Abbr‘Gamma’, Abbr‘rhoF’]
     >> disch_then (fn th => ONCE_REWRITE_TAC[th])
     >> qpat_assum ‘Abbrev (rhoE = _)’ (fn th => simp[GSYM (REWRITE_RULE[markerTheory.Abbrev_def] th)])
     >> irule FitsVals_congr2 >> metis_tac[])
  >> ‘WellDenoted L M3 phir rhoE (IndSpec_fieldDom SS k (Field_reflexive tele es))’ by
    (simp[Abbr‘rhoE’, Abbr‘M3’] >> irule IndSpec_wd_fieldDom >> fs[] >> metis_tac[])
  >> qpat_x_assum ‘WellDenoted L M3 phir rhoE (IndSpec_fieldDom _ _ _)’ mp_tac
  >> simp[IndSpec_fieldDom_def, WellDenoted_mkPis] >> strip_tac
  >> ‘L.Mem (IndSpec_fieldVal L fs k) (IndSpec_fieldSet L SS M ls (IndSpec_Fam L SS M ls ps) ps (IndSpec_earlier fs k) (Field_reflexive tele es))’ by
    (simp[Abbr‘ls’] >> irule IndSpec_FitsFields_get >> fs[] >> metis_tac[])
  >> fs[IndSpec_fieldSet_def]
  >> ‘WellDenoted L M3 phir rho (IndSpec_ctorType SS c)’ by
    (simp[Abbr‘M3’] >> metis_tac[IndSpec_wd_ctorType])
  >> ‘SetLib_IsTy L (interp L M3 phir rho (IndSpec_ctorType SS c))’ by
    (simp[Abbr‘M3’] >> metis_tac[IndSpec_ty_ctorType])
  >> ‘IndSpec_NestFit L SS M phir’ by metis_tac[IndSpec_NestFit_of_plain]
  >> ‘IndSpec_IdxFitAt L SS M phir ps (IndSpec_earlier fs k) (Field_reflexive tele es)’ by
    (let
       fun un 0 th = th | un n th = un (n-1) (UNDISCH th)
       val th = Q.INST [‘phi’ |-> ‘phir’, ‘phi'’ |-> ‘phir’, ‘M'’ |-> ‘M3’, ‘FF’ |-> ‘IndSpec_Fam L SS M’]
                       (INST_TYPE [alpha |-> Type.mk_vartype "'V"] IndSpec_Reader_idxFit_of_wd)
         |> un 9 |> CONJUNCT2 |> Q.SPEC ‘fs’ |> UNDISCH
         |> CONJUNCT2 |> CONJUNCT1 |> Q.SPECL [‘k’,‘Field_reflexive tele es’] |> DISCH_ALL
     in mp_tac th end
     >> simp[])
  >> fs[IndSpec_IdxFitAt_def]
  >> qabbrev_tac ‘last = Expr_mkAppN (Expr_bvar (LENGTH tele + LENGTH c.fields - (k + 1))) (Expr_varsAt 0 (LENGTH tele))’
  >> qabbrev_tac ‘call = Expr_mkAppN (Expr_const SS.toIndBase.recName (IndSpec_recLvls SS))
       (Expr_varsAt (LENGTH tele + LENGTH c.fields + IndSpec_n SS + 1) (IndSpec_nP SS) ++
        [Expr_bvar (LENGTH tele + LENGTH c.fields + IndSpec_n SS)] ++
        Expr_varsAt (LENGTH tele + LENGTH c.fields) (IndSpec_n SS) ++
        MAP (Expr_atCtx (LENGTH c.fields) k 0 (IndSpec_n SS + 1) (LENGTH tele)) es ++ [last])’
  >> qabbrev_tac ‘idx = \ys. IndSpec_idxVals L SS M ls (consList ys rhoB) es’
  >> qabbrev_tac ‘target = \ys. appList L (IndSpec_fieldVal L fs k) (REVERSE ys)’
  >> ‘rhoF (LENGTH c.fields - (k + 1)) = IndSpec_fieldVal L fs k’ by
    (‘LENGTH c.fields - 1 - k < LENGTH fs’ by decide_tac
     >> simp[Abbr‘rhoF’, IndSpec_fieldVal_def, consList_lt, List_getD_def, oEL_THM, Option_getD_def])
  >> ‘!ys. FitsVals L M (IndSpec_psi SS ls) rhoB tele ys ==>
      WellDenoted L M3 phir (consList ys rhoF) call /\
      L.Mem (interp L M3 phir (consList ys rhoF) call) (appList L m' (REVERSE (idx ys) ++ [target ys])) /\
      SetLib_IsTy L (appList L m' (REVERSE (idx ys) ++ [target ys])) /\
      (~IndSpec_qv SS phir ==> interp L M3 phir (consList ys rhoF) call =
        IndSpec_recSem L SS M ls ps m' mins (idx ys) (target ys))’ by

    (gen_tac >> disch_tac
     >> ‘LENGTH ys = LENGTH tele’ by metis_tac[FitsVals_length]
     >> ‘FitsVals L M3 phir rhoE tele ys’ by metis_tac[FitsVals_congr2]
     >> ‘FitsVals L M (IndSpec_psi SS ls) (envP L ps) SS.toIndBase.indices (idx ys)’ by
       (qpat_assum ‘!ys. FitsVals _ _ _ _ tele ys ==> FitsVals _ _ _ _ SS.toIndBase.indices _’
          (qspec_then ‘ys’ mp_tac)
        >> fs[Abbr‘idx’, Abbr‘rhoB’, Abbr‘ls’])
     >> ‘L.Mem (target ys) (IndSpec_Fam L SS M ls ps (idx ys))’ by
       (qpat_assum ‘SetLib L’ (fn sl =>
          qpat_assum ‘L.Mem (IndSpec_fieldVal L fs k) (piCtx _ _ _ _ _ _)’ (fn hm =>
             qspec_then ‘ys’ mp_tac (MATCH_MP (MATCH_MP appList_mem_of_piCtx sl) hm)))
        >> fs[Abbr‘target’, Abbr‘idx’, Abbr‘rhoB’, Abbr‘ls’]
        >> metis_tac[REWRITE_RULE [SetLib_Sub_def] IndSpec_reflBody_sub])
     >> ‘CtxTy L M (IndSpec_psi SS ls) rhoB tele’ by metis_tac[CtxAgree_ty, CtxWD_ty]
     >> ‘SpineOk L (IndSpec_fieldVal L fs k) (REVERSE ys)’ by
       (qpat_assum ‘IndLib L’ (fn il =>
          qpat_assum ‘L.Mem (IndSpec_fieldVal L fs k) (piCtx _ _ _ _ _ _)’ (fn hm =>
            mp_tac (Q.INST [‘vs’ |-> ‘ys’] (MATCH_MP (MATCH_MP spineOk_of_piCtx il) hm))))
        >> fs[Abbr‘rhoB’, Abbr‘ls’])
     >> ‘interp L M3 phir (consList ys rhoF) (Expr_bvar (LENGTH tele + LENGTH c.fields - (k + 1))) = IndSpec_fieldVal L fs k’ by
       (‘LENGTH tele + LENGTH c.fields - (k + 1) = (LENGTH c.fields - (k + 1)) + LENGTH ys’ by decide_tac
        >> pop_assum (fn eq => ONCE_REWRITE_TAC[eq])
        >> qpat_assum ‘SetLib L’ (fn sl => REWRITE_TAC[MATCH_MP interp_bvar sl, consList_ge])
        >> first_assum ACCEPT_TAC)
     >> ‘MAP (interp L M3 phir (consList ys rhoF)) (Expr_varsAt 0 (LENGTH tele)) = REVERSE ys’ by
       (simp[interp_varsAt, shiftE_zero_zero] >> metis_tac[readEnv_consList])
     >> ‘interp L M3 phir (consList ys rhoF) last = target ys’ by
       simp[Abbr‘last’, Abbr‘target’, interp_mkAppN_appList]
     >> ‘WellDenoted L M3 phir (consList ys rhoF) last’ by
       (simp[Abbr‘last’] >> irule WellDenoted_mkAppN_of_spineOk
        >> simp[WellDenoted_bvar] >> metis_tac[Expr_wd_of_mem_varsAt])
     >> ‘!e. MEM e es ==> WellDenoted L M3 phir (consList ys rhoE) e’ by
       (rpt strip_tac
        >> ‘WellDenoted L M3 phir (consList ys rhoE) (IndSpec_famAt SS (k + LENGTH tele) es)’ by metis_tac[]
        >> fs[IndSpec_famAt_def] >> metis_tac[WellDenoted_mkAppN, MEM_APPEND])
     >> ‘SetLib_IsTy L (appList L m' (REVERSE (idx ys) ++ [target ys]))’ by
       (irule SetLib_IsTy_of_mem_typeU >> simp[] >> qexists_tac ‘Level_eval phir (IndSpec_ell SS)’
        >> let
             fun un 0 th = th | un n th = un (n-1) (UNDISCH th)
             val th = Q.INST [‘phi’ |-> ‘phir’, ‘phi'’ |-> ‘phir’, ‘M'’ |-> ‘M3’,
                             ‘m’ |-> ‘m'’, ‘FF’ |-> ‘IndSpec_Fam L SS M’]
                (INST_TYPE [alpha |-> Type.mk_vartype "'V"] IndSpec_Reader_motiveOk_of_mem)
               |> un 6 |> Q.SPEC ‘idx (ys:'V list)’ |> UNDISCH |> Q.SPEC ‘target (ys:'V list)’ |> DISCH_ALL
           in mp_tac th end
        >> fs[Abbr‘ls’])
     >> let
          fun un 0 th = th | un n th = un (n-1) (UNDISCH th)
          val th = Q.SPECL [‘L’,‘lo’,‘env’,‘SS’] IndSpec_recCall_ok
            |> un 3 |> Q.SPEC ‘M’ |> un 2
            |> Q.SPECL [‘phi’,‘rho’,‘us’] |> un 1
            |> Q.SPECL [‘c’,‘k’,‘LENGTH (tele:Expr list)’] |> un 1
            |> Q.SPEC ‘es’ |> un 1
            |> Q.SPECL [‘ys’,‘fs’,‘mins’,‘m'’,‘ps’] |> un 7
            |> Q.SPECL [‘last’,‘target (ys:'V list)’] |> un 5 |> DISCH_ALL
        in mp_tac th end
     >> gvs[Abbr‘call’, Abbr‘idx’, Abbr‘target’, Abbr‘rhoB’, Abbr‘rhoE’, Abbr‘rhoF’, Abbr‘ls’, Abbr‘M3’, Abbr‘phir’] >> simp[] >> metis_tac[])
  >> ‘CtxWD L M3 phir rhoF Gamma’ by
    (mp_tac (Q.SPECL [‘L’,‘M3’,‘phir’,‘LENGTH c.fields’,‘k’,‘0’,‘IndSpec_n SS + 1’,‘[]’,‘fs’,‘mins ++ [m']’,‘ps’,‘rho’]
       CtxWD_liftCtx_atCtx)
     >> simp[consList_nil, Abbr‘Gamma’, Abbr‘rhoF’, Abbr‘rhoE’])
  >> ‘!GG. lamCtx L M3 phir rhoF Gamma GG =
            lamCtx L M (IndSpec_psi SS ls) rhoB tele (\r. GG (consList (readEnv (LENGTH tele) r) rhoF))’ by
    (let
       val th = Q.INST [‘phi’ |-> ‘phir’, ‘phi'’ |-> ‘phir’, ‘M'’ |-> ‘M3’, ‘FF’ |-> ‘IndSpec_Fam L SS M’]
                 (INST_TYPE [alpha |-> Type.mk_vartype "'V"] IndSpec_Reader_lamCtx_liftCtx_atCtx)
         |> UNDISCH |> UNDISCH
         |> Q.SPECL [‘LENGTH c.fields’,‘k’,‘0’,‘IndSpec_n SS + 1’,‘[]’,‘fs’,‘mins ++ [m']’,‘ps’,‘rho’]
         |> UNDISCH |> UNDISCH |> UNDISCH |> UNDISCH |> UNDISCH |> Q.SPEC ‘tele’
         |> DISCH_ALL
     in mp_tac th end
     >> fs[consList_nil, Abbr‘Gamma’, Abbr‘rhoF’, Abbr‘rhoB’, Abbr‘ls’, AC ADD_ASSOC ADD_COMM])
  >> ‘IndSpec_ihVal SS (LENGTH c.fields) k (Field_reflexive tele es) = Expr_mkLams Gamma call’ by
    simp[IndSpec_ihVal_def, Abbr‘Gamma’, Abbr‘call’, Abbr‘last’]
  >> simp[IndSpec_IhTyped_def, IndSpec_ihSem_def]
  >> qpat_assum ‘Abbrev (rhoB = _)’ (fn th => simp[GSYM (REWRITE_RULE[markerTheory.Abbrev_def] th)])
  >> conj_tac
  >- (irule WellDenoted_mkLams >> simp[] >> metis_tac[])
  >> simp[interp_mkLams]
  >> conj_tac
  >- (irule lamCtx_mem_piCtx >> simp[] >> rpt strip_tac
      >> rename1 ‘FitsVals L M (IndSpec_psi SS ls) rhoB tele vs’
      >> ‘LENGTH vs = LENGTH tele’ by metis_tac[FitsVals_length]
      >> qpat_assum ‘!ys. FitsVals L M (IndSpec_psi SS ls) rhoB tele ys ==> WellDenoted _ _ _ _ _ /\ _’
            (qspec_then ‘vs’ mp_tac)
      >> (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac
      >> fs[readEnv_consList, Abbr‘idx’, Abbr‘target’])
  >> disch_tac >> irule lamCtx_congr >> simp[] >> rpt strip_tac
  >> rename1 ‘FitsVals L M (IndSpec_psi SS ls) rhoB tele vs’
  >> ‘LENGTH vs = LENGTH tele’ by metis_tac[FitsVals_length]
  >> qpat_assum ‘!ys. FitsVals L M (IndSpec_psi SS ls) rhoB tele ys ==> WellDenoted _ _ _ _ _ /\ _’
       (qspec_then ‘vs’ mp_tac)
  >> (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac
      >> fs[readEnv_consList, Abbr‘idx’, Abbr‘target’]
QED
