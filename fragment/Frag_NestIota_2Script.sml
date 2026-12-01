Theory Frag_NestIota_2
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
  Frag_InstallNest_8 Frag_NestIota_1

fun nest_flatten th =
  if boolSyntax.is_forall (concl th) then nest_flatten (SPEC_ALL th)
  else if boolSyntax.is_imp (concl th) then nest_flatten (UNDISCH th)
  else DISCH_ALL th

Theorem NestIota_IndLib_SetLib[local]:
  IndLib L ==> SetLib L
Proof
  simp[IndLib_def, UnivLib_def]
QED

(* Lean: Fragment.IndSpec.Reader.classCtorApp_read  NestIota.lean:298 *)
Theorem IndSpec_Reader_classCtorApp_read:
  IndLib (L : 'V lib) ==>
  !env SS N M phi M' phi'. IndSpec_Scoped SS env ==>
  IndSpec_Reader L SS env M phi (IndSpec_Fam L SS M) M' phi' ==>
  (SS.nest = SOME N) ==>
  !c. IS_SOME (Env_findQ env c.name) ==>
  !oo nIh ihsE fs os ps rho. (LENGTH ihsE = nIh) ==>
  (LENGTH fs = LENGTH (IndSpec_classCtor SS N c).fields) ==> (LENGTH os = oo) ==> (LENGTH ps = IndSpec_nP SS)
    ==> FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps ==>
    FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (envP L ps) SS.toIndBase.indices
    (IndSpec_memberIdx L SS M (MAP phi SS.toIndBase.lparams) N ps) ==> (interp L M' phi' (consList ihsE
    (consList fs (consList os (consList ps rho)))) (Expr_mkAppN (Expr_const c.name N.lsK) (IndSpec_classArgs
    SS N ((nIh + LENGTH (IndSpec_classCtor SS N c).fields) + oo) ++ Expr_varsAt nIh (LENGTH (IndSpec_classCtor
    SS N c).fields))) = appList L (M c.name (IndSpec_lsK SS (MAP phi SS.toIndBase.lparams) N))
    (IndSpec_classArgsV L SS M (MAP phi SS.toIndBase.lparams) N ps (IndSpec_Fam L SS M (MAP phi
    SS.toIndBase.lparams) ps (IndSpec_memberIdx L SS M (MAP phi SS.toIndBase.lparams) N ps)) ++ REVERSE fs))
Proof
  rpt strip_tac
  >> `SetLib L` by metis_tac[NestIota_IndLib_SetLib]
  >> `MAP (Level_eval phi') N.lsK = IndSpec_lsK SS (MAP phi SS.toIndBase.lparams) N`
       by metis_tac[IndSpec_Reader_lsK_eq]
  >> `!ls. M' c.name ls = M c.name ls`
       by fs[IndSpec_Reader_def, AgreeOn_def]
  >> simp[interp_mkAppN_appList, interp_const, MAP_APPEND, interp_varsAt,
          shiftE_consList', readEnv_consList]
  >> `LENGTH (ihsE ++ fs ++ os) = nIh + LENGTH (IndSpec_classCtor SS N c).fields + oo`
       by simp[]
  >> `MAP (interp L M' phi' (consList (ihsE ++ fs ++ os) (consList ps rho)))
           (IndSpec_classArgs SS N (nIh + LENGTH (IndSpec_classCtor SS N c).fields + oo)) =
       IndSpec_classArgsV L SS M (MAP phi SS.toIndBase.lparams) N ps
         (IndSpec_Fam L SS M (MAP phi SS.toIndBase.lparams) ps
           (IndSpec_memberIdx L SS M (MAP phi SS.toIndBase.lparams) N ps))`
       by metis_tac[IndSpec_Reader_classArgs_read]
  >> fs[consList_append]
QED

(* Lean: Fragment.IndSpec.Reader.agree_fieldCtxAt'  NestIota.lean:327 *)
Theorem IndSpec_Reader_agree_fieldCtxAt':
  IndLib (L : 'V lib) ==>
  !env SS M phi. IndSpec_Scoped SS env ==>
  !M1 M2 phi1 phi2. IndSpec_Reader L SS env M phi (IndSpec_Fam L SS M) M1 phi1 ==>
  IndSpec_Reader L SS env M phi (IndSpec_Fam L SS M) M2 phi2 ==>
  !c. (!i f. (oEL i c.fields = SOME f) ==> IndSpec_fieldScoped SS env ((LENGTH c.fields - 1) - i) f) ==>
  !oo os1 os2 ps rho1 rho2. (LENGTH os1 = oo) ==> (LENGTH os2 = oo) ==> (LENGTH ps = IndSpec_nP SS) ==>
    FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps ==> CtxWD L
    M2 phi2 (consList ps rho2) (IndSpec_fieldCtx SS c.fields) ==> IndSpec_NestFit L SS M phi ==> CtxAgree L M1
    M2 phi1 phi2 (consList os1 (consList ps rho1)) (consList os2 (consList ps rho2)) (IndSpec_fieldCtxAt SS c
    oo)
Proof
  rpt strip_tac
  >> `SetLib L` by metis_tac[NestIota_IndLib_SetLib]
  >> `CtxAgree L M1 M2 phi1 phi2 (consList ps rho1) (consList ps rho2)
               (IndSpec_fieldCtx SS c.fields)` by
       (irule IndSpec_Reader_agree_fieldCtx >> simp[] >> qexistsl_tac [`IndSpec_Fam L SS M`, `M`, `env`, `phi`] >> fs[])
  >> simp[CtxAgree_def, IndSpec_fieldCtxAt_def, Expr_liftCtx_getElemQ, IndSpec_length_fieldCtx]
  >> gen_tac >> Cases_on `oEL i (IndSpec_fieldCtx SS c.fields)` >> simp[]
  >> rpt strip_tac
  >> `LENGTH vs = LENGTH c.fields - (i + 1)` by
       (drule_all FitsVals_length >> simp[Expr_liftCtx_drop, Expr_length_liftCtx,
         IndSpec_length_fieldCtx, LENGTH_DROP] >> decide_tac)
  >> `FitsVals L M1 phi1 (consList ps rho1) (DROP (i + 1) (IndSpec_fieldCtx SS c.fields)) vs` by
       (qpat_x_assum `FitsVals L M1 phi1 _ _ vs` mp_tac
        >> simp[Expr_liftCtx_drop, FitsVals_liftCtx_liftN])
  >> qpat_x_assum `CtxAgree L M1 M2 phi1 phi2 _ _ _`
       (fn th => mp_tac (Q.SPEC `vs` (UNDISCH
          (Q.SPECL [`i`, `x`] (REWRITE_RULE[CtxAgree_def] th)))))
  >> qpat_x_assum `LENGTH vs = _` (fn th => PURE_REWRITE_TAC[GSYM th])
  >> simp[interp_liftCtx_liftN_entry]
QED

Theorem NestIota_CtxAgree_single[local]:
  SetLib L ==> interp L M1 phi1 rho1 AA = interp L M2 phi2 rho2 AA ==>
  CtxAgree L M1 M2 phi1 phi2 rho1 rho2 [AA]
Proof
  rw[CtxAgree_def] >> Cases_on `i` >> gvs[oEL_THM]
  >> drule_all FitsVals_length >> simp[consList_def]
QED

(* Lean: Fragment.IndSpec.Reader.agree_ihCtxAux'  NestIota.lean:353 *)
Theorem IndSpec_Reader_agree_ihCtxAux':
  IndLib (L : 'V lib) ==>
  !env SS M phi M1 M2 phi1 phi2. IndSpec_Reader L SS env M phi (IndSpec_Fam L SS M) M1 phi1 ==>
  IndSpec_Reader L SS env M phi (IndSpec_Fam L SS M) M2 phi2 ==>
  IndSpec_RecAgree phi1 phi2 SS ==>
  !c. (!i f. (oEL i c.fields = SOME f) ==> IndSpec_fieldScoped SS env ((LENGTH c.fields - 1) - i) f) ==>
  !oo fs os ps rho1 rho2. (LENGTH fs = LENGTH c.fields) ==>
  (LENGTH os = oo) ==> (0 < oo) ==> ((?i. oEL i c.fields = SOME Field_container) ==> (2 <= oo)) ==> (LENGTH ps
    = IndSpec_nP SS) ==> !LL. (!kf. MEM kf LL ==> MEM kf (CtorSpec_recFields c)) ==> !l ihsE. (LENGTH ihsE =
    l) ==> CtxAgree L M1 M2 phi1 phi2 (consList ihsE (consList fs (consList os (consList ps rho1)))) (consList
    ihsE (consList fs (consList os (consList ps rho2)))) (IndSpec_ihCtxAux (LENGTH c.fields) oo LL l)
Proof
  disch_tac >> rpt gen_tac >> ntac 3 disch_tac
  >> gen_tac >> disch_tac >> rpt gen_tac >> ntac 5 disch_tac
  >> `SetLib L` by metis_tac[NestIota_IndLib_SetLib]
  >> Induct_on `LL` >> simp[IndSpec_ihCtxAux_def]
  >- simp[CtxAgree_def, oEL_THM]
  >> rpt strip_tac
  >> `MEM h (CtorSpec_recFields c)` by metis_tac[]
  >> `SND h = Field_container ==> 2 <= oo` by metis_tac[mem_recFields]
  >> irule CtxAgree_append >> simp[] >> conj_tac
  >- (gen_tac >> disch_tac
      >> `LENGTH ws = 1` by (drule_all FitsVals_length >> simp[])
      >> fs[LENGTH_EQ_NUM_compute] >> gvs[]
      >> qpat_x_assum `!xs. CtxAgree L M1 M2 phi1 phi2 _ _ _`
           (qspec_then `h'::ihsE` mp_tac)
      >> simp[consList_def, ADD1])
  >> irule NestIota_CtxAgree_single >> simp[]
  >> let
       fun read model level rho =
         Q.INST [`SS` |-> `SS`, `L` |-> `L`, `M` |-> `M`, `phi` |-> `phi`, `env` |-> `env`,
                 `M'` |-> model, `phi'` |-> level, `FF` |-> `IndSpec_Fam L SS M`,
                 `c` |-> `c`, `kf` |-> `h`, `l` |-> `LENGTH ihsE`, `oo` |-> `oo`,
                 `ihsE` |-> `ihsE`, `fs` |-> `fs`, `os` |-> `os`, `ps` |-> `ps`, `rho` |-> rho]
           (nest_flatten IndSpec_Reader_read_ihTy')
     in
       mp_tac (read `M1` `phi1` `rho1`) >> mp_tac (read `M2` `phi2` `rho2`) >> simp[]
     end
QED

Theorem NestIota_FitsVals_split[local]:
  SetLib L ==> FitsVals L M phi rho (Gamma ++ Delta) vs ==>
  ?ihs fs. vs = ihs ++ fs /\ LENGTH ihs = LENGTH Gamma /\
           FitsVals L M phi rho Delta fs
Proof
  strip_tac >> strip_tac
  >> `LENGTH vs = LENGTH Gamma + LENGTH Delta` by (drule_all FitsVals_length >> simp[])
  >> `LENGTH (TAKE (LENGTH Gamma) vs) = LENGTH Gamma` by simp[]
  >> qexistsl_tac [`TAKE (LENGTH Gamma) vs`, `DROP (LENGTH Gamma) vs`]
  >> simp[]
  >> `FitsVals L M phi rho (Gamma ++ Delta)
             (TAKE (LENGTH Gamma) vs ++ DROP (LENGTH Gamma) vs)` by simp[]
  >> metis_tac[FitsVals_append]
QED

Theorem NestIota_fieldCtxAt_length[local]:
  LENGTH (IndSpec_fieldCtxAt SS c oo) = LENGTH c.fields
Proof
  simp[IndSpec_fieldCtxAt_def, Expr_length_liftCtx, IndSpec_length_fieldCtx]
QED

Theorem NestIota_ihCtxAt_length[local]:
  LENGTH (IndSpec_ihCtxAt c oo) = LENGTH (CtorSpec_recFields c)
Proof
  simp[IndSpec_ihCtxAt_eq, IndSpec_length_ihCtxAux]
QED

Theorem NestIota_CtxAgree_minor[local]:
  IndLib (L : 'V lib) ==>
  IndSpec_Reader L SS env M phi (IndSpec_Fam L SS M) M1 phi1 ==>
  IndSpec_Reader L SS env M phi (IndSpec_Fam L SS M) M2 phi2 ==>
  IndSpec_RecAgree phi1 phi2 SS ==>
  (!i f. oEL i c.fields = SOME f ==> IndSpec_fieldScoped SS env (LENGTH c.fields - 1 - i) f) ==>
  LENGTH os = oo ==> 2 <= oo ==> LENGTH ps = IndSpec_nP SS ==>
  CtxAgree L M1 M2 phi1 phi2 (consList os (consList ps rho1)) (consList os (consList ps rho2))
    (IndSpec_fieldCtxAt SS c oo) ==>
  CtxAgree L M1 M2 phi1 phi2 (consList os (consList ps rho1)) (consList os (consList ps rho2))
    (IndSpec_ihCtxAt c oo ++ IndSpec_fieldCtxAt SS c oo)
Proof
  rpt strip_tac
  >> `SetLib L` by metis_tac[NestIota_IndLib_SetLib]
  >> `0 < oo` by decide_tac
  >> irule CtxAgree_append >> simp[]
  >> gen_tac >> disch_tac
  >> `LENGTH ws = LENGTH c.fields` by
       (drule_all FitsVals_length >> simp[NestIota_fieldCtxAt_length])
  >> simp[IndSpec_ihCtxAt_eq]
  >> mp_tac (Q.INST [`LL` |-> `CtorSpec_recFields c`, `l` |-> `0`, `ihsE` |-> `[]`,
       `L` |-> `L`, `SS` |-> `SS`, `env` |-> `env`, `M` |-> `M`, `phi` |-> `phi`,
       `M1` |-> `M1`, `M2` |-> `M2`, `phi1` |-> `phi1`, `phi2` |-> `phi2`,
       `c` |-> `c`, `oo` |-> `oo`, `os` |-> `os`, `fs` |-> `ws`, `ps` |-> `ps`,
       `rho1` |-> `rho1`, `rho2` |-> `rho2`] (nest_flatten IndSpec_Reader_agree_ihCtxAux'))
  >> simp[consList_def]
QED

(* Lean: Fragment.IndSpec.Reader₂.agree_minorTyN  NestIota.lean:397 *)
Theorem IndSpec_Reader2_agree_minorTyN:
  IndLib (L : 'V lib) ==>
  !env SS M phi. IndSpec_Scoped SS env ==>
  !M1 M2 phi1 phi2. IndSpec_Reader2 L env SS M phi M1 phi1 ==>
  IndSpec_Reader2 L env SS M phi M2 phi2 ==>
  IndSpec_RecAgree phi1 phi2 SS ==>
  (Env_findQ env SS.toIndBase.name = NONE) ==>
  !j c. (oEL j SS.toIndBase.ctors = SOME c) ==> !minsE m1 m ps rho1 rho2. (LENGTH minsE = j) ==> (LENGTH ps =
    IndSpec_nP SS) ==> FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (base L)
    SS.toIndBase.params ps ==> CtxWD L M2 phi2 (consList ps rho2) (IndSpec_fieldCtx SS c.fields) ==>
    IndSpec_NestFit L SS M phi ==> (interp L M1 phi1 (consList minsE (consList [m1; m] (consList ps rho1)))
    (IndSpec_minorTyN SS c j) = interp L M2 phi2 (consList minsE (consList [m1; m] (consList ps rho2)))
    (IndSpec_minorTyN SS c j))
Proof
  rpt strip_tac
  >> `SetLib L` by metis_tac[NestIota_IndLib_SetLib]
  >> `MEM c SS.toIndBase.ctors` by metis_tac[oEL_EQ_EL, EL_MEM]
  >> `!i f. oEL i c.fields = SOME f ==>
            IndSpec_fieldScoped SS env (LENGTH c.fields - 1 - i) f` by fs[IndSpec_Scoped_def]
  >> `IndSpec_Reader L SS env M phi (IndSpec_Fam L SS M) M1 phi1 /\
      IndSpec_Reader L SS env M phi (IndSpec_Fam L SS M) M2 phi2` by fs[IndSpec_Reader2_def]
  >> qabbrev_tac `os = minsE ++ [m1; m]`
  >> `LENGTH os = 2 + j` by simp[Abbr`os`, ADD_COMM]
  >> `CtxAgree L M1 M2 phi1 phi2 (consList os (consList ps rho1)) (consList os (consList ps rho2))
        (IndSpec_fieldCtxAt SS c (2 + j))` by metis_tac[IndSpec_Reader_agree_fieldCtxAt']
  >> `CtxAgree L M1 M2 phi1 phi2 (consList os (consList ps rho1)) (consList os (consList ps rho2))
        (IndSpec_ihCtxAt c (2 + j) ++ IndSpec_fieldCtxAt SS c (2 + j))` by
       (irule NestIota_CtxAgree_minor >> simp[] >> qexistsl_tac [`M`, `env`, `phi`] >> fs[])
  >> `!rho. consList minsE (consList [m1; m] (consList ps rho)) =
             consList os (consList ps rho)` by simp[Abbr`os`, consList_append]
  >> asm_simp_tac bool_ss [IndSpec_minorTyN_def, LET_THM, interp_mkPis]
  >> irule piCtx_congr2 >> asm_simp_tac bool_ss []
  >> gen_tac >> disch_tac
  >> drule_all NestIota_FitsVals_split >> strip_tac
  >> `LENGTH ihs = LENGTH (CtorSpec_recFields c)` by fs[NestIota_ihCtxAt_length]
  >> `LENGTH fs = LENGTH c.fields` by (drule_all FitsVals_length >> simp[NestIota_fieldCtxAt_length])
  >> `FitsVals L M2 phi2 (consList ps rho2) (IndSpec_fieldCtx SS c.fields) fs` by
       metis_tac[FitsVals_congr2, FitsVals_liftCtx_liftN, IndSpec_fieldCtxAt_def]
  >> `IndSpec_FitsFields L SS M (MAP phi SS.toIndBase.lparams)
         (IndSpec_Fam L SS M (MAP phi SS.toIndBase.lparams) ps) ps c.fields fs /\
       (!k f. oEL (LENGTH c.fields - 1 - k) c.fields = SOME f ==> k < LENGTH c.fields ==>
          IndSpec_IdxFitAt L SS M phi ps (IndSpec_earlier fs k) f)` by
       (mp_tac (Q.INST [`L` |-> `L`, `SS` |-> `SS`, `env` |-> `env`,
          `M` |-> `M`, `phi` |-> `phi`, `FF` |-> `IndSpec_Fam L SS M`,
          `M'` |-> `M2`, `phi'` |-> `phi2`, `fields` |-> `c.fields`, `ps` |-> `ps`,
          `rho` |-> `rho2`, `vs` |-> `fs`] (nest_flatten (INST_TYPE [Type.alpha |-> mk_vartype "'V"] IndSpec_Reader_fits_fieldCtx)))
        >> fs[] >> simp[])
  >> asm_simp_tac bool_ss [consList_append]
  >> `0 < 2 + j` by simp[]
  >> let
       fun read model level rho = Q.INST [`L` |-> `L`, `SS` |-> `SS`, `env` |-> `env`,
         `M` |-> `M`, `phi` |-> `phi`, `M'` |-> model, `phi'` |-> level,
         `c` |-> `c`, `j` |-> `j`, `nIh` |-> `LENGTH (CtorSpec_recFields c)`,
         `oo` |-> `2 + j`, `ihsE` |-> `ihs`, `fs` |-> `fs`, `os` |-> `os`, `ps` |-> `ps`,
         `rho` |-> rho] (nest_flatten (INST_TYPE [Type.alpha |-> mk_vartype "'V"] IndSpec_Reader2_read_concl))
     in
       mp_tac (read `M1` `phi1` `rho1`) >> mp_tac (read `M2` `phi2` `rho2`) >> fs[] >> simp[]
     end
QED

(* Lean: Fragment.IndSpec.Reader₂.agree_minorTyK  NestIota.lean:453 *)
Theorem IndSpec_Reader2_agree_minorTyK:
  IndLib (L : 'V lib) ==>
  !env SS N M phi. IndSpec_Scoped SS env ==>
  !M1 M2 phi1 phi2. IndSpec_Reader2 L env SS M phi M1 phi1 ==>
  IndSpec_Reader2 L env SS M phi M2 phi2 ==>
  IndSpec_RecAgree phi1 phi2 SS ==>
  (SS.nest = SOME N) ==>
  IndSpec_Scoped (NestInfo_KS N) env ==>
  !j c. (oEL j N.K.ctors = SOME c) ==> IS_SOME (Env_findQ env c.name) ==> !minsE mins m1 m ps rho1 rho2.
    (LENGTH minsE = j) ==> (LENGTH mins = IndSpec_n SS) ==> (LENGTH ps = IndSpec_nP SS) ==> FitsVals L M
    (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps ==> FitsVals L M
    (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (envP L ps) SS.toIndBase.indices (IndSpec_memberIdx L SS M
    (MAP phi SS.toIndBase.lparams) N ps) ==> CtxWD L M2 phi2 (consList ps rho2) (IndSpec_fieldCtx SS
    (IndSpec_classCtor SS N c).fields) ==> IndSpec_NestFit L SS M phi ==> (interp L M1 phi1 (consList minsE
    (consList (mins ++ [m1; m]) (consList ps rho1))) (IndSpec_minorTyK SS N c j) = interp L M2 phi2 (consList
    minsE (consList (mins ++ [m1; m]) (consList ps rho2))) (IndSpec_minorTyK SS N c j))
Proof
  rpt strip_tac
  >> `SetLib L` by metis_tac[NestIota_IndLib_SetLib]
  >> `MEM c N.K.ctors` by metis_tac[oEL_EQ_EL, EL_MEM]
  >> `!i f. oEL i (IndSpec_classCtor SS N c).fields = SOME f ==>
            IndSpec_fieldScoped SS env (LENGTH (IndSpec_classCtor SS N c).fields - 1 - i) f` by
       metis_tac[IndSpec_classCtor_fieldScoped]
  >> qabbrev_tac `cc = IndSpec_classCtor SS N c`
  >> `IndSpec_Reader L SS env M phi (IndSpec_Fam L SS M) M1 phi1 /\
      IndSpec_Reader L SS env M phi (IndSpec_Fam L SS M) M2 phi2` by fs[IndSpec_Reader2_def]
  >> qabbrev_tac `os = (minsE ++ mins) ++ [m1; m]`
  >> `LENGTH os = 2 + IndSpec_n SS + j` by (simp[Abbr`os`] >> decide_tac)
  >> `2 <= 2 + IndSpec_n SS + j` by decide_tac
  >> `CtxWD L M2 phi2 (consList ps rho2) (IndSpec_fieldCtx SS cc.fields)` by fs[Abbr`cc`]
  >> `CtxAgree L M1 M2 phi1 phi2 (consList os (consList ps rho1)) (consList os (consList ps rho2))
        (IndSpec_fieldCtxAt SS cc (2 + IndSpec_n SS + j))` by metis_tac[IndSpec_Reader_agree_fieldCtxAt']
  >> `CtxAgree L M1 M2 phi1 phi2 (consList os (consList ps rho1)) (consList os (consList ps rho2))
        (IndSpec_ihCtxAt cc (2 + IndSpec_n SS + j) ++ IndSpec_fieldCtxAt SS cc (2 + IndSpec_n SS + j))` by
       (irule NestIota_CtxAgree_minor >> simp[] >> qexistsl_tac [`M`, `env`, `phi`] >> fs[])
  >> `!rho. consList minsE (consList (mins ++ [m1; m]) (consList ps rho)) =
             consList os (consList ps rho)` by simp[Abbr`os`, consList_append, APPEND_ASSOC]
  >> `IndSpec_classCtor SS N c = cc` by simp[Abbr`cc`]
  >> asm_simp_tac bool_ss [IndSpec_minorTyK_def, LET_THM, interp_mkPis]
  >> irule piCtx_congr2 >> asm_simp_tac bool_ss []
  >> gen_tac >> disch_tac
  >> drule_all NestIota_FitsVals_split >> strip_tac
  >> `LENGTH ihs = LENGTH (CtorSpec_recFields cc)` by fs[NestIota_ihCtxAt_length]
  >> `LENGTH fs = LENGTH cc.fields` by (drule_all FitsVals_length >> simp[NestIota_fieldCtxAt_length])
  >> `!rho. consList ihs (consList fs (consList os (consList ps rho)))
       (LENGTH (CtorSpec_recFields cc) + LENGTH cc.fields + (2 + IndSpec_n SS + j) - 2) = m1` by
       (gen_tac
        >> `LENGTH (CtorSpec_recFields cc) + LENGTH cc.fields + (2 + IndSpec_n SS + j) - 2 =
             (LENGTH (minsE ++ mins) + LENGTH fs) + LENGTH ihs` by (fs[] >> decide_tac)
        >> qpat_x_assum `_ = (LENGTH (minsE ++ mins) + LENGTH fs) + LENGTH ihs`
             (fn th => PURE_REWRITE_TAC[th, consList_ge])
        >> qunabbrev_tac `os`
        >> REWRITE_TAC[consList_append_cons_self])
  >> asm_simp_tac bool_ss [consList_append]
  >> drule_then (once_rewrite_tac o single) interp_mkAppN_appList
  >> asm_simp_tac bool_ss [interp_bvar, MAP]
  >> `interp L M1 phi1 (consList ihs (consList fs (consList os (consList ps rho1))))
       (Expr_mkAppN (Expr_const c.name N.lsK)
         (IndSpec_classArgs SS N (LENGTH (CtorSpec_recFields cc) + LENGTH cc.fields + (2 + IndSpec_n SS + j)) ++
          Expr_varsAt (LENGTH (CtorSpec_recFields cc)) (LENGTH cc.fields))) =
      interp L M2 phi2 (consList ihs (consList fs (consList os (consList ps rho2))))
       (Expr_mkAppN (Expr_const c.name N.lsK)
         (IndSpec_classArgs SS N (LENGTH (CtorSpec_recFields cc) + LENGTH cc.fields + (2 + IndSpec_n SS + j)) ++
          Expr_varsAt (LENGTH (CtorSpec_recFields cc)) (LENGTH cc.fields)))` by
       metis_tac[IndSpec_Reader_classCtorApp_read]
  >> simp[]
QED
