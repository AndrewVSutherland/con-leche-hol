Theory Frag_Read_2
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Lib_1 Frag_Lib_2 Frag_Lib_3
  Frag_Lib_4 Frag_Lib_5 Frag_Syntax_1 Frag_Syntax_2 Frag_Interp_1 Frag_Interp_2 Frag_Univ_1 Frag_Univ_2
  Frag_IndLib_1 Frag_LfpSet_1 Frag_Spec_1 Frag_WellDenoted_1 Frag_Access_1 Frag_Access_2 Frag_Env_1
  Frag_Hygiene_1 Frag_Hygiene_2 Frag_Hygiene_3 Frag_EnvModel_1 Frag_ScopeOfInfer_1 Frag_Tele_1 Frag_Tele_2
  Frag_Tele_3 Frag_Decl_1 Frag_Ctx_1 Frag_Ctx_2 Frag_Ctx_3 Frag_IndCommon_1 Frag_IndCommon_2 Frag_IndCommon_3
  Frag_IndSem_1 Frag_IndSem_2 Frag_IndSem_3 Frag_IndSem_4 Frag_IndSem_5 Frag_IndSem_6 Frag_IndSem_7
  Frag_IndSem_8 Frag_IndRec_1 Frag_Read_1

(* Lean: Fragment.spineOk_of_piCtx  Read.lean:299 *)
Theorem spineOk_of_piCtx:
  IndLib L ==> L.Mem f (piCtx L M phi rho Gamma GG) ==> FitsVals L M phi rho Gamma vs ==>
  CtxTy L M phi rho Gamma ==> SpineOk L f (REVERSE vs)
Proof
  strip_tac >>
  `SetLib L` by fs[IndLib_def, UnivLib_def] >>
  qid_spec_tac `vs` >> qid_spec_tac `GG` >>
  Induct_on `Gamma` >> Cases_on `vs` >>
  simp[FitsVals_def, SpineOk_def, CtxTy_def, piCtx_cons,
       REVERSE_DEF, SpineOk_append_single] >> rw[] >-
    (first_x_assum irule >> metis_tac[]) >>
  irule SetLib_appliesTo_of_mem_piR >> simp[] >>
  qexistsl_tac [`interp L M phi (consList t rho) h'`,
                `\x. GG (cons x (consList t rho))`,
                `SetLib_propB L (interp L M phi (consList t rho) h')
                   (\x. GG (cons x (consList t rho)))`] >>
  simp[GSYM SetLib_piV_def] >>
  qpat_x_assum `SetLib L` (fn th =>
    mp_tac (Q.SPECL [`M`, `phi`, `rho`, `Gamma`,
       `\r. SetLib_piV L (interp L M phi r h') (\x. GG (cons x r))`, `f`, `t`]
       (MATCH_MP appList_mem_of_piCtx th))) >> simp[]
QED

(* Lean: Fragment.IndSpec.ψ_map_agree  Read.lean:328 *)
Theorem IndSpec_psi_map_agree:
  MEM n SS.toIndBase.lparams ==> phi n = (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) n
Proof
  simp[IndSpec_psi_def, valOf_map]
QED

(* Lean: Fragment.IndSpec.Reader  Read.lean:334 *)
Definition IndSpec_Reader_def:
  IndSpec_Reader L SS env M phi FF M' phi' <=>
  AgreeOn env M M' /\ (!ls'. M' SS.toIndBase.name ls' = IndSpec_famSetF L SS M ls' FF) /\
  (!n. MEM n SS.toIndBase.lparams ==> phi' n = phi n) /\ (!ps isv. FitsVals L M (IndSpec_psi SS (MAP phi
    SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps ==> FitsVals L M (IndSpec_psi SS (MAP phi
    SS.toIndBase.lparams)) (envP L ps) SS.toIndBase.indices isv ==> IndSpec_adm L SS (MAP phi SS.toIndBase.lparams)
    (FF (MAP phi SS.toIndBase.lparams) ps isv) = FF (MAP phi SS.toIndBase.lparams) ps isv)
End

(* Lean: Fragment.IndSpec.Reader.admAt  Read.lean:364 *)
Theorem IndSpec_Reader_admAt:
  IndLib L ==> IndSpec_Reader L SS env M phi FF M' phi' ==> FitsVals L M (IndSpec_psi SS (MAP phi
    SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps ==> FitsVals L M (IndSpec_psi SS (MAP phi
    SS.toIndBase.lparams)) (envP L ps) SS.toIndBase.indices isv ==> IndSpec_adm L SS (MAP phi SS.toIndBase.lparams)
    (FF (MAP phi SS.toIndBase.lparams) ps isv) = FF (MAP phi SS.toIndBase.lparams) ps isv
Proof
  simp[IndSpec_Reader_def]
QED

(* Lean: Fragment.IndSpec.Reader.val_ψ  Read.lean:371 *)
Theorem IndSpec_Reader_val_psi:
  IndLib L ==> IndSpec_Reader L SS env M phi FF M' phi' ==> MEM n SS.toIndBase.lparams ==> (IndSpec_psi SS (MAP phi
    SS.toIndBase.lparams)) n = phi' n
Proof
  rw[IndSpec_Reader_def, IndSpec_psi_def, valOf_map]
QED

(* Lean: Fragment.IndSpec.Reader.lvls_map  Read.lean:376 *)
Theorem IndSpec_Reader_lvls_map:
  IndLib L ==> IndSpec_Reader L SS env M phi FF M' phi' ==> MAP (Level_eval phi') (IndSpec_lvls SS) = MAP phi
    SS.toIndBase.lparams
Proof
  rw[IndSpec_Reader_def, IndSpec_lvls_def, MAP_MAP_o, MAP_CONG,
     combinTheory.o_DEF, Level_eval_def]
QED

(* Lean: Fragment.IndSpec.consList₂_agree  Read.lean:385 *)
Theorem IndSpec_consList2_agree:
  i < LENGTH vs + LENGTH ps ==> consList vs (consList ps rho) i = consList vs (consList ps rho') i
Proof
  simp[GSYM consList_append, consList_agree_lt]
QED

(* Lean: Fragment.IndSpec.q_holds  Read.lean:394 *)
Theorem IndSpec_q_holds:
  IndSpec_qv SS phi' <=> Level_eval phi' (IndSpec_ell SS) = 0
Proof
  simp[IndSpec_qv_def]
QED

(* Lean: Fragment.IndSpec.Reader.read  Read.lean:401 *)
Theorem IndSpec_Reader_read:
  IndLib L ==> IndSpec_Reader L SS env M phi FF M' phi' ==> Expr_Scoped env SS.toIndBase.lparams k e ==> k <=
    LENGTH vs + LENGTH ps ==>
  interp L M' phi' (consList vs (consList ps rho)) e = interp L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams))
    (consList vs (envP L ps)) e
Proof
  rpt strip_tac >> irule interp_spec >> simp[] >>
  qexistsl_tac [`env`, `k`, `SS.toIndBase.lparams`] >> simp[] >>
  conj_tac >- metis_tac[IndSpec_Reader_val_psi] >>
  conj_tac >- (rw[envP_def] >> irule IndSpec_consList2_agree >> decide_tac) >>
  fs[IndSpec_Reader_def, AgreeOn_def]
QED

(* Lean: Fragment.IndSpec.Reader.agree_params  Read.lean:413 *)
Theorem IndSpec_Reader_agree_params:
  IndLib L ==> IndSpec_Scoped SS env ==> IndSpec_Reader L SS env M phi FF M' phi' ==> CtxAgree L M' M phi'
    (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) rho (base L) SS.toIndBase.params
Proof
  rw[CtxAgree_def] >>
  `SetLib L` by fs[IndLib_def, UnivLib_def] >>
  `LENGTH vs = LENGTH (DROP (i + 1) SS.toIndBase.params)` by metis_tac[FitsVals_length] >>
  `Expr_Scoped env SS.toIndBase.lparams (IndSpec_nP SS - 1 - i) AA` by fs[IndSpec_Scoped_def] >>
  `interp L M' phi' (consList vs (consList [] rho)) AA =
    interp L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (consList vs (envP L [])) AA` by
      (irule IndSpec_Reader_read >> simp[] >>
       qexistsl_tac [`FF`, `env`, `IndSpec_nP SS - 1 - i`] >>
       fs[IndSpec_nP_def, LENGTH_DROP] >> decide_tac) >>
  fs[envP_def, consList_def]
QED

(* Lean: Fragment.IndSpec.Reader.fits_params  Read.lean:423 *)
Theorem IndSpec_Reader_fits_params:
  IndLib L ==> IndSpec_Scoped SS env ==> IndSpec_Reader L SS env M phi FF M' phi' ==> (FitsVals L M' phi' rho
    SS.toIndBase.params ps <=> FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (base L)
    SS.toIndBase.params ps)
Proof
  metis_tac[FitsVals_congr2, IndSpec_Reader_agree_params]
QED

(* Lean: Fragment.IndSpec.Reader.agree_indices  Read.lean:428 *)
Theorem IndSpec_Reader_agree_indices:
  IndLib L ==> IndSpec_Scoped SS env ==> IndSpec_Reader L SS env M phi FF M' phi' ==> LENGTH ps = IndSpec_nP SS ==>
    CtxAgree L M' M phi' (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (consList ps rho) (envP L ps)
    SS.toIndBase.indices
Proof
  rw[CtxAgree_def] >>
  `SetLib L` by fs[IndLib_def, UnivLib_def] >>
  `LENGTH vs = LENGTH (DROP (i + 1) SS.toIndBase.indices)` by metis_tac[FitsVals_length] >>
  `Expr_Scoped env SS.toIndBase.lparams (IndSpec_nP SS + (IndSpec_nI SS - 1 - i)) AA` by fs[IndSpec_Scoped_def] >>
  irule IndSpec_Reader_read >> simp[] >>
  qexistsl_tac [`FF`, `env`, `IndSpec_nP SS + (IndSpec_nI SS - 1 - i)`] >>
  fs[IndSpec_nI_def, LENGTH_DROP] >> decide_tac
QED

(* Lean: Fragment.IndSpec.Reader.fits_indices  Read.lean:437 *)
Theorem IndSpec_Reader_fits_indices:
  IndLib L ==> IndSpec_Scoped SS env ==> IndSpec_Reader L SS env M phi FF M' phi' ==> LENGTH ps = IndSpec_nP SS ==>
    (FitsVals L M' phi' (consList ps rho) SS.toIndBase.indices isv <=> FitsVals L M (IndSpec_psi SS (MAP phi
    SS.toIndBase.lparams)) (envP L ps) SS.toIndBase.indices isv)
Proof
  metis_tac[FitsVals_congr2, IndSpec_Reader_agree_indices]
QED

(* Lean: Fragment.IndSpec.Reader.famSet_eq  Read.lean:443 *)
Theorem IndSpec_Reader_famSet_eq:
  IndLib L ==> IndSpec_Scoped SS env ==> IndSpec_Reader L SS env M phi FF M' phi' ==> IndSpec_famSetF L SS M (MAP
    phi SS.toIndBase.lparams) FF =
  lamCtx L M' phi' (base L) (SS.toIndBase.indices ++ SS.toIndBase.params)
    (\rho'. FF (MAP phi SS.toIndBase.lparams) (readEnv (IndSpec_nP SS) (shiftE (IndSpec_nI SS) 0 rho')) (readEnv
      (IndSpec_nI SS) rho'))
Proof
  rpt strip_tac >> simp[IndSpec_famSetF_def] >>
  ONCE_REWRITE_TAC[EQ_SYM_EQ] >> irule lamCtx_congr2 >> simp[] >>
  irule CtxAgree_append >> simp[] >>
  reverse conj_tac >- metis_tac[IndSpec_Reader_agree_params] >>
  rpt strip_tac >>
  `SetLib L` by fs[IndLib_def, UnivLib_def] >>
  `LENGTH ws = IndSpec_nP SS` by metis_tac[FitsVals_length, IndSpec_nP_def] >>
  metis_tac[IndSpec_Reader_agree_indices, envP_def]
QED

(* Lean: Fragment.IndSpec.Reader.famAt_fit  Read.lean:456 *)
Theorem IndSpec_Reader_famAt_fit:
  IndLib L ==> IndSpec_Scoped SS env ==> IndSpec_Reader L SS env M phi FF M' phi' ==> readEnv (IndSpec_nP SS)
    (shiftE oo 0 rho'') = ps ==>
  REVERSE (MAP (interp L M' phi' rho'') es) = isv ==> FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams))
    (base L) SS.toIndBase.params ps ==> FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (envP L ps)
    SS.toIndBase.indices isv ==>
  interp L M' phi' rho'' (IndSpec_famAt SS oo es) = FF (MAP phi SS.toIndBase.lparams) ps isv
Proof
  rpt strip_tac >>
  `SetLib L` by fs[IndLib_def, UnivLib_def] >>
  `LENGTH isv = LENGTH SS.toIndBase.indices` by metis_tac[FitsVals_length] >>
  `LENGTH ps = IndSpec_nP SS` by metis_tac[FitsVals_length, IndSpec_nP_def] >>
  `FitsVals L M' phi' (base L) (SS.toIndBase.indices ++ SS.toIndBase.params) (isv ++ ps)` by
    (simp[FitsVals_append] >>
     conj_tac >- metis_tac[IndSpec_Reader_fits_params] >>
     simp[GSYM envP_def] >> metis_tac[IndSpec_Reader_fits_indices, envP_def]) >>
  `REVERSE ps ++ MAP (interp L M' phi' rho'') es = REVERSE (isv ++ ps)` by
    metis_tac[REVERSE_APPEND, REVERSE_REVERSE] >>
  `!ls'. M' SS.toIndBase.name ls' = IndSpec_famSetF L SS M ls' FF` by fs[IndSpec_Reader_def] >>
  `MAP (Level_eval phi') (IndSpec_lvls SS) = MAP phi SS.toIndBase.lparams` by metis_tac[IndSpec_Reader_lvls_map] >>
  `IndSpec_famSetF L SS M (MAP phi SS.toIndBase.lparams) FF =
    lamCtx L M' phi' (base L) (SS.toIndBase.indices ++ SS.toIndBase.params)
      (\r. FF (MAP phi SS.toIndBase.lparams) (readEnv (IndSpec_nP SS) (shiftE (IndSpec_nI SS) 0 r))
        (readEnv (IndSpec_nI SS) r))` by metis_tac[IndSpec_Reader_famSet_eq] >>
  simp[IndSpec_famAt_def, interp_mkAppN_appList, interp_const, MAP_APPEND, interp_varsAt,
       appList_lamCtx, consList_append, GSYM IndSpec_nI_def, readEnv_consList] >>
  `shiftE (IndSpec_nI SS) 0 (consList isv (consList ps (base L))) = consList ps (base L)` by
    metis_tac[IndSpec_nI_def, shiftE_consList] >> simp[readEnv_consList]
QED
