Theory Frag_NestIota_1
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
  Frag_BlockModel_1 Frag_BlockModel_2 Frag_BlockModel_3 Frag_BlockModel_4 Frag_InstallNest_1 Frag_InstallNest_2
  Frag_InstallNest_3 Frag_InstallNest_4 Frag_InstallNest_5 Frag_InstallNest_6 Frag_InstallNest_7
  Frag_InstallNest_8

Theorem nestIota_SetLib:
  IndLib L ==> SetLib L
Proof
  simp[IndLib_def, UnivLib_def]
QED

(* Lean: Fragment.CtxWD_liftCtx_liftN  NestIota.lean:67 *)
Theorem CtxWD_liftCtx_liftN:
  IndLib (L : 'V lib) ==>
  !M phi oo os ps rho. (LENGTH os = oo) ==>
  !Gamma. CtxWD L M phi (consList os (consList ps rho)) (Expr_liftCtx (\k A. Expr_liftN oo A k) Gamma) <=>
    CtxWD L M phi (consList ps rho) Gamma
Proof
  strip_tac >> ‘SetLib L’ by (drule_then ACCEPT_TAC nestIota_SetLib) >>
  rpt gen_tac >> strip_tac >> Induct_on ‘Gamma’
  >- simp[Expr_liftCtx_def, CtxWD_def] >>
  ‘!vs. FitsVals L M phi (consList ps rho) Gamma vs ==>
     shiftE oo (LENGTH Gamma) (consList vs (consList os (consList ps rho))) =
     consList vs (consList ps rho)’ by
     metis_tac[FitsVals_length, shiftE_consList_mid] >>
  simp[Expr_liftCtx_def, CtxWD_def, FitsVals_liftCtx_liftN,
       WellDenoted_liftN, interp_liftN]
QED

(* Lean: Fragment.IndSpec.recTypeN_eq  NestIota.lean:95 *)
Theorem IndSpec_recTypeN_eq:
  !SS N. IndSpec_recTypeN SS N = Expr_mkPis (IndSpec_recCtxN SS N) (Expr_mkAppN (Expr_bvar (IndSpec_nI SS +
    IndSpec_oN SS N)) (Expr_varsAt 1 (IndSpec_nI SS) ++ [Expr_bvar 0]))
Proof
  simp[IndSpec_recTypeN_def]
QED

(* Lean: Fragment.IndSpec.rec1Type_eq  NestIota.lean:99 *)
Theorem IndSpec_rec1Type_eq:
  !SS N. IndSpec_rec1Type SS N = Expr_mkPis (IndSpec_rec1Ctx SS N) (Expr_mkAppN (Expr_bvar (IndSpec_oN SS N -
    1)) [Expr_bvar 0])
Proof
  simp[IndSpec_rec1Type_def]
QED

Theorem nestIota_read_append:
  LENGTH pre = k /\ LENGTH post = n /\ whole = pre ++ post ++ tail ==>
  readEnv n (shiftE k 0 (consList whole X)) = post
Proof
  strip_tac >> simp[consList_append, shiftE_consList', readEnv_consList]
QED

Theorem nestIota_lookup_append:
  LENGTH pre = k /\ whole = pre ++ x :: tail ==>
  consList whole X k = x
Proof
  metis_tac[consList_append_cons_self]
QED

Theorem nestIota_read_frame:
  !iss minsK mins ps t m1 m X ni nk nn np.
  LENGTH iss = ni /\ LENGTH minsK = nk /\ LENGTH mins = nn /\ LENGTH ps = np ==>
  readEnv ni (shiftE 1 0 (consList (((((t :: iss) ++ minsK) ++ mins) ++ [m1; m]) ++ ps) X)) = iss /\
  readEnv nk (shiftE (1 + ni) 0 (consList (((((t :: iss) ++ minsK) ++ mins) ++ [m1; m]) ++ ps) X)) = minsK /\
  readEnv nn (shiftE ((1 + ni) + nk) 0 (consList (((((t :: iss) ++ minsK) ++ mins) ++ [m1; m]) ++ ps) X)) = mins /\
  readEnv np (shiftE ((1 + ni) + (2 + nn + nk)) 0 (consList (((((t :: iss) ++ minsK) ++ mins) ++ [m1; m]) ++ ps) X)) = ps /\
  consList (((((t :: iss) ++ minsK) ++ mins) ++ [m1; m]) ++ ps) X (ni + (2 + nn + nk)) = m /\
  consList (((((t :: iss) ++ minsK) ++ mins) ++ [m1; m]) ++ ps) X (ni + (2 + nn + nk) - 1) = m1 /\
  consList (((((t :: iss) ++ minsK) ++ mins) ++ [m1; m]) ++ ps) X 0 = t
Proof
  rpt gen_tac >> strip_tac >> rpt conj_tac
  >- (irule nestIota_read_append >> conj_tac >- first_assum ACCEPT_TAC >> qexistsl_tac [‘[t]’, ‘minsK ++ mins ++ [m1; m] ++ ps’] >>
      simp[GSYM APPEND_ASSOC] >> TRY intLib.ARITH_TAC)
  >- (irule nestIota_read_append >> conj_tac >- first_assum ACCEPT_TAC >> qexistsl_tac [‘t :: iss’, ‘mins ++ [m1; m] ++ ps’] >>
      simp[GSYM APPEND_ASSOC] >> TRY intLib.ARITH_TAC)
  >- (irule nestIota_read_append >> conj_tac >- first_assum ACCEPT_TAC >> qexistsl_tac [‘(t :: iss) ++ minsK’, ‘[m1; m] ++ ps’] >>
      simp[GSYM APPEND_ASSOC] >> TRY intLib.ARITH_TAC)
  >- (irule nestIota_read_append >> conj_tac >- first_assum ACCEPT_TAC >> qexistsl_tac [‘(((t :: iss) ++ minsK) ++ mins) ++ [m1; m]’, ‘[]’] >>
      simp[GSYM APPEND_ASSOC] >> TRY intLib.ARITH_TAC)
  >- (irule nestIota_lookup_append >> qexistsl_tac [‘(((t :: iss) ++ minsK) ++ mins) ++ [m1]’, ‘ps’] >>
      simp[GSYM APPEND_ASSOC] >> TRY intLib.ARITH_TAC)
  >- (irule nestIota_lookup_append >> qexistsl_tac [‘(((t :: iss) ++ minsK) ++ mins)’, ‘m :: ps’] >>
      simp[GSYM APPEND_ASSOC] >> TRY intLib.ARITH_TAC)
  >> simp[consList_def, cons_def]
QED

(* Lean: Fragment.IndSpec.recFN_read  NestIota.lean:103 *)
Theorem IndSpec_recFN_read:
  IndLib (L : 'V lib) ==>
  !SS M' ls N t iss minsK mins m1 m ps. (LENGTH iss = IndSpec_nI SS) ==>
  (LENGTH minsK = NestInfo_nK N) ==>
  (LENGTH mins = IndSpec_n SS) ==>
  (LENGTH ps = IndSpec_nP SS) ==>
  !X. IndSpec_recSemN L SS M' ls N (readEnv (IndSpec_nP SS) (shiftE ((1 + IndSpec_nI SS) + IndSpec_oN SS N) 0
    (consList (((((t :: iss) ++ minsK) ++ mins) ++ [m1; m]) ++ ps) X))) <| m := consList (((((t :: iss) ++
    minsK) ++ mins) ++ [m1; m]) ++ ps) X (IndSpec_nI SS + IndSpec_oN SS N); m1 := consList (((((t :: iss) ++
    minsK) ++ mins) ++ [m1; m]) ++ ps) X ((IndSpec_nI SS + IndSpec_oN SS N) - 1); mins := readEnv (IndSpec_n
    SS) (shiftE ((1 + IndSpec_nI SS) + NestInfo_nK N) 0 (consList (((((t :: iss) ++ minsK) ++ mins) ++ [m1;
    m]) ++ ps) X)); minsK := readEnv (NestInfo_nK N) (shiftE (1 + IndSpec_nI SS) 0 (consList (((((t :: iss) ++
    minsK) ++ mins) ++ [m1; m]) ++ ps) X)) |> (readEnv (IndSpec_nI SS) (shiftE 1 0 (consList (((((t :: iss) ++
    minsK) ++ mins) ++ [m1; m]) ++ ps) X))) (consList (((((t :: iss) ++ minsK) ++ mins) ++ [m1; m]) ++ ps) X
    0) = IndSpec_recSemN L SS M' ls N ps <| m := m; m1 := m1; mins := mins; minsK := minsK |> iss t
Proof
  rpt strip_tac >>
  qspecl_then [‘iss’, ‘minsK’, ‘mins’, ‘ps’, ‘t’, ‘m1’, ‘m’, ‘X’,
              ‘IndSpec_nI SS’, ‘NestInfo_nK N’, ‘IndSpec_n SS’, ‘IndSpec_nP SS’]
    mp_tac nestIota_read_frame >>
  simp[IndSpec_oN_def]
QED

(* Lean: Fragment.IndSpec.rec1F_read  NestIota.lean:153 *)
Theorem IndSpec_rec1F_read:
  IndLib (L : 'V lib) ==>
  !SS M' ls N t minsK mins m1 m ps. (LENGTH minsK = NestInfo_nK N) ==>
  (LENGTH mins = IndSpec_n SS) ==>
  (LENGTH ps = IndSpec_nP SS) ==>
  !X. IndSpec_rec1Sem L SS M' ls N (readEnv (IndSpec_nP SS) (shiftE (1 + IndSpec_oN SS N) 0 (consList ((((t ::
    minsK) ++ mins) ++ [m1; m]) ++ ps) X))) <| m := consList ((((t :: minsK) ++ mins) ++ [m1; m]) ++ ps) X
    (IndSpec_oN SS N); m1 := consList ((((t :: minsK) ++ mins) ++ [m1; m]) ++ ps) X (IndSpec_oN SS N - 1);
    mins := readEnv (IndSpec_n SS) (shiftE (1 + NestInfo_nK N) 0 (consList ((((t :: minsK) ++ mins) ++ [m1;
    m]) ++ ps) X)); minsK := readEnv (NestInfo_nK N) (shiftE 1 0 (consList ((((t :: minsK) ++ mins) ++ [m1;
    m]) ++ ps) X)) |> (consList ((((t :: minsK) ++ mins) ++ [m1; m]) ++ ps) X 0) = IndSpec_rec1Sem L SS M' ls
    N ps <| m := m; m1 := m1; mins := mins; minsK := minsK |> t
Proof
  rpt strip_tac >>
  qspecl_then [‘[]’, ‘minsK’, ‘mins’, ‘ps’, ‘t’, ‘m1’, ‘m’, ‘X’,
              ‘0’, ‘NestInfo_nK N’, ‘IndSpec_n SS’, ‘IndSpec_nP SS’]
    mp_tac nestIota_read_frame >>
  simp[IndSpec_oN_def]
QED

(* Lean: Fragment.IndSpec.read_recBodyN  NestIota.lean:196 *)
Theorem IndSpec_read_recBodyN:
  IndLib (L : 'V lib) ==>
  !SS M' phi' N t iss minsK mins m1 m ps. (LENGTH iss = IndSpec_nI SS) ==>
  (LENGTH minsK = NestInfo_nK N) ==>
  (LENGTH mins = IndSpec_n SS) ==>
  !X. interp L M' phi' (consList (((((t :: iss) ++ minsK) ++ mins) ++ [m1; m]) ++ ps) X) (Expr_mkAppN
    (Expr_bvar (IndSpec_nI SS + IndSpec_oN SS N)) (Expr_varsAt 1 (IndSpec_nI SS) ++ [Expr_bvar 0])) = appList
    L m (REVERSE iss ++ [t])
Proof
  rpt strip_tac >>
  qspecl_then [‘iss’, ‘minsK’, ‘mins’, ‘ps’, ‘t’, ‘m1’, ‘m’, ‘X’,
              ‘IndSpec_nI SS’, ‘NestInfo_nK N’, ‘IndSpec_n SS’, ‘LENGTH ps’]
    mp_tac nestIota_read_frame >>
  ‘SetLib L’ by (drule_then ACCEPT_TAC nestIota_SetLib) >>
  simp[IndSpec_oN_def, interp_mkAppN_appList, MAP_APPEND, interp_varsAt, interp_bvar]
QED

(* Lean: Fragment.IndSpec.read_rec1Body  NestIota.lean:221 *)
Theorem IndSpec_read_rec1Body:
  IndLib (L : 'V lib) ==>
  !SS M' phi' N t minsK mins m1 m ps. (LENGTH minsK = NestInfo_nK N) ==>
  (LENGTH mins = IndSpec_n SS) ==>
  !X. interp L M' phi' (consList ((((t :: minsK) ++ mins) ++ [m1; m]) ++ ps) X) (Expr_mkAppN (Expr_bvar
    (IndSpec_oN SS N - 1)) [Expr_bvar 0]) = appList L m1 [t]
Proof
  rpt strip_tac >>
  qspecl_then [‘[]’, ‘minsK’, ‘mins’, ‘ps’, ‘t’, ‘m1’, ‘m’, ‘X’,
              ‘0’, ‘NestInfo_nK N’, ‘IndSpec_n SS’, ‘LENGTH ps’]
    mp_tac nestIota_read_frame >>
  ‘SetLib L’ by (drule_then ACCEPT_TAC nestIota_SetLib) >>
  simp[IndSpec_oN_def, interp_mkAppN_appList, interp_bvar]
QED

(* Lean: Fragment.IndSpec.agree_ctxFrom  NestIota.lean:246 *)
Theorem IndSpec_agree_ctxFrom:
  IndLib (L : 'V lib) ==>
  !M1 M2 phi1 phi2 TT P os ps rho1 rho2. (!c j'. P c j' ==>
  !minsE. (LENGTH minsE = j') ==>
  WellDenoted L M2 phi2 (consList minsE (consList os (consList ps rho2))) (TT c j') ==>
  (interp L M1 phi1 (consList minsE (consList os (consList ps rho1))) (TT c j') = interp L M2 phi2 (consList
    minsE (consList os (consList ps rho2))) (TT c j'))) ==>
  !cs j. (!i c. (oEL i cs = SOME c) ==> P c (j + i)) ==>
  !minsE. (LENGTH minsE = j) ==>
  CtxWD L M2 phi2 (consList minsE (consList os (consList ps rho2))) (IndSpec_ctxFrom TT cs j) ==>
  CtxAgree L M1 M2 phi1 phi2 (consList minsE (consList os (consList ps rho1))) (consList minsE (consList os
    (consList ps rho2))) (IndSpec_ctxFrom TT cs j)
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  qpat_x_assum ‘CtxWD _ _ _ _ _’ mp_tac >>
  qpat_x_assum ‘LENGTH minsE = j’ mp_tac >>
  qpat_x_assum ‘!i c. _ ==> P c (j + i)’ mp_tac >>
  qid_spec_tac ‘minsE’ >> qid_spec_tac ‘j’ >>
  Induct_on ‘cs’ >- simp[IndSpec_ctxFrom_def, CtxAgree_def, oEL_def] >>
  rpt strip_tac >>
  fs[IndSpec_ctxFrom_def] >>
  drule IndSpec_CtxWD_append' >> disch_then (drule_then strip_assume_tac) >>
  ‘P h j’ by
    (qpat_x_assum ‘!i c. oEL i (_ :: _) = _ ==> _’
       (qspecl_then [‘0’, ‘h’] mp_tac) >> simp[oEL_def]) >>
  ‘CtxAgree L M1 M2 phi1 phi2
    (consList minsE (consList os (consList ps rho1)))
    (consList minsE (consList os (consList ps rho2))) [TT h j]’ by
    (irule CtxAgree_of_cons >> simp[CtxAgree_def, oEL_def] >>
     gen_tac >> Cases_on ‘vs’ >> simp[FitsVals_def, consList_def] >>
     qpat_x_assum ‘CtxWD _ _ _ _ [_]’ mp_tac >>
     simp[CtxWD_def] >>
     disch_then (qspec_then ‘[]’ mp_tac) >> simp[FitsVals_def, consList_def] >>
     metis_tac[]) >>
  irule CtxAgree_append >> simp[] >>
  gen_tac >> disch_tac >>
  ‘SetLib L’ by (drule_then ACCEPT_TAC nestIota_SetLib) >>
  ‘LENGTH ws = 1’ by
    (drule FitsVals_length >> disch_then (drule_then mp_tac) >> simp[]) >>
  ‘?v. ws = [v]’ by (Cases_on ‘ws’ >> fs[] >> Cases_on ‘t’ >> fs[]) >>
  fs[consList_def] >>
  ‘FitsVals L M2 phi2 (consList minsE (consList os (consList ps rho2))) [TT h j] [v]’
    by metis_tac[FitsVals_congr2] >>
  ‘!i c. oEL i cs = SOME c ==> P c (i + (j + 1))’ by
    (rpt strip_tac >>
     qpat_x_assum ‘!i c. oEL i (_ :: _) = _ ==> _’
       (qspecl_then [‘SUC i’, ‘c’] mp_tac) >>
     ‘j + SUC i = i + (j + 1)’ by decide_tac >> simp[oEL_def]) >>
  qpat_x_assum ‘!ws. FitsVals L M2 _ _ [_] ws ==> CtxWD _ _ _ _ _’
    (qspec_then ‘[v]’ mp_tac) >> simp[consList_def] >> disch_tac >>
  qpat_x_assum ‘!xs. _ ==> _ ==> CtxAgree _ _ _ _ _ _ _ _’
    (qspec_then ‘v :: minsE’ mp_tac) >>
  simp[consList_def, ADD1, AC ADD_ASSOC ADD_COMM]
QED
