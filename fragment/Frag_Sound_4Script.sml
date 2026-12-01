Theory Frag_Sound_4
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Lib_1 Frag_Lib_2 Frag_Lib_3
  Frag_Lib_4 Frag_Lib_5 Frag_Syntax_1 Frag_Syntax_2 Frag_Interp_1 Frag_Interp_2 Frag_Spec_1 Frag_WellDenoted_1
  Frag_Env_1 Frag_Hygiene_1 Frag_Hygiene_2 Frag_Hygiene_3 Frag_EnvModel_1 Frag_Motive_1 Frag_Tele_1 Frag_Tele_2
  Frag_Tele_3 Frag_Sound_1 Frag_Sound_2 Frag_Sound_3

(* Lean: Fragment.DefEqIn.eta_sound  Sound.lean:638 *)
Theorem DefEqIn_eta_sound:
  !(L : 'V lib).
  SetLib L ==>
  !env M.
  EnvModel L env M ==>
  !phi Gamma TT D E A1 b1 b.
  RedSem L env M phi Gamma TT (Expr_pi D E) ==>
  DefEqInSem L env M phi (A1 :: Gamma) E b1 (Expr_app (Expr_liftN 1 b 0) (Expr_bvar 0)) ==>
  DefEqInSem L env M phi Gamma TT (Expr_lam A1 b1) b
Proof
  rw[DefEqInSem_def] >>
  irule SetLib_IsTy_eq_of_ne_pt >> qexistsl_tac [`L`, `interp L M phi rho TT`] >>
  simp[] >> strip_tac >> strip_tac >>
  `interp L M phi rho TT <> L.pt` by metis_tac[SetLib_IsTy_ne_pt] >>
  `WellDenoted L M phi rho (Expr_pi D E) /\
   interp L M phi rho TT = interp L M phi rho (Expr_pi D E)` by
    metis_tac[RedSem_def] >>
  drule interp_pi >> disch_then (fn th => fs[th]) >>
  drule WellDenoted_pi >> disch_then (fn th => fs[th]) >>
  `interp L M phi rho A1 = interp L M phi rho D` by
    (qspecl_then [`L`] mp_tac DefEqIn_lam_in_piV >> simp[] >>
     disch_then (qspecl_then [`env`, `M`] mp_tac) >> simp[] >>
     disch_then (qspecl_then [`phi`, `rho`, `A1`, `b1`, `interp L M phi rho D`,
       `\x. interp L M phi (cons x rho) E`] mp_tac) >> simp[]) >>
  drule WellDenoted_lam >> disch_then (fn th => fs[th]) >>
  `SetLib_lamV L (interp L M phi rho D) (\x. L.app (interp L M phi rho b) x) =
   interp L M phi rho b` by
    (qspecl_then [`L`, `interp L M phi rho D`, `interp L M phi rho b`,
       `\x. interp L M phi (cons x rho) E`] mp_tac SetLib_lamV_eta >> simp[]) >>
  simp[interp_lam] >>
  irule EQ_TRANS >> qexists_tac `SetLib_lamV L (interp L M phi rho D) (\x. L.app (interp L M phi rho b) x)` >>
  conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  irule SetLib_lamV_congr >> simp[] >> rpt strip_tac >>
  `shiftE 1 0 (cons x rho) = rho` by simp[shiftE_zero, FUN_EQ_THM, GSYM ADD1, cons_def] >>
  `Sat L M phi (A1::Gamma) (cons x rho)` by simp[Sat_cons] >>
  `interp L M phi (cons x rho) (Expr_app (Expr_liftN 1 b 0) (Expr_bvar 0)) =
     L.app (interp L M phi rho b) x` by
    simp[interp_app, interp_liftN, interp_bvar, cons_zero] >>
  `SetLib_AppliesTo L (interp L M phi rho b) x` by
    (qspecl_then [`L`, `SetLib_propB L (interp L M phi rho D) (\x. interp L M phi (cons x rho) E)`,
       `interp L M phi rho D`, `interp L M phi rho b`, `x`,
       `\x. interp L M phi (cons x rho) E`] mp_tac SetLib_appliesTo_of_mem_piR >>
     simp[GSYM SetLib_piV_def]) >>
  `WellDenoted L M phi (cons x rho) (Expr_app (Expr_liftN 1 b 0) (Expr_bvar 0))` by
    simp[WellDenoted_app, WellDenoted_liftN, WellDenoted_bvar, interp_liftN, interp_bvar, cons_zero] >>
  `!f. L.Mem f (SetLib_piV L (interp L M phi rho D) (\v. interp L M phi (cons v rho) E)) ==>
      L.Mem (L.app f x) (interp L M phi (cons x rho) E)` by
    (gen_tac >> qspecl_then [`L`, `interp L M phi rho D`, `f`, `x`,
       `\v. interp L M phi (cons v rho) E`] mp_tac SetLib_app_mem_piV >> simp[]) >>
  `L.Mem (interp L M phi (cons x rho) b1) (interp L M phi (cons x rho) E)` by
    (qpat_x_assum `!f. L.Mem f (SetLib_piV _ _ _) ==> _` (qspec_then `interp L M phi rho (Expr_lam A1 b1)` mp_tac) >>
     simp[interp_lam, SetLib_app_lamV]) >>
  fs[DefEqInSem_def] >>
  qpat_x_assum `!r. Sat _ _ _ _ r ==> WellDenoted _ _ _ r E ==> _`
    (qspec_then `cons x rho` mp_tac) >>
  simp[]
QED

(* Lean: Fragment.DefEqLams.refl_sound  Sound.lean:680 *)
Theorem DefEqLams_refl_sound:
  !(L : 'V lib).
  SetLib L ==>
  !env M.
  EnvModel L env M ==>
  !phi Gamma a. LamsSem L env M phi Gamma a a
Proof
  simp[LamsSem_def]
QED

(* Lean: Fragment.DefEqLams.inner_sound  Sound.lean:684 *)
Theorem DefEqLams_inner_sound:
  !(L : 'V lib).
  SetLib L ==>
  !env M.
  EnvModel L env M ==>
  !phi Gamma A1 b1 A2 b2 t1 t2.
  DefEqSem L env M phi Gamma A1 A2 ==>
  DefEqSem L env M phi (A2 :: Gamma) b1 b2 ==>
  InferSem L env M phi (A2 :: Gamma) b1 t1 ==>
  InferSem L env M phi (A2 :: Gamma) b2 t2 ==>
  DefEqSem L env M phi (A2 :: Gamma) t1 t2 ==>
  LamsSem L env M phi Gamma (Expr_lam A1 b1) (Expr_lam A2 b2)
Proof
  rw[LamsSem_def] >> drule WellDenoted_lam >> disch_then (fn th => fs[th]) >>
  `interp L M phi rho A1 = interp L M phi rho A2` by
    metis_tac[DefEqSem_def, SetLib_IsTy_ne_pt] >>
  simp[interp_lam] >> irule SetLib_lamV_congr >> simp[] >> rpt strip_tac >>
  `Sat L M phi (A2::Gamma) (cons x rho)` by simp[Sat_cons] >>
  fs[InferSem_def, DefEqSem_def] >>
  qpat_x_assum `EnvModel _ _ _ ==> !r. Sat _ _ _ _ r ==> WellDenoted _ _ _ r b1 /\ _`
    (fn th => qspec_then `cons x rho` mp_tac (UNDISCH th)) >>
  qpat_x_assum `EnvModel _ _ _ ==> !r. Sat _ _ _ _ r ==> WellDenoted _ _ _ r b2 /\ _`
    (fn th => qspec_then `cons x rho` mp_tac (UNDISCH th)) >>
  simp[] >> rpt strip_tac >>
  `interp L M phi (cons x rho) t1 = interp L M phi (cons x rho) t2` by
    metis_tac[SetLib_IsTy_ne_pt] >>
  irule SetLib_IsTy_eq_of_ne_pt >> qexistsl_tac [`L`, `interp L M phi (cons x rho) t2`] >>
  simp[] >> metis_tac[]
QED

(* Lean: Fragment.DefEqLams.outer_sound  Sound.lean:706 *)
Theorem DefEqLams_outer_sound:
  !(L : 'V lib).
  SetLib L ==>
  !env M.
  EnvModel L env M ==>
  !phi Gamma A1 b1 A2 b2.
  DefEqSem L env M phi Gamma A1 A2 ==>
  LamsSem L env M phi (A2 :: Gamma) b1 b2 ==>
  LamsSem L env M phi Gamma (Expr_lam A1 b1) (Expr_lam A2 b2)
Proof
  rw[LamsSem_def] >> drule WellDenoted_lam >> disch_then (fn th => fs[th]) >>
  `interp L M phi rho A1 = interp L M phi rho A2` by
    metis_tac[DefEqSem_def, SetLib_IsTy_ne_pt] >>
  simp[interp_lam] >> irule SetLib_lamV_congr >> simp[] >> rpt strip_tac >>
  `Sat L M phi (A2::Gamma) (cons x rho)` by simp[Sat_cons] >>
  metis_tac[LamsSem_def]
QED

(* Lean: Fragment.DefEq.lams_sound  Sound.lean:727 *)
Theorem DefEq_lams_sound:
  !(L : 'V lib).
  SetLib L ==>
  !env M.
  EnvModel L env M ==>
  !phi Gamma a b.
  LamsSem L env M phi Gamma a b ==>
  DefEqSem L env M phi Gamma a b
Proof
  simp[LamsSem_def, DefEqSem_def] >> metis_tac[]
QED

(* Lean: Fragment.teleFit_of_certs  Sound.lean:734 *)
Theorem teleFit_of_certs:
  !(L : 'V lib).
  SetLib L ==>
  !env M.
  EnvModel L env M ==>
  !phi Gamma rho.
  Sat L M phi Gamma rho ==>
  !TT spine tys doms.
  WellDenoted L M phi rho TT ==>
  (!a.
    MEM a spine ==>
    WellDenoted L M phi rho a) ==>
  Expr_piDomains TT spine = SOME doms ==>
  LENGTH tys = LENGTH doms ==>
  (!p.
    MEM p (ZIP (spine, tys)) ==>
    InferSem L env M phi Gamma (FST p) (SND p)) ==>
  (!p.
    MEM p (ZIP (tys, doms)) ==>
    DefEqSem L env M phi Gamma (FST p) (SND p)) ==>
  TeleFit L M phi rho TT spine
Proof
  rpt gen_tac >> disch_tac >> rpt gen_tac >> disch_tac >>
  ntac 3 gen_tac >> disch_tac >> gen_tac >> qid_spec_tac `TT` >>
  Induct_on `spine` >> simp[TeleFit_def] >>
  Cases_on `TT` >> simp[Expr_piDomains_def, TeleFit_def] >>
  rpt gen_tac >> rename1 `Expr_piDomains (Expr_inst B a 0) spine` >>
  Cases_on `Expr_piDomains (Expr_inst B a 0) spine` >> simp[] >>
  Cases_on `tys` >> simp[] >> rpt (gen_tac ORELSE disch_tac) >>
  drule WellDenoted_pi >> disch_then (fn th => fs[th]) >>
  rename1 `LENGTH ts = LENGTH ds` >>
  rename1 `WellDenoted L M phi rho A` >>
  `WellDenoted L M phi rho h /\ SetLib_IsTy L (interp L M phi rho h) /\
   L.Mem (interp L M phi rho a) (interp L M phi rho h)` by
    (qpat_assum `!p. (p = (a,h) \/ MEM p (ZIP (spine,ts))) ==> InferSem L env M phi Gamma (FST p) (SND p)` (qspec_then `(a,h)` (fn th =>
       qspec_then `rho` mp_tac (UNDISCH (SIMP_RULE (srw_ss()) [InferSem_def] th)))) >> simp[]) >>
  `interp L M phi rho h = interp L M phi rho A` by
    (qpat_assum `!p. (p = (h,A) \/ MEM p (ZIP (ts,ds))) ==> DefEqSem L env M phi Gamma (FST p) (SND p)` (qspec_then `(h,A)` (fn th =>
       qspec_then `rho` mp_tac (UNDISCH (SIMP_RULE (srw_ss()) [DefEqSem_def] th)))) >> simp[SetLib_IsTy_ne_pt]) >>
  `L.Mem (interp L M phi rho a) (interp L M phi rho A)` by metis_tac[] >>
  `WellDenoted L M phi rho a` by simp[] >>
  simp[] >> qpat_x_assum `!TT tys doms. WellDenoted _ _ _ _ TT ==> _`
    (qspecl_then [`Expr_inst B a 0`, `ts`, `ds`] mp_tac) >>
  simp[WellDenoted_inst0] >> metis_tac[]
QED

(* Lean: Fragment.WellDenoted_piResidual  Sound.lean:770 *)
Theorem WellDenoted_piResidual:
  !(L : 'V lib).
  SetLib L ==>
  !env M.
  EnvModel L env M ==>
  !phi rho TT ass RR.
  WellDenoted L M phi rho TT ==>
  (!a.
    MEM a ass ==>
    WellDenoted L M phi rho a) ==>
  TeleFit L M phi rho TT ass ==>
  Expr_piResidual TT ass = SOME RR ==>
  WellDenoted L M phi rho RR
Proof
  rpt gen_tac >> disch_tac >> rpt gen_tac >> disch_tac >>
  ntac 2 gen_tac >> gen_tac >> qid_spec_tac `TT` >>
  Induct_on `ass` >> simp[Expr_piResidual_def] >>
  Cases_on `TT` >> simp[Expr_piResidual_def, TeleFit_def, WellDenoted_pi] >>
  rpt strip_tac >> metis_tac[WellDenoted_inst0]
QED

(* Lean: Fragment.appList_pt_sound  Sound.lean:790 *)
Theorem appList_pt_sound:
  !(L : 'V lib).
  SetLib L ==>
  !vs. appList L L.pt vs = L.pt
Proof
  rpt gen_tac >> strip_tac >> Induct >> simp[appList_def] >>
  fs[SetLib_def, appList_def]
QED

(* Lean: Fragment.Expr.hasPis_of_succ  Sound.lean:795 *)
Theorem Expr_hasPis_of_succ:
  !e n.
  Expr_hasPis e (n + 1) ==>
  Expr_hasPis e n
Proof
  simp[GSYM ADD1] >> gen_tac >> qid_spec_tac `e` >> Induct_on `n` >>
  simp[Expr_hasPis_zero] >> Cases_on `e` >> fs[Expr_hasPis_def]
QED

(* Lean: Fragment.teleFit_of_ne_pt  Sound.lean:805 *)
Theorem teleFit_of_ne_pt:
  !(L : 'V lib).
  SetLib L ==>
  !env M.
  EnvModel L env M ==>
  !phi rho xs f TT.
  WellDenoted L M phi rho TT ==>
  L.Mem (interp L M phi rho f) (interp L M phi rho TT) ==>
  Expr_hasPis TT (LENGTH xs) ==>
  WellDenoted L M phi rho (Expr_mkAppN f xs) ==>
  interp L M phi rho (Expr_mkAppN f xs) <> L.pt ==>
  TeleFit L M phi rho TT xs
Proof
  rpt gen_tac >> disch_tac >> rpt gen_tac >> disch_tac >>
  ntac 2 gen_tac >> Induct_on `xs` >> simp[TeleFit_def] >>
  gen_tac >> Cases_on `TT` >> simp[Expr_hasPis_def, TeleFit_def, Expr_mkAppN_cons] >>
  rpt (gen_tac ORELSE disch_tac) >>
  rename1 `WellDenoted L M phi rho (Expr_pi A B)` >>
  rename1 `WellDenoted L M phi rho (Expr_mkAppN (Expr_app f a) xs)` >>
  `WellDenoted L M phi rho (Expr_app f a)` by metis_tac[WellDenoted_mkAppN] >>
  `interp L M phi rho (Expr_app f a) <> L.pt` by
    (strip_tac >> drule interp_mkAppN_appList >> disch_then (fn th => fs[th]) >>
     drule appList_pt_sound >> disch_then (fn th => fs[th])) >>
  `interp L M phi rho f <> L.pt` by metis_tac[fn_ne_pt] >>
  drule WellDenoted_app >> disch_then (fn th => fs[th]) >>
  drule WellDenoted_pi >> disch_then (fn th => fs[th]) >>
  drule interp_pi >> disch_then (fn th => fs[th]) >>
  `L.Mem (interp L M phi rho f)
     (L.piSet (interp L M phi rho A) (\x. interp L M phi (cons x rho) B))` by
    (irule SetLib_mem_piSet_of_mem_piV >> simp[]) >>
  `L.Mem (interp L M phi rho a) (interp L M phi rho A)` by
    ((qspecl_then [`L`, `interp L M phi rho A`, `interp L M phi rho f`, `interp L M phi rho a`, `\x. interp L M phi (cons x rho) B`] mp_tac SetLib_AppliesTo_mem) >>
     simp[]) >>
  `WellDenoted L M phi rho (Expr_inst B a 0)` by
    simp[WellDenoted_inst0] >>
  `L.Mem (interp L M phi rho (Expr_app f a))
         (interp L M phi rho (Expr_inst B a 0))` by
    (simp[interp_inst0, interp_app] >>
     qspecl_then [`L`, `interp L M phi rho A`, `interp L M phi rho f`,
       `interp L M phi rho a`, `\x. interp L M phi (cons x rho) B`] mp_tac SetLib_app_mem_piV >> simp[]) >>
  simp[] >> qpat_x_assum `!f TT. WellDenoted _ _ _ _ TT ==> _`
    (qspecl_then [`Expr_app f a`, `Expr_inst B a 0`] mp_tac) >>
  simp[Expr_hasPis_inst]
QED

(* Lean: Fragment.teleFit_snoc  Sound.lean:844 *)
Theorem teleFit_snoc:
  !(L : 'V lib).
  SetLib L ==>
  !env M.
  EnvModel L env M ==>
  !phi rho y D BB TT xs.
  TeleFit L M phi rho TT xs ==>
  Expr_piResidual TT xs = SOME (Expr_pi D BB) ==>
  L.Mem (interp L M phi rho y) (interp L M phi rho D) ==>
  TeleFit L M phi rho TT (xs ++ [y])
Proof
  rpt gen_tac >> disch_tac >> rpt gen_tac >> disch_tac >>
  ntac 6 gen_tac >> qid_spec_tac `TT` >>
  Induct_on `xs` >> simp[Expr_piResidual_def, TeleFit_def] >>
  Cases_on `TT` >> simp[Expr_piResidual_def, TeleFit_def] >> metis_tac[]
QED
