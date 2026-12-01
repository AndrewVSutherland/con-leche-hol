Theory Frag_Sound_5
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Lib_1 Frag_Lib_2 Frag_Lib_3
  Frag_Lib_4 Frag_Lib_5 Frag_Syntax_1 Frag_Syntax_2 Frag_Interp_1 Frag_Interp_2 Frag_Spec_1 Frag_WellDenoted_1
  Frag_Env_1 Frag_Hygiene_1 Frag_Hygiene_2 Frag_Hygiene_3 Frag_EnvModel_1 Frag_Motive_1 Frag_Tele_1 Frag_Tele_2
  Frag_Tele_3 Frag_Sound_1 Frag_Sound_2 Frag_Sound_3 Frag_Sound_4

(* Lean: Fragment.major_eq  Sound.lean:861 *)
Theorem major_eq:
  !(L : 'V lib).
  SetLib L ==>
  !env M.
  EnvModel L env M ==>
  !phi Gamma rho TT f maj maj' xs.
  Sat L M phi Gamma rho ==>
  WellDenoted L M phi rho TT ==>
  L.Mem (interp L M phi rho f) (interp L M phi rho TT) ==>
  WellDenoted L M phi rho (Expr_app (Expr_mkAppN f xs) maj) ==>
  interp L M phi rho (Expr_app (Expr_mkAppN f xs) maj) <> L.pt ==>
  RedSem L env M phi Gamma maj maj' ==>
  TeleFitV L M phi rho TT (MAP (interp L M phi rho) (xs ++ [maj'])) ==>
  interp L M phi rho maj = interp L M phi rho maj'
Proof
  rpt strip_tac >>
  fs[MAP_APPEND] >>
  drule_all teleFitV_snoc >>
  strip_tac >>
  `WellDenoted L M phi rho' (Expr_pi A B)` by metis_tac[WellDenoted_piBodyV] >>
  `L.Mem (appList L (interp L M phi rho f) (MAP (interp L M phi rho) xs))
      (interp L M phi rho' (Expr_pi A B))` by metis_tac[mem_piBodyV] >>
  `interp L M phi rho (Expr_mkAppN f xs) <> L.pt` by metis_tac[fn_ne_pt] >>
  qpat_assum `SetLib L` (fn sl =>
    fs (map (fn th => MATCH_MP th sl)
      [WellDenoted_app, interp_mkAppN_appList, interp_pi, WellDenoted_pi])) >>
  Cases_on `interp L M phi rho maj = L.pt`
  >- (drule_all SetLib_mem_piSet_of_mem_piV >> strip_tac >>
      drule_all SetLib_AppliesTo_mem >> strip_tac >>
      fs[SetLib_IsTy_def, SetLib_Strict_def] >>
      metis_tac[SetLib_eq_pt_of_mem_univ_zero]) >>
  metis_tac[RedSem_def]
QED

(* Lean: Fragment.cmp_vals  Sound.lean:895 *)
Theorem cmp_vals:
  !(L : 'V lib).
  SetLib L ==>
  !env M.
  EnvModel L env M ==>
  !phi Gamma rho.
  Sat L M phi Gamma rho ==>
  !ass bs.
  (!a.
    MEM a ass ==>
    WellDenoted L M phi rho a) ==>
  (!b.
    MEM b bs ==>
    WellDenoted L M phi rho b) ==>
  (!p.
    MEM p (ZIP (ass, bs)) ==>
    DefEqSem L env M phi Gamma (FST p) (SND p)) ==>
  !p.
  MEM p (ZIP (MAP (interp L M phi rho) ass, MAP (interp L M phi rho) bs)) ==>
  FST p <> L.pt ==>
  SND p <> L.pt ==>
  FST p = SND p
Proof
  rpt gen_tac >> disch_tac >> rpt gen_tac >> disch_tac >>
  rpt gen_tac >> disch_tac >>
  Induct >> simp[ZIP_def] >> gen_tac >> Cases >> simp[ZIP_def] >>
  rpt strip_tac >> gvs[] >> metis_tac[DefEqSem_def, FST, SND]
QED

(* Lean: Fragment.List.exists_mem_zip_of_length  Sound.lean:908 *)
Theorem List_exists_mem_zip_of_length:
  !ass bs.
  LENGTH ass = LENGTH bs ==>
  !a.
  MEM a ass ==>
  ?b. MEM (a, b) (ZIP (ass, bs))
Proof
  Induct >> simp[ZIP_def] >> gen_tac >> Cases >> simp[ZIP_def] >>
  metis_tac[]
QED

(* Lean: Fragment.mem_piResidual  Sound.lean:921 *)
Theorem mem_piResidual:
  !(L : 'V lib).
  SetLib L ==>
  !env M.
  EnvModel L env M ==>
  !phi rho TT ass RR f.
  WellDenoted L M phi rho TT ==>
  SetLib_IsTy L (interp L M phi rho TT) ==>
  L.Mem f (interp L M phi rho TT) ==>
  (!a.
    MEM a ass ==>
    WellDenoted L M phi rho a) ==>
  TeleFit L M phi rho TT ass ==>
  Expr_piResidual TT ass = SOME RR ==>
  L.Mem (appList L f (MAP (interp L M phi rho) ass)) (interp L M phi rho RR) /\
  SetLib_IsTy L (interp L M phi rho RR)
Proof
  rpt gen_tac >> disch_tac >> rpt gen_tac >> disch_tac >>
  ntac 4 gen_tac >> qid_spec_tac `TT` >> qid_spec_tac `ass` >> Induct >>
  simp[Expr_piResidual_def, appList_def] >> gen_tac >>
  Cases >> simp[Expr_piResidual_def, TeleFit_def] >>
  rpt (FIRST [gen_tac, disch_then strip_assume_tac]) >>
  rename1 `L.Mem f (interp L M phi rho (Expr_pi A B))` >>
  qpat_assum `SetLib L` (fn sl =>
    fs (map (fn th => MATCH_MP th sl) [WellDenoted_pi, interp_pi])) >>
  `WellDenoted L M phi rho h` by metis_tac[] >>
  drule_all SetLib_app_mem_piV >> simp[] >> strip_tac >>
  qpat_x_assum `!TT RR f. _`
    (qspecl_then [`Expr_inst B h 0`, `RR`, `L.app f (interp L M phi rho h)`] mp_tac) >>
  qpat_assum `SetLib L` (fn sl =>
    simp (appList_def :: map (fn th => MATCH_MP th sl) [WellDenoted_inst0, interp_inst0])) >>
  metis_tac[]
QED

Theorem sound5_type_ok[local]:
  SetLib L ==> EnvModel L env M ==>
  Env_findQ env c = SOME ci ==> LENGTH ls = LENGTH ci.lparams ==>
  WellDenoted L M phi rho (Expr_instL ci.lparams ls ci.type) /\
  SetLib_IsTy L (interp L M phi rho (Expr_instL ci.lparams ls ci.type)) /\
  L.Mem (interp L M phi rho (Expr_const c ls))
    (interp L M phi rho (Expr_instL ci.lparams ls ci.type))
Proof
  rpt disch_tac >>
  qpat_x_assum `EnvModel L env M` (strip_assume_tac o REWRITE_RULE [EnvModel_def]) >>
  qpat_x_assum `!c ci. Env_findQ env c = SOME ci ==> !phi rho ls. _`
    (qspecl_then [`c`, `ci`] mp_tac) >> simp[] >>
  disch_then (qspecl_then [`phi`, `rho`, `ls`] mp_tac) >>
  qpat_assum `SetLib L` (fn sl => simp[MATCH_MP interp_const sl])
QED

(* Lean: Fragment.eq_pt_of_mem_sortZero  Sound.lean:950 *)
Theorem eq_pt_of_mem_sortZero:
  !(L : 'V lib).
  SetLib L ==>
  !env M.
  EnvModel L env M ==>
  !phi rho II Ii lsI zs u y.
  Env_findQ env II = SOME Ii ==>
  LENGTH lsI = LENGTH Ii.lparams ==>
  Expr_hasPis Ii.type (LENGTH zs) ==>
  Expr_piResidual (Expr_instL Ii.lparams lsI Ii.type) zs = SOME (Expr_sort u) ==>
  Level_eval phi u = 0 ==>
  WellDenoted L M phi rho (Expr_mkAppN (Expr_const II lsI) zs) ==>
  SetLib_IsTy L (interp L M phi rho (Expr_mkAppN (Expr_const II lsI) zs)) ==>
  L.Mem y (interp L M phi rho (Expr_mkAppN (Expr_const II lsI) zs)) ==>
  y = L.pt
Proof
  rpt strip_tac >>
  sg `WellDenoted L M phi rho (Expr_instL Ii.lparams lsI Ii.type) /\
      SetLib_IsTy L (interp L M phi rho (Expr_instL Ii.lparams lsI Ii.type)) /\
      L.Mem (interp L M phi rho (Expr_const II lsI))
        (interp L M phi rho (Expr_instL Ii.lparams lsI Ii.type))`
  >- metis_tac[sound5_type_ok] >>
  sg `TeleFit L M phi rho (Expr_instL Ii.lparams lsI Ii.type) zs`
  >- metis_tac[teleFit_of_ne_pt, Expr_hasPis_instL, SetLib_IsTy_ne_pt] >>
  sg `!a. MEM a zs ==> WellDenoted L M phi rho a`
  >- metis_tac[WellDenoted_mkAppN] >>
  sg `L.Mem (appList L (interp L M phi rho (Expr_const II lsI))
       (MAP (interp L M phi rho) zs)) (interp L M phi rho (Expr_sort u))`
  >- metis_tac[mem_piResidual] >>
  qpat_assum `Level_eval phi u = 0` (fn hu =>
    qpat_assum `SetLib L` (fn sl =>
      fs[hu, MATCH_MP interp_sort sl, MATCH_MP SetLib_mem_typeU_zero sl,
         GSYM (MATCH_MP interp_mkAppN_appList sl)])) >>
  metis_tac[SetLib_eq_pt_of_mem_univ_zero]
QED

(* Lean: Fragment.ctorApp_eq_pt_of_sortZero  Sound.lean:974 *)
Theorem ctorApp_eq_pt_of_sortZero:
  !(L : 'V lib).
  SetLib L ==>
  !env M.
  EnvModel L env M ==>
  !phi rho cj usj cij margs II Ii lsI zs u.
  Env_findQ env cj = SOME cij ==>
  LENGTH usj = LENGTH cij.lparams ==>
  (!a.
    MEM a margs ==>
    WellDenoted L M phi rho a) ==>
  TeleFit L M phi rho (Expr_instL cij.lparams usj cij.type) margs ==>
  Expr_piResidual (Expr_instL cij.lparams usj cij.type) margs = SOME (Expr_mkAppN (Expr_const II lsI) zs) ==>
  Env_findQ env II = SOME Ii ==>
  LENGTH lsI = LENGTH Ii.lparams ==>
  Expr_hasPis Ii.type (LENGTH zs) ==>
  Expr_piResidual (Expr_instL Ii.lparams lsI Ii.type) zs = SOME (Expr_sort u) ==>
  Level_eval phi u = 0 ==>
  interp L M phi rho (Expr_mkAppN (Expr_const cj usj) margs) = L.pt
Proof
  rpt strip_tac >>
  sg `WellDenoted L M phi rho (Expr_instL cij.lparams usj cij.type) /\
      SetLib_IsTy L (interp L M phi rho (Expr_instL cij.lparams usj cij.type)) /\
      L.Mem (interp L M phi rho (Expr_const cj usj))
        (interp L M phi rho (Expr_instL cij.lparams usj cij.type))`
  >- metis_tac[sound5_type_ok] >>
  sg `WellDenoted L M phi rho (Expr_mkAppN (Expr_const II lsI) zs)`
  >- metis_tac[WellDenoted_piResidual] >>
  sg `L.Mem (appList L (interp L M phi rho (Expr_const cj usj))
         (MAP (interp L M phi rho) margs))
       (interp L M phi rho (Expr_mkAppN (Expr_const II lsI) zs)) /\
      SetLib_IsTy L (interp L M phi rho (Expr_mkAppN (Expr_const II lsI) zs))`
  >- metis_tac[mem_piResidual] >>
  qpat_assum `SetLib L` (fn sl => fs[GSYM (MATCH_MP interp_mkAppN_appList sl)]) >>
  metis_tac[eq_pt_of_mem_sortZero]
QED
