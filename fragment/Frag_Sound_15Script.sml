Theory Frag_Sound_15
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Lib_1 Frag_Lib_2 Frag_Lib_3
  Frag_Lib_4 Frag_Lib_5 Frag_Syntax_1 Frag_Syntax_2 Frag_Interp_1 Frag_Interp_2 Frag_Spec_1 Frag_WellDenoted_1
  Frag_Env_1 Frag_Hygiene_1 Frag_Hygiene_2 Frag_Hygiene_3 Frag_EnvModel_1 Frag_Motive_1 Frag_Tele_1 Frag_Tele_2
  Frag_Tele_3 Frag_Sound_1 Frag_Sound_2 Frag_Sound_3 Frag_Sound_4 Frag_Sound_5 Frag_Sound_6 Frag_Sound_7
  Frag_Sound_8 Frag_Sound_9 Frag_Sound_10 Frag_Sound_11 Frag_Sound_12 Frag_Sound_13 Frag_Sound_14

Theorem sound_ind_eta[local]:
  !L env M phi Gamma A1 b1 b tb A2 BB t1.
  SetLib L /\ EnvModel L env M /\
  InferSem L env M phi Gamma b tb /\
  RedSem L env M phi Gamma tb (Expr_pi A2 BB) /\
  DefEqSem L env M phi Gamma A2 A1 /\
  DefEqSem L env M phi (A1 :: Gamma) b1 (Expr_app (Expr_liftN 1 b 0) (Expr_bvar 0)) /\
  InferSem L env M phi (A1 :: Gamma) b1 t1 /\
  DefEqSem L env M phi (A1 :: Gamma) t1 BB ==>
  DefEqSem L env M phi Gamma (Expr_lam A1 b1) b
Proof
  rpt strip_tac >>
  irule DefEq_eta_sound >>
  simp[] >> qexistsl_tac [`A2`, `BB`, `t1`, `tb`] >>
  fs[InferSem_def]
QED

(* Mirror the Lean mutual recursion, including the reduction cases, rather
   than relying on the separate statement of red_sound. *)
Theorem sound_mutual[local]:
  !L env M phi lo.
  SetLib L /\ EnvModel L env M /\ LevelOracle lo ==>
  (!Gamma a b. Red lo env Gamma a b ==> RedSem L env M phi Gamma a b) /\
  (!Gamma a b. DefEq lo env Gamma a b ==> DefEqSem L env M phi Gamma a b) /\
  (!Gamma a b. DefEqLams lo env Gamma a b ==> LamsSem L env M phi Gamma a b) /\
  (!Gamma TT a b. DefEqIn lo env Gamma TT a b ==> DefEqInSem L env M phi Gamma TT a b) /\
  (!Gamma e TT. Infer lo env Gamma e TT ==> InferSem L env M phi Gamma e TT)
Proof
  rpt gen_tac >> strip_tac >>
  ho_match_mp_tac Red_strongind >> rpt conj_tac >> rpt strip_tac
  >- metis_tac[Red_refl_sound]
  >- metis_tac[Red_trans_sound]
  >- metis_tac[Red_appFn_sound]
  >- metis_tac[Red_beta_sound]
  >- metis_tac[Red_zeta_sound]
  >- metis_tac[Red_delta_sound]
  >- (irule Red_iota_sound >> simp[] >>
      qexistsl_tac [`II`, `bM`, `b`, `doms'`, `lo`, `lsI`, `ridx`, `rps`, `a`, `tys'`, `usj`] >>
      fs[] >> metis_tac[])
  >- (irule Red_iotaProp_sound >> simp[] >>
      qexistsl_tac [`II`, `Ii`, `bM`, `dM`, `doms'`, `lo`, `lsI`, `ridx`, `rps`, `tys'`, `u`, `usj`] >>
      fs[] >> metis_tac[])
  >- (irule Red_iotaNested_sound >> simp[] >>
      conj_tac >- (qexists_tac `lo` >> simp[]) >>
      qexistsl_tac [`II`, `bM`, `b`, `doms'`, `lsI`, `ridx`, `rps`, `a`, `tys'`, `usj`] >>
      fs[] >> metis_tac[])
  >- (irule Red_iotaSlot_sound >> simp[] >>
      qexistsl_tac [`II`, `bM`, `dM`, `doms'`, `lo`, `lsI`, `ridx`, `rps`, `tys'`, `usj`] >>
      fs[] >> metis_tac[])
  >- (irule Red_iotaNestedSlot_sound >> simp[] >>
      conj_tac >- (qexists_tac `lo` >> simp[]) >>
      qexistsl_tac [`II`, `bM`, `dM`, `doms'`, `lsI`, `ridx`, `rps`, `tys'`, `usj`] >>
      fs[] >> metis_tac[])
  >- (irule Red_iotaStrict_sound >> simp[] >>
      qexistsl_tac [`I0`, `II`, `S0`, `bM`, `ci0`, `cs0`, `dargs`, `lo`,
                    `ls0`, `lsI`, `nI0`, `nP0`, `ridx`, `rps`, `usj`] >>
      fs[] >> metis_tac[])
  >- (irule Red_iotaNestedStrict_sound >> simp[] >>
      qexistsl_tac [`I0`, `II`, `S0`, `bM`, `ci0`, `cs0`, `dargs`, `lo`,
                    `ls0`, `lsI`, `nI0`, `nP0`, `ridx`, `rps`, `usj`] >>
      fs[] >> metis_tac[])
  >- (irule Red_iotaK_sound >> fs[] >> metis_tac[])
  >- metis_tac[DefEq_refl_sound]
  >- metis_tac[DefEq_symm_sound]
  >- metis_tac[DefEq_redL_sound]
  >- metis_tac[DefEq_sort_sound]
  >- metis_tac[DefEq_const_sound]
  >- metis_tac[DefEq_pi_sound]
  >- metis_tac[DefEq_lam_sound]
  >- metis_tac[DefEq_lamProp_sound]
  >- metis_tac[DefEq_lamConst_sound]
  >- metis_tac[DefEq_etaProp_sound]
  >- metis_tac[DefEq_appIn_sound]
  >- metis_tac[DefEq_app_sound]
  >- metis_tac[sound_ind_eta]
  >- metis_tac[DefEq_proofIrrel_sound]
  >- metis_tac[DefEq_lams_sound]
  >- metis_tac[DefEqLams_refl_sound]
  >- metis_tac[DefEqLams_inner_sound]
  >- metis_tac[DefEqLams_outer_sound]
  >- metis_tac[DefEqIn_of_sound]
  >- metis_tac[DefEqIn_symm_sound]
  >- metis_tac[DefEqIn_lam_sound]
  >- metis_tac[DefEqIn_eta_sound]
  >- metis_tac[Infer_bvar_sound]
  >- metis_tac[Infer_sort_sound]
  >- metis_tac[Infer_const_sound]
  >- metis_tac[Infer_pi_sound]
  >- metis_tac[Infer_lam_sound]
  >- metis_tac[Infer_app_sound]
  >- metis_tac[Infer_letE_sound]
QED

(* Lean: Fragment.defeq_sound  Sound.lean:2223 *)
Theorem defeq_sound:
  !(L : 'V lib).
  SetLib L ==>
  !env M.
  EnvModel L env M ==>
  !phi lo.
  LevelOracle lo ==>
  !Gamma a b.
  DefEq lo env Gamma a b ==>
  DefEqSem L env M phi Gamma a b
Proof
  metis_tac[sound_mutual]
QED

(* Lean: Fragment.defeqLams_sound  Sound.lean:2252 *)
Theorem defeqLams_sound:
  !(L : 'V lib).
  SetLib L ==>
  !env M.
  EnvModel L env M ==>
  !phi lo.
  LevelOracle lo ==>
  !Gamma a b.
  DefEqLams lo env Gamma a b ==>
  LamsSem L env M phi Gamma a b
Proof
  metis_tac[sound_mutual]
QED

(* Lean: Fragment.defeqIn_sound  Sound.lean:2260 *)
Theorem defeqIn_sound:
  !(L : 'V lib).
  SetLib L ==>
  !env M.
  EnvModel L env M ==>
  !phi lo.
  LevelOracle lo ==>
  !Gamma TT a b.
  DefEqIn lo env Gamma TT a b ==>
  DefEqInSem L env M phi Gamma TT a b
Proof
  metis_tac[sound_mutual]
QED

(* Lean: Fragment.infer_sound  Sound.lean:2267 *)
Theorem infer_sound:
  !(L : 'V lib).
  SetLib L ==>
  !env M.
  EnvModel L env M ==>
  !phi lo.
  LevelOracle lo ==>
  !Gamma e TT.
  Infer lo env Gamma e TT ==>
  InferSem L env M phi Gamma e TT
Proof
  metis_tac[sound_mutual]
QED
