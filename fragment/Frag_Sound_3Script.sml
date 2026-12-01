Theory Frag_Sound_3
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Lib_1 Frag_Lib_2 Frag_Lib_3
  Frag_Lib_4 Frag_Lib_5 Frag_Syntax_1 Frag_Syntax_2 Frag_Interp_1 Frag_Interp_2 Frag_Spec_1 Frag_WellDenoted_1
  Frag_Env_1 Frag_Hygiene_1 Frag_Hygiene_2 Frag_Hygiene_3 Frag_EnvModel_1 Frag_Motive_1 Frag_Tele_1 Frag_Tele_2
  Frag_Tele_3 Frag_Sound_1 Frag_Sound_2

Theorem sound3_graph_dom[local]:
  SetLib L ==> L.graph f A = L.graph g B ==> A = B
Proof
  rw[SetLib_def] >> metis_tac[]
QED

Theorem sound3_pi_graph[local]:
  SetLib L ==> L.Mem f (L.piSet A B) ==> L.graph (\x. L.app f x) A = f
Proof
  rw[SetLib_def] >> metis_tac[]
QED

Theorem sound3_pi_dom[local]:
  SetLib L ==> L.Mem f (L.piSet D E) ==> f = L.graph g A ==> A = D
Proof
  rpt strip_tac >>
  `L.graph (\x. L.app f x) D = f` by metis_tac[sound3_pi_graph] >>
  metis_tac[sound3_graph_dom]
QED

Theorem sound3_infer_prop[local]:
  SetLib L ==> EnvModel L env M ==> LevelOracle lo ==>
  InferSem L env M phi Gamma A s ==>
  RedSem L env M phi Gamma s (Expr_sort u) ==>
  lo.eq u Level_zero ==> Sat L M phi Gamma rho ==>
  L.Mem (interp L M phi rho A) (L.univv 0)
Proof
  rpt strip_tac >>
  `Level_eval phi u = 0` by metis_tac[eval_eq_of_oracle,Level_eval_zero] >>
  metis_tac[Infer_mem_typeU_of,SetLib_mem_typeU_zero]
QED

Theorem sound3_prop_body_ne[local]:
  !(L:'V lib) A x f. SetLib L ==> L.Mem A (L.univv 0) ==> L.Mem x A ==>
  SetLib_lamV L A f <> L.pt ==> f x <> L.pt
Proof
  rpt strip_tac >> imp_res_tac DefEq_exists_ne_pt_of_lamV >>
  metis_tac[SetLib_eq_pt_of_mem_univ_zero]
QED

(* Lean: Fragment.DefEq.lamProp_sound  Sound.lean:433 *)
Theorem DefEq_lamProp_sound:
  !(L : 'V lib).
  SetLib L ==>
  !env M.
  EnvModel L env M ==>
  !phi lo.
  LevelOracle lo ==>
  !Gamma A1 b1 A2 b2 s u.
  DefEqSem L env M phi Gamma A1 A2 ==>
  DefEqSem L env M phi (A2 :: Gamma) b1 b2 ==>
  InferSem L env M phi Gamma A2 s ==>
  RedSem L env M phi Gamma s (Expr_sort u) ==>
  lo.eq u Level_zero ==>
  DefEqSem L env M phi Gamma (Expr_lam A1 b1) (Expr_lam A2 b2)
Proof
  rw[DefEqSem_def] >>
  `L.Mem (interp L M phi rho A2) (L.univv 0)` by
    metis_tac[sound3_infer_prop] >>
  rfs[WellDenoted_lam,interp_lam] >>
  `interp L M phi rho A1 = interp L M phi rho A2` by
    metis_tac[SetLib_IsTy_ne_pt] >>
  asm_rewrite_tac[] >> irule SetLib_lamV_congr >> simp[] >>
  rpt strip_tac >>
  `Sat L M phi (A2::Gamma) (cons x rho)` by simp[Sat_cons] >>
  `SetLib_lamV L (interp L M phi rho A2) (\y. interp L M phi (cons y rho) b1) <> L.pt` by
    metis_tac[] >>
  `interp L M phi (cons x rho) b1 <> L.pt` by
    (mp_tac (Q.SPECL [`L:'V lib`,`interp L M phi rho A2`,`x`,`\y. interp L M phi (cons y rho) b1`]
       sound3_prop_body_ne) >> simp[]) >>
  `interp L M phi (cons x rho) b2 <> L.pt` by
    (mp_tac (Q.SPECL [`L:'V lib`,`interp L M phi rho A2`,`x`,`\y. interp L M phi (cons y rho) b2`]
       sound3_prop_body_ne) >> simp[]) >>
  metis_tac[]
QED

Theorem sound3_shift_cons[local]:
  shiftE 1 0 (cons x rho) = rho
Proof
  simp[FUN_EQ_THM,shiftE_def,GSYM ADD1,cons_def]
QED

Theorem sound3_eta_app_eval[local]:
  SetLib L ==>
  interp L M phi (cons x rho) (Expr_app (Expr_liftN 1 b 0) (Expr_bvar 0)) =
  L.app (interp L M phi rho b) x
Proof
  simp[interp_app,interp_liftN,interp_bvar,cons_def,sound3_shift_cons]
QED

(* Lean: Fragment.DefEq.etaProp_sound  Sound.lean:461 *)
Theorem DefEq_etaProp_sound:
  !(L : 'V lib).
  SetLib L ==>
  !env M.
  EnvModel L env M ==>
  !phi lo.
  LevelOracle lo ==>
  !Gamma A1 b1 b tb A2 BB s u.
  InferSem L env M phi Gamma b tb ==>
  RedSem L env M phi Gamma tb (Expr_pi A2 BB) ==>
  DefEqSem L env M phi Gamma A2 A1 ==>
  DefEqSem L env M phi (A1 :: Gamma) b1 (Expr_app (Expr_liftN 1 b 0) (Expr_bvar 0)) ==>
  InferSem L env M phi Gamma A1 s ==>
  RedSem L env M phi Gamma s (Expr_sort u) ==>
  lo.eq u Level_zero ==>
  DefEqSem L env M phi Gamma (Expr_lam A1 b1) b
Proof
  rw[DefEqSem_def] >>
  `L.Mem (interp L M phi rho A1) (L.univv 0)` by metis_tac[sound3_infer_prop] >>
  rfs[InferSem_def,RedSem_def] >>
  `WellDenoted L M phi rho tb /\ SetLib_IsTy L (interp L M phi rho tb) /\
   L.Mem (interp L M phi rho b) (interp L M phi rho tb)` by metis_tac[] >>
  `WellDenoted L M phi rho (Expr_pi A2 BB) /\
   interp L M phi rho tb = interp L M phi rho (Expr_pi A2 BB)` by
    metis_tac[SetLib_IsTy_ne_pt] >>
  `L.Mem (interp L M phi rho b)
    (SetLib_piV L (interp L M phi rho A2) (\y. interp L M phi (cons y rho) BB))` by
    metis_tac[interp_pi] >>
  rfs[WellDenoted_pi,WellDenoted_lam,interp_lam] >>
  `interp L M phi rho A2 = interp L M phi rho A1` by
    metis_tac[SetLib_IsTy_ne_pt] >>
  `SetLib_lamV L (interp L M phi rho A1) (\y. L.app (interp L M phi rho b) y) =
   interp L M phi rho b` by
    (mp_tac (Q.SPECL [`L:'V lib`,`interp L M phi rho A2`,`interp L M phi rho b`,
                `\y. interp L M phi (cons y rho) BB`] SetLib_lamV_eta) >>
     simp[]) >>
  qpat_x_assum `SetLib_lamV L _ (\y. L.app (interp L M phi rho b) y) = _`
    (fn th => ONCE_REWRITE_TAC [GSYM th] >> assume_tac th) >>
  irule SetLib_lamV_congr >> simp[] >> rpt strip_tac >>
  `Sat L M phi (A1::Gamma) (cons x rho)` by simp[Sat_cons] >>
  `WellDenoted L M phi (cons x rho) (Expr_app (Expr_liftN 1 b 0) (Expr_bvar 0))` by
    (simp[WellDenoted_app,WellDenoted_liftN,sound3_shift_cons,WellDenoted_bvar,
          interp_bvar,cons_def,interp_liftN] >>
     metis_tac[SetLib_appliesTo_of_mem_piR,SetLib_piV_def]) >>
  `interp L M phi (cons x rho) b1 <> L.pt` by
    (mp_tac (Q.SPECL [`L:'V lib`,`interp L M phi rho A1`,`x`,`\y. interp L M phi (cons y rho) b1`]
      sound3_prop_body_ne) >> simp[]) >>
  `L.app (interp L M phi rho b) x <> L.pt` by
    (mp_tac (Q.SPECL [`L:'V lib`,`interp L M phi rho A1`,`x`,`\y. L.app (interp L M phi rho b) y`]
      sound3_prop_body_ne) >> simp[]) >>
  metis_tac[sound3_eta_app_eval]
QED

Theorem sound3_interp_const[local]:
  SetLib L ==> ~Expr_usesVar 0 b ==>
  interp L M phi (cons x rho) b = interp L M phi (cons y rho) b
Proof
  rpt strip_tac >> irule interp_usesVar >> simp[] >>
  Cases >> simp[cons_def]
QED

(* Lean: Fragment.DefEq.lamConst_sound  Sound.lean:510 *)
Theorem DefEq_lamConst_sound:
  !(L : 'V lib).
  SetLib L ==>
  !env M.
  EnvModel L env M ==>
  !phi Gamma A1 b1 A2 b2.
  DefEqSem L env M phi Gamma A1 A2 ==>
  DefEqSem L env M phi (A2 :: Gamma) b1 b2 ==>
  ~Expr_usesVar 0 b1 ==>
  ~Expr_usesVar 0 b2 ==>
  DefEqSem L env M phi Gamma (Expr_lam A1 b1) (Expr_lam A2 b2)
Proof
  rw[DefEqSem_def] >>
  rfs[WellDenoted_lam,interp_lam] >>
  `interp L M phi rho A1 = interp L M phi rho A2` by
    metis_tac[SetLib_IsTy_ne_pt] >>
  `?y. L.Mem y (interp L M phi rho A1) /\ interp L M phi (cons y rho) b1 <> L.pt` by
    (qpat_x_assum `SetLib_lamV L (interp L M phi rho A1) _ <> L.pt`
      (mp_tac o MATCH_MP (UNDISCH (Q.SPEC `L` DefEq_exists_ne_pt_of_lamV))) >> simp[]) >>
  `?z. L.Mem z (interp L M phi rho A2) /\ interp L M phi (cons z rho) b2 <> L.pt` by
    (qpat_x_assum `SetLib_lamV L (interp L M phi rho A2) _ <> L.pt`
      (mp_tac o MATCH_MP (UNDISCH (Q.SPEC `L` DefEq_exists_ne_pt_of_lamV))) >> simp[]) >>
  `Sat L M phi (A2::Gamma) (cons y rho)` by (simp[Sat_cons] >> metis_tac[]) >>
  `interp L M phi (cons y rho) b2 <> L.pt` by metis_tac[sound3_interp_const] >>
  `interp L M phi (cons y rho) b1 = interp L M phi (cons y rho) b2` by metis_tac[] >>
  asm_rewrite_tac[] >> irule SetLib_lamV_congr >> simp[] >>
  metis_tac[sound3_interp_const]
QED

(* Lean: Fragment.DefEq.appIn_sound  Sound.lean:539 *)
Theorem DefEq_appIn_sound:
  !(L : 'V lib).
  SetLib L ==>
  !env M.
  EnvModel L env M ==>
  !phi Gamma f1 a1 f2 a2 tf SS BB.
  DefEqSem L env M phi Gamma f1 f2 ==>
  InferSem L env M phi Gamma f1 tf ==>
  RedSem L env M phi Gamma tf (Expr_pi SS BB) ==>
  DefEqInSem L env M phi Gamma SS a1 a2 ==>
  DefEqSem L env M phi Gamma (Expr_app f1 a1) (Expr_app f2 a2)
Proof
  rw[DefEqSem_def, DefEqInSem_def] >>
  `?FF D. interp L M phi rho f1 = L.graph FF D /\
         L.Mem (interp L M phi rho a1) D` by metis_tac[DefEq_app_slot] >>
  `?G A. interp L M phi rho f2 = L.graph G A /\
         L.Mem (interp L M phi rho a2) A` by metis_tac[DefEq_app_slot] >>
  `interp L M phi rho f1 <> L.pt /\ interp L M phi rho f2 <> L.pt` by
    metis_tac[fn_ne_pt] >>
  rfs[WellDenoted_app] >>
  `interp L M phi rho f1 = interp L M phi rho f2` by metis_tac[] >>
  rfs[InferSem_def, RedSem_def] >>
  `WellDenoted L M phi rho tf /\ SetLib_IsTy L (interp L M phi rho tf) /\
   L.Mem (interp L M phi rho f1) (interp L M phi rho tf)` by metis_tac[] >>
  `WellDenoted L M phi rho (Expr_pi SS BB) /\
   interp L M phi rho tf = interp L M phi rho (Expr_pi SS BB)` by
    metis_tac[SetLib_IsTy_ne_pt] >>
  `L.Mem (interp L M phi rho f1)
     (L.piSet (interp L M phi rho SS) (\x. interp L M phi (cons x rho) BB))` by
    (irule SetLib_mem_piSet_of_mem_piV >> simp[] >> metis_tac[interp_pi]) >>
  `D = interp L M phi rho SS /\ A = interp L M phi rho SS` by
    metis_tac[sound3_pi_dom] >>
  rfs[WellDenoted_pi] >>
  `interp L M phi rho a1 = interp L M phi rho a2` by metis_tac[] >>
  simp[interp_app]
QED

(* Lean: Fragment.DefEq.proofIrrel_sound  Sound.lean:567 *)
Theorem DefEq_proofIrrel_sound:
  !(L : 'V lib).
  SetLib L ==>
  !env M.
  EnvModel L env M ==>
  !phi lo.
  LevelOracle lo ==>
  !Gamma a ta tta b u.
  InferSem L env M phi Gamma a ta ==>
  InferSem L env M phi Gamma ta tta ==>
  RedSem L env M phi Gamma tta (Expr_sort u) ==>
  lo.eq u Level_zero ==>
  DefEqSem L env M phi Gamma a b
Proof
  rw[DefEqSem_def] >>
  `Level_eval phi u = 0` by metis_tac[eval_eq_of_oracle,Level_eval_zero] >>
  `L.Mem (interp L M phi rho ta) (L.univv 0)` by
    metis_tac[Infer_mem_typeU_of,SetLib_mem_typeU_zero] >>
  rfs[InferSem_def] >> metis_tac[SetLib_eq_pt_of_mem_univ_zero]
QED

(* Lean: Fragment.DefEqIn.of_sound  Sound.lean:586 *)
Theorem DefEqIn_of_sound:
  !(L : 'V lib).
  SetLib L ==>
  !env M.
  EnvModel L env M ==>
  !phi Gamma TT a b.
  DefEqSem L env M phi Gamma a b ==>
  DefEqInSem L env M phi Gamma TT a b
Proof
  rw[DefEqSem_def, DefEqInSem_def] >>
  irule SetLib_IsTy_eq_of_ne_pt >> metis_tac[]
QED

(* Lean: Fragment.DefEqIn.symm_sound  Sound.lean:590 *)
Theorem DefEqIn_symm_sound:
  !(L : 'V lib).
  SetLib L ==>
  !env M.
  EnvModel L env M ==>
  !phi Gamma TT a b.
  DefEqInSem L env M phi Gamma TT a b ==>
  DefEqInSem L env M phi Gamma TT b a
Proof
  rw[DefEqInSem_def] >> metis_tac[]
QED

(* Lean: Fragment.DefEqIn.lam_in_piV  Sound.lean:594 *)
Theorem DefEqIn_lam_in_piV:
  !(L : 'V lib).
  SetLib L ==>
  !env M.
  EnvModel L env M ==>
  !phi rho A b D E.
  L.Mem (interp L M phi rho (Expr_lam A b)) (SetLib_piV L D E) ==>
  interp L M phi rho (Expr_lam A b) <> L.pt ==>
  interp L M phi rho A = D /\
  L.Mem (interp L M phi rho (Expr_lam A b)) (L.piSet D E)
Proof
  rpt strip_tac >>
  `L.Mem (interp L M phi rho (Expr_lam A b)) (L.piSet D E)` by
    metis_tac[SetLib_mem_piSet_of_mem_piV] >>
  `L.graph (\x. L.app (interp L M phi rho (Expr_lam A b)) x) D =
     interp L M phi rho (Expr_lam A b)` by metis_tac[sound3_pi_graph] >>
  `interp L M phi rho (Expr_lam A b) =
     L.graph (\x. interp L M phi (cons x rho) b) (interp L M phi rho A)` by
    (rfs[interp_lam] >> irule SetLib_lamV_eq_graph >> simp[]) >>
  metis_tac[sound3_graph_dom]
QED

Theorem sound3_lam_value[local]:
  SetLib (L:'V lib) ==> L.Mem x (interp L M phi rho A) ==>
  L.app (interp L M phi rho (Expr_lam A b)) x = interp L M phi (cons x rho) b
Proof
  rw[interp_lam] >>
  mp_tac (Q.SPECL [`L:'V lib`,`interp L M phi rho A`,`x`,`\y. interp L M phi (cons y rho) b`]
    SetLib_app_lamV) >> simp[]
QED

Theorem sound3_pi_body_mem[local]:
  !(L:'V lib) f D E x. SetLib L ==> L.Mem f (L.piSet D E) ==> L.Mem x D ==> L.Mem (L.app f x) (E x)
Proof
  rw[SetLib_def] >> metis_tac[]
QED

(* Lean: Fragment.DefEqIn.lam_sound  Sound.lean:605 *)
Theorem DefEqIn_lam_sound:
  !(L : 'V lib).
  SetLib L ==>
  !env M.
  EnvModel L env M ==>
  !phi Gamma TT D E A1 b1 A2 b2.
  RedSem L env M phi Gamma TT (Expr_pi D E) ==>
  DefEqInSem L env M phi (A2 :: Gamma) E b1 b2 ==>
  DefEqInSem L env M phi Gamma TT (Expr_lam A1 b1) (Expr_lam A2 b2)
Proof
  rw[DefEqInSem_def,RedSem_def] >>
  mp_tac (Q.SPECL [`L:'V lib`,`interp L M phi rho TT`,
    `interp L M phi rho (Expr_lam A1 b1)`, `interp L M phi rho (Expr_lam A2 b2)`]
    SetLib_IsTy_eq_of_ne_pt) >> simp[] >> disch_then match_mp_tac >>
  rpt strip_tac >>
  `WellDenoted L M phi rho (Expr_pi D E) /\ interp L M phi rho TT = interp L M phi rho (Expr_pi D E)` by
    metis_tac[SetLib_IsTy_ne_pt] >>
  `L.Mem (interp L M phi rho (Expr_lam A1 b1))
     (SetLib_piV L (interp L M phi rho D) (\x. interp L M phi (cons x rho) E)) /\
   L.Mem (interp L M phi rho (Expr_lam A2 b2))
     (SetLib_piV L (interp L M phi rho D) (\x. interp L M phi (cons x rho) E))` by
    metis_tac[interp_pi] >>
  `interp L M phi rho A1 = interp L M phi rho D /\
   L.Mem (interp L M phi rho (Expr_lam A1 b1))
     (L.piSet (interp L M phi rho D) (\x. interp L M phi (cons x rho) E))` by
    (irule DefEqIn_lam_in_piV >> metis_tac[]) >>
  `interp L M phi rho A2 = interp L M phi rho D /\
   L.Mem (interp L M phi rho (Expr_lam A2 b2))
     (L.piSet (interp L M phi rho D) (\x. interp L M phi (cons x rho) E))` by
    (irule DefEqIn_lam_in_piV >> metis_tac[]) >>
  simp[interp_lam] >> irule SetLib_lamV_congr >> simp[] >> rpt strip_tac >>
  rfs[WellDenoted_pi,WellDenoted_lam] >>
  `Sat L M phi (A2::Gamma) (cons x rho)` by (simp[Sat_cons] >> metis_tac[]) >>
  `L.Mem (interp L M phi (cons x rho) b1) (interp L M phi (cons x rho) E)` by
    (mp_tac (Q.SPECL [`L:'V lib`,`interp L M phi rho (Expr_lam A1 b1)`,`interp L M phi rho D`,
       `\y. interp L M phi (cons y rho) E`,`x`] sound3_pi_body_mem) >>
     simp[sound3_lam_value]) >>
  `L.Mem (interp L M phi (cons x rho) b2) (interp L M phi (cons x rho) E)` by
    (mp_tac (Q.SPECL [`L:'V lib`,`interp L M phi rho (Expr_lam A2 b2)`,`interp L M phi rho D`,
       `\y. interp L M phi (cons y rho) E`,`x`] sound3_pi_body_mem) >>
     simp[sound3_lam_value]) >>
  metis_tac[]
QED
