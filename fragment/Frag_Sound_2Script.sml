Theory Frag_Sound_2
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Lib_1 Frag_Lib_2 Frag_Lib_3
  Frag_Lib_4 Frag_Lib_5 Frag_Syntax_1 Frag_Syntax_2 Frag_Interp_1 Frag_Interp_2 Frag_Spec_1 Frag_WellDenoted_1
  Frag_Env_1 Frag_Hygiene_1 Frag_Hygiene_2 Frag_Hygiene_3 Frag_EnvModel_1 Frag_Motive_1 Frag_Tele_1 Frag_Tele_2
  Frag_Tele_3 Frag_Sound_1

(* Lean: Fragment.DefEq.pi_sound  Sound.lean:174 *)
Theorem DefEq_pi_sound:
  !(L : 'V lib).
  SetLib L ==>
  !env M.
  EnvModel L env M ==>
  !phi Gamma A1 B1 A2 B2.
  DefEqSem L env M phi Gamma A1 A2 ==>
  DefEqSem L env M phi (A2 :: Gamma) B1 B2 ==>
  DefEqSem L env M phi Gamma (Expr_pi A1 B1) (Expr_pi A2 B2)
Proof
  rw[DefEqSem_def, WellDenoted_pi, interp_pi] >>
  `interp L M phi rho A1 = interp L M phi rho A2` by metis_tac[SetLib_IsTy_ne_pt] >>
  simp[] >> irule SetLib_piV_congr >> simp[] >> rpt strip_tac >>
  `Sat L M phi (A2 :: Gamma) (cons x rho)` by simp[Sat_cons] >>
  metis_tac[SetLib_IsTy_ne_pt]
QED

(* Lean: Fragment.DefEq.lam_sound  Sound.lean:193 *)
Theorem DefEq_lam_sound:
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
  DefEqSem L env M phi Gamma (Expr_lam A1 b1) (Expr_lam A2 b2)
Proof
  rw[DefEqSem_def, InferSem_def, WellDenoted_lam, interp_lam] >>
  `interp L M phi rho A1 = interp L M phi rho A2` by metis_tac[SetLib_IsTy_ne_pt] >>
  simp[] >> irule SetLib_lamV_congr >> simp[] >> rpt strip_tac >>
  `Sat L M phi (A2 :: Gamma) (cons x rho)` by simp[Sat_cons] >>
  `WellDenoted L M phi (cons x rho) b1 /\
   WellDenoted L M phi (cons x rho) t1 /\
   SetLib_IsTy L (interp L M phi (cons x rho) t1) /\
   L.Mem (interp L M phi (cons x rho) b1) (interp L M phi (cons x rho) t1)`
    by metis_tac[] >>
  `WellDenoted L M phi (cons x rho) b2 /\
   WellDenoted L M phi (cons x rho) t2 /\
   SetLib_IsTy L (interp L M phi (cons x rho) t2) /\
   L.Mem (interp L M phi (cons x rho) b2) (interp L M phi (cons x rho) t2)`
    by metis_tac[] >>
  `interp L M phi (cons x rho) t1 = interp L M phi (cons x rho) t2` by metis_tac[SetLib_IsTy_ne_pt] >>
  `interp L M phi (cons x rho) b1 <> L.pt ==>
   interp L M phi (cons x rho) b2 <> L.pt ==>
   interp L M phi (cons x rho) b1 = interp L M phi (cons x rho) b2` by metis_tac[] >>
  metis_tac[SetLib_IsTy_eq_of_ne_pt]
QED

(* Lean: Fragment.DefEq.app_slot  Sound.lean:215 *)
Theorem DefEq_app_slot:
  !(L : 'V lib).
  SetLib L ==>
  !env M.
  EnvModel L env M ==>
  !phi f a rho.
  WellDenoted L M phi rho (Expr_app f a) ==>
  interp L M phi rho (Expr_app f a) <> L.pt ==>
  ?FF A.
  interp L M phi rho f = L.graph FF A /\
  SetLib_IsTy L A /\
  L.Mem (interp L M phi rho a) A
Proof
  rw[WellDenoted_app, SetLib_AppliesTo_def] >>
  metis_tac[fn_ne_pt]
QED

(* Lean: Fragment.DefEq.app_sound  Sound.lean:225 *)
Theorem DefEq_app_sound:
  !(L : 'V lib).
  SetLib L ==>
  !env M.
  EnvModel L env M ==>
  !phi Gamma f1 a1 f2 a2.
  DefEqSem L env M phi Gamma f1 f2 ==>
  DefEqSem L env M phi Gamma a1 a2 ==>
  DefEqSem L env M phi Gamma (Expr_app f1 a1) (Expr_app f2 a2)
Proof
  rw[DefEqSem_def] >>
  `?FF A. interp L M phi rho f1 = L.graph FF A /\
          SetLib_IsTy L A /\ L.Mem (interp L M phi rho a1) A`
    by metis_tac[DefEq_app_slot] >>
  `?GG B. interp L M phi rho f2 = L.graph GG B /\
          SetLib_IsTy L B /\ L.Mem (interp L M phi rho a2) B`
    by metis_tac[DefEq_app_slot] >>
  `interp L M phi rho f1 = interp L M phi rho f2` by metis_tac[fn_ne_pt, WellDenoted_app] >>
  `A = B` by (fs[SetLib_def] >> metis_tac[]) >>
  `interp L M phi rho a1 <> L.pt ==> interp L M phi rho a2 <> L.pt ==>
   interp L M phi rho a1 = interp L M phi rho a2` by metis_tac[WellDenoted_app] >>
  `interp L M phi rho a1 = interp L M phi rho a2` by metis_tac[SetLib_IsTy_eq_of_ne_pt] >>
  metis_tac[interp_app]
QED

(* Lean: Fragment.Infer.bvar_sound  Sound.lean:253 *)
Theorem Infer_bvar_sound:
  !(L : 'V lib).
  SetLib L ==>
  !env M.
  EnvModel L env M ==>
  !phi Gamma i A.
  oEL i Gamma = SOME A ==>
  InferSem L env M phi Gamma (Expr_bvar i) (Expr_liftN (i + 1) A 0)
Proof
  rw[InferSem_def, WellDenoted_bvar, WellDenoted_liftN, interp_liftN, interp_bvar] >>
  metis_tac[Sat_get]
QED

(* Lean: Fragment.Infer.sort_sound  Sound.lean:262 *)
Theorem Infer_sort_sound:
  !(L : 'V lib).
  SetLib L ==>
  !env M.
  EnvModel L env M ==>
  !phi Gamma u. InferSem L env M phi Gamma (Expr_sort u) (Expr_sort (Level_succ u))
Proof
  rw[InferSem_def, WellDenoted_sort, interp_sort, Level_eval_def, SetLib_IsTy_def,
     SetLib_strict_typeU, SetLib_typeU_mem_typeU_succ]
QED

(* Lean: Fragment.Infer.const_sound  Sound.lean:267 *)
Theorem Infer_const_sound:
  !(L : 'V lib).
  SetLib L ==>
  !env M.
  EnvModel L env M ==>
  !phi Gamma c ls ci.
  Env_findQ env c = SOME ci ==>
  LENGTH ls = LENGTH ci.lparams ==>
  InferSem L env M phi Gamma (Expr_const c ls) (Expr_instL ci.lparams ls ci.type)
Proof
  rw[InferSem_def, WellDenoted_const, interp_const] >>
  fs[EnvModel_def] >> metis_tac[]
QED

(* Lean: Fragment.Infer.mem_typeU_of  Sound.lean:274 *)
Theorem Infer_mem_typeU_of:
  !(L : 'V lib).
  SetLib L ==>
  !env M.
  EnvModel L env M ==>
  !phi Gamma A s u rho.
  InferSem L env M phi Gamma A s ==>
  RedSem L env M phi Gamma s (Expr_sort u) ==>
  Sat L M phi Gamma rho ==>
  WellDenoted L M phi rho A /\
  L.Mem (interp L M phi rho A) (SetLib_typeU L (Level_eval phi u))
Proof
  rw[InferSem_def, RedSem_def, interp_sort] >> metis_tac[SetLib_IsTy_ne_pt]
QED

(* Lean: Fragment.Infer.pi_sound  Sound.lean:283 *)
Theorem Infer_pi_sound:
  !(L : 'V lib).
  SetLib L ==>
  !env M.
  EnvModel L env M ==>
  !phi Gamma A BB s t u v.
  InferSem L env M phi Gamma A s ==>
  RedSem L env M phi Gamma s (Expr_sort u) ==>
  InferSem L env M phi (A :: Gamma) BB t ==>
  RedSem L env M phi (A :: Gamma) t (Expr_sort v) ==>
  InferSem L env M phi Gamma (Expr_pi A BB) (Expr_sort (Level_imax u v))
Proof
  rpt (gen_tac ORELSE disch_tac) >> simp[InferSem_def] >>
  rpt (gen_tac ORELSE disch_tac) >>
  `WellDenoted L M phi rho A /\
   L.Mem (interp L M phi rho A) (SetLib_typeU L (Level_eval phi u))`
    by metis_tac[Infer_mem_typeU_of] >>
  `SetLib_IsTy L (interp L M phi rho A)` by metis_tac[SetLib_IsTy_of_mem_typeU] >>
  `!x. L.Mem x (interp L M phi rho A) ==>
       WellDenoted L M phi (cons x rho) BB /\
       L.Mem (interp L M phi (cons x rho) BB) (SetLib_typeU L (Level_eval phi v))` by
    (rpt strip_tac >> `Sat L M phi (A :: Gamma) (cons x rho)` by simp[Sat_cons] >>
     metis_tac[Infer_mem_typeU_of]) >>
  simp[WellDenoted_sort, WellDenoted_pi, interp_sort, interp_pi, Level_eval_imax] >>
  rpt conj_tac >- metis_tac[SetLib_IsTy_of_mem_typeU] >-
    simp[SetLib_IsTy_def, SetLib_strict_typeU] >>
  irule SetLib_piV_mem_typeU >> simp[] >> metis_tac[]
QED

(* Lean: Fragment.Infer.lam_sound  Sound.lean:299 *)
Theorem Infer_lam_sound:
  !(L : 'V lib).
  SetLib L ==>
  !env M.
  EnvModel L env M ==>
  !phi Gamma A b s bt u.
  InferSem L env M phi Gamma A s ==>
  RedSem L env M phi Gamma s (Expr_sort u) ==>
  InferSem L env M phi (A :: Gamma) b bt ==>
  InferSem L env M phi Gamma (Expr_lam A b) (Expr_pi A bt)
Proof
  rpt (gen_tac ORELSE disch_tac) >> simp[InferSem_def] >>
  rpt (gen_tac ORELSE disch_tac) >>
  `WellDenoted L M phi rho A /\
   L.Mem (interp L M phi rho A) (SetLib_typeU L (Level_eval phi u))`
    by metis_tac[Infer_mem_typeU_of] >>
  `SetLib_IsTy L (interp L M phi rho A)` by metis_tac[SetLib_IsTy_of_mem_typeU] >>
  `!x. L.Mem x (interp L M phi rho A) ==>
       WellDenoted L M phi (cons x rho) b /\ WellDenoted L M phi (cons x rho) bt /\
       SetLib_IsTy L (interp L M phi (cons x rho) bt) /\
       L.Mem (interp L M phi (cons x rho) b) (interp L M phi (cons x rho) bt)` by
    (rpt strip_tac >> `Sat L M phi (A :: Gamma) (cons x rho)` by simp[Sat_cons] >>
     fs[InferSem_def] >> metis_tac[]) >>
  simp[WellDenoted_lam, WellDenoted_pi, interp_lam, interp_pi, SetLib_IsTy_piV] >>
  irule SetLib_lamV_mem >> simp[] >> metis_tac[]
QED

(* Lean: Fragment.Infer.app_sound  Sound.lean:321 *)
Theorem Infer_app_sound:
  !(L : 'V lib).
  SetLib L ==>
  !env M.
  EnvModel L env M ==>
  !phi Gamma f a tf A BB ta.
  InferSem L env M phi Gamma f tf ==>
  RedSem L env M phi Gamma tf (Expr_pi A BB) ==>
  InferSem L env M phi Gamma a ta ==>
  DefEqSem L env M phi Gamma ta A ==>
  InferSem L env M phi Gamma (Expr_app f a) (Expr_inst BB a 0)
Proof
  rpt (gen_tac ORELSE disch_tac) >> simp[InferSem_def] >>
  rpt (gen_tac ORELSE disch_tac) >> fs[InferSem_def, RedSem_def, DefEqSem_def] >>
  `WellDenoted L M phi rho f /\ WellDenoted L M phi rho tf /\
   SetLib_IsTy L (interp L M phi rho tf) /\
   L.Mem (interp L M phi rho f) (interp L M phi rho tf)` by metis_tac[] >>
  `WellDenoted L M phi rho (Expr_pi A BB) /\
   interp L M phi rho tf = interp L M phi rho (Expr_pi A BB)` by metis_tac[SetLib_IsTy_ne_pt] >>
  `WellDenoted L M phi rho a /\ WellDenoted L M phi rho ta /\
   SetLib_IsTy L (interp L M phi rho ta) /\
   L.Mem (interp L M phi rho a) (interp L M phi rho ta)` by metis_tac[] >>
  `WellDenoted L M phi rho A /\ SetLib_IsTy L (interp L M phi rho A) /\
   (!x. L.Mem x (interp L M phi rho A) ==> WellDenoted L M phi (cons x rho) BB) /\
   (!x. L.Mem x (interp L M phi rho A) ==> SetLib_IsTy L (interp L M phi (cons x rho) BB))`
    by metis_tac[WellDenoted_pi] >>
  `interp L M phi rho ta = interp L M phi rho A` by metis_tac[SetLib_IsTy_ne_pt] >>
  `L.Mem (interp L M phi rho a) (interp L M phi rho A)` by metis_tac[] >>
  `L.Mem (interp L M phi rho f)
    (SetLib_piV L (interp L M phi rho A) (\x. interp L M phi (cons x rho) BB))`
    by (`interp L M phi rho tf =
           SetLib_piV L (interp L M phi rho A) (\x. interp L M phi (cons x rho) BB)`
          by metis_tac[interp_pi] >> metis_tac[]) >>
  simp[WellDenoted_app, WellDenoted_inst0, interp_inst0, interp_app] >>
  rpt conj_tac
  >- metis_tac[SetLib_appliesTo_of_mem_piR, SetLib_piV_def] >>
  drule_all SetLib_app_mem_piV >> simp[]
QED

(* Lean: Fragment.Infer.letE_sound  Sound.lean:341 *)
Theorem Infer_letE_sound:
  !(L : 'V lib).
  SetLib L ==>
  !env M.
  EnvModel L env M ==>
  !phi Gamma TT v b s tv BB u.
  InferSem L env M phi Gamma TT s ==>
  RedSem L env M phi Gamma s (Expr_sort u) ==>
  InferSem L env M phi Gamma v tv ==>
  DefEqSem L env M phi Gamma tv TT ==>
  InferSem L env M phi Gamma (Expr_inst b v 0) BB ==>
  InferSem L env M phi Gamma (Expr_letE TT v b) BB
Proof
  rw[InferSem_def, WellDenoted_letE, interp_zeta] >>
  `WellDenoted L M phi rho v` by metis_tac[] >>
  fs[GSYM WellDenoted_inst0] >> metis_tac[]
QED

(* Lean: Fragment.DefEq.eta_sound  Sound.lean:381 *)
Theorem DefEq_eta_sound:
  !(L : 'V lib).
  SetLib L ==>
  !env M.
  EnvModel L env M ==>
  !phi Gamma A1 b1 b tb A2 BB t1.
  (!rho.
    Sat L M phi Gamma rho ==>
    WellDenoted L M phi rho b ==>
    interp L M phi rho b <> L.pt ==>
    WellDenoted L M phi rho tb /\
    SetLib_IsTy L (interp L M phi rho tb) /\
    L.Mem (interp L M phi rho b) (interp L M phi rho tb)) ==>
  RedSem L env M phi Gamma tb (Expr_pi A2 BB) ==>
  DefEqSem L env M phi Gamma A2 A1 ==>
  DefEqSem L env M phi (A1 :: Gamma) b1 (Expr_app (Expr_liftN 1 b 0) (Expr_bvar 0)) ==>
  InferSem L env M phi (A1 :: Gamma) b1 t1 ==>
  DefEqSem L env M phi (A1 :: Gamma) t1 BB ==>
  DefEqSem L env M phi Gamma (Expr_lam A1 b1) b
Proof
  rw[DefEqSem_def, RedSem_def, InferSem_def] >>
  `WellDenoted L M phi rho tb /\ SetLib_IsTy L (interp L M phi rho tb) /\
   L.Mem (interp L M phi rho b) (interp L M phi rho tb)` by metis_tac[] >>
  `WellDenoted L M phi rho (Expr_pi A2 BB) /\
   interp L M phi rho tb = interp L M phi rho (Expr_pi A2 BB)` by metis_tac[SetLib_IsTy_ne_pt] >>
  `WellDenoted L M phi rho A1 /\ SetLib_IsTy L (interp L M phi rho A1)`
    by metis_tac[WellDenoted_lam] >>
  `WellDenoted L M phi rho A2 /\ SetLib_IsTy L (interp L M phi rho A2) /\
   (!x. L.Mem x (interp L M phi rho A2) ==> WellDenoted L M phi (cons x rho) BB) /\
   (!x. L.Mem x (interp L M phi rho A2) ==> SetLib_IsTy L (interp L M phi (cons x rho) BB))`
    by metis_tac[WellDenoted_pi] >>
  `L.Mem (interp L M phi rho b)
    (SetLib_piV L (interp L M phi rho A2) (\x. interp L M phi (cons x rho) BB))`
    by (simp[GSYM interp_pi] >> metis_tac[]) >>
  `interp L M phi rho A1 = interp L M phi rho A2` by metis_tac[SetLib_IsTy_ne_pt] >>
  `!x. shiftE 1 0 (cons x rho) = rho` by simp[shiftE_def, FUN_EQ_THM, GSYM ADD1, cons_def] >>
  `!x. L.Mem x (interp L M phi rho A1) ==>
       interp L M phi (cons x rho) b1 = L.app (interp L M phi rho b) x` by
    (rpt strip_tac >>
     `Sat L M phi (A1 :: Gamma) (cons x rho)` by simp[Sat_cons] >>
     `L.Mem x (interp L M phi rho A2)` by metis_tac[] >>
     `WellDenoted L M phi (cons x rho) (Expr_app (Expr_liftN 1 b 0) (Expr_bvar 0))` by
       (simp[WellDenoted_app, WellDenoted_liftN, WellDenoted_bvar, interp_liftN, interp_bvar, cons_zero] >>
        metis_tac[SetLib_appliesTo_of_mem_piR, SetLib_piV_def]) >>
     `WellDenoted L M phi (cons x rho) b1 /\ WellDenoted L M phi (cons x rho) t1 /\
      SetLib_IsTy L (interp L M phi (cons x rho) t1) /\
      L.Mem (interp L M phi (cons x rho) b1) (interp L M phi (cons x rho) t1)` by metis_tac[] >>
     `SetLib_IsTy L (interp L M phi (cons x rho) BB) /\
      WellDenoted L M phi (cons x rho) BB` by metis_tac[] >>
     `interp L M phi (cons x rho) t1 = interp L M phi (cons x rho) BB`
       by metis_tac[SetLib_IsTy_ne_pt] >>
     `L.Mem (L.app (interp L M phi rho b) x) (interp L M phi (cons x rho) BB)` by
       (drule_all SetLib_app_mem_piV >> simp[]) >>
     `interp L M phi (cons x rho) (Expr_app (Expr_liftN 1 b 0) (Expr_bvar 0)) =
       L.app (interp L M phi rho b) x` by simp[interp_app, interp_liftN, interp_bvar, cons_zero] >>
     `interp L M phi (cons x rho) b1 <> L.pt ==> L.app (interp L M phi rho b) x <> L.pt ==>
       interp L M phi (cons x rho) b1 = L.app (interp L M phi rho b) x` by metis_tac[] >>
     metis_tac[SetLib_IsTy_eq_of_ne_pt]) >>
  `SetLib_lamV L (interp L M phi rho A1) (\x. interp L M phi (cons x rho) b1) =
   SetLib_lamV L (interp L M phi rho A1) (\x. L.app (interp L M phi rho b) x)` by
    (irule SetLib_lamV_congr >> simp[]) >>
  `SetLib_lamV L (interp L M phi rho A2) (\x. L.app (interp L M phi rho b) x) =
   interp L M phi rho b` by (drule_then drule SetLib_lamV_eta >> simp[]) >>
  metis_tac[interp_lam]
QED

(* Lean: Fragment.DefEq.exists_ne_pt_of_lamV  Sound.lean:427 *)
Theorem DefEq_exists_ne_pt_of_lamV:
  !(L : 'V lib).
  SetLib L ==>
  !A FF.
  SetLib_lamV L A FF <> L.pt ==>
  ?x.
  L.Mem x A /\
  FF x <> L.pt
Proof
  rpt strip_tac >> CCONTR_TAC >> fs[] >>
  `!x. L.Mem x A ==> FF x = L.pt` by metis_tac[] >>
  metis_tac[SetLib_lamV_eq_pt]
QED
