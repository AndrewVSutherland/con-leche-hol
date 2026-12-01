Theory Frag_Sound_8
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Lib_1 Frag_Lib_2 Frag_Lib_3
  Frag_Lib_4 Frag_Lib_5 Frag_Syntax_1 Frag_Syntax_2 Frag_Interp_1 Frag_Interp_2 Frag_Spec_1 Frag_WellDenoted_1
  Frag_Env_1 Frag_Hygiene_1 Frag_Hygiene_2 Frag_Hygiene_3 Frag_EnvModel_1 Frag_Motive_1 Frag_Tele_1 Frag_Tele_2
  Frag_Tele_3 Frag_Sound_1 Frag_Sound_2 Frag_Sound_3 Frag_Sound_4 Frag_Sound_5 Frag_Sound_6 Frag_Sound_7

(* Lean: Fragment.Red.teleFit_snoc_mem  Sound.lean:1265 *)
Theorem Red_teleFit_snoc_mem:
  !(L : 'V lib).
  SetLib L ==>
  !env M.
  EnvModel L env M ==>
  !phi rho y D BB TT xs.
  TeleFit L M phi rho TT (xs ++ [y]) ==>
  Expr_piResidual TT xs = SOME (Expr_pi D BB) ==>
  L.Mem (interp L M phi rho y) (interp L M phi rho D)
Proof
  gen_tac >> disch_tac >> rpt gen_tac >> disch_tac >> rpt gen_tac >>
  qid_spec_tac `TT` >> qid_spec_tac `xs` >>
  Induct_on `xs` >> rpt gen_tac >> Cases_on `TT` >>
  simp[TeleFit_def, Expr_piResidual_def] >> metis_tac[]
QED
