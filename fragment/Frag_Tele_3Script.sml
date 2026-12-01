Theory Frag_Tele_3
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Lib_1 Frag_Lib_2 Frag_Lib_3
  Frag_Lib_4 Frag_Lib_5 Frag_Syntax_1 Frag_Syntax_2 Frag_Interp_1 Frag_Interp_2 Frag_Spec_1 Frag_WellDenoted_1
  Frag_Env_1 Frag_EnvModel_1 Frag_Tele_1 Frag_Tele_2

(* Lean: Fragment.teleFitV_snoc  Tele.lean:401 *)
Theorem teleFitV_snoc:
  !L. SetLib L ==> !M phi vs v TT rho.
    TeleFitV L M phi rho TT (vs ++ [v]) ==>
    ?A B rho'. piBodyV rho TT vs = SOME (Expr_pi A B, rho') /\
                TeleFitV L M phi rho TT vs /\ L.Mem v (interp L M phi rho' A)
Proof
  gen_tac >> disch_tac >> rpt gen_tac >>
  qid_spec_tac `rho` >> qid_spec_tac `TT` >> qid_spec_tac `vs` >>
  Induct >> rpt gen_tac >> Cases_on `TT` >>
  simp[TeleFitV_def, piBodyV_def] >> metis_tac[]
QED
