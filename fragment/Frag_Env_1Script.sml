Theory Frag_Env_1
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Syntax_1 Frag_Syntax_2
  Frag_Spec_1

(* Lean: Fragment.Env.find?_add  Env.lean:135 *)
Theorem Env_findQ_add:
  !env n m ci.
    Env_findQ (Env_add env n ci) m =
    (if m = n then SOME ci else Env_findQ env m)
Proof
  simp[Env_findQ_def, Env_add_def, ALOOKUP_def] >>
  metis_tac[]
QED
