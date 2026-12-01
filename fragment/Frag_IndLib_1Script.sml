Theory Frag_IndLib_1
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Lib_1 Frag_Lib_2 Frag_Lib_3
  Frag_Lib_4 Frag_Lib_5 Frag_Univ_1 Frag_Univ_2

(* Lean: Fragment.Mono  IndLib.lean:97 *)
Definition Mono_def:
  Mono (Phi : ('a -> bool) -> 'a -> bool) <=>
    !P Q. (!a. P a ==> Q a) ==> !a. Phi P a ==> Phi Q a
End

(* Lean: Fragment.Lfp  IndLib.lean:101 *)
Definition Lfp_def:
  Lfp (Phi : ('a -> bool) -> 'a -> bool) a <=>
    !P. (!b. Phi P b ==> P b) ==> P a
End

(* Lean: Fragment.Lfp.least  IndLib.lean:110 *)
Theorem Lfp_least:
  !Phi P. (!b. Phi P b ==> P b) ==> !a. Lfp Phi a ==> P a
Proof
  rw[Lfp_def] >> first_x_assum drule >> simp[]
QED

(* Lean: Fragment.Lfp.closed  IndLib.lean:114 *)
Theorem Lfp_closed:
  !Phi. Mono Phi ==> !a. Phi (Lfp Phi) a ==> Lfp Phi a
Proof
  rpt strip_tac >>
  PURE_REWRITE_TAC [Lfp_def] >> rpt strip_tac >>
  qpat_x_assum `Mono Phi` (mp_tac o REWRITE_RULE [Mono_def]) >>
  disch_then (qspecl_then [`Lfp Phi`, `P`] mp_tac) >>
  impl_tac >- metis_tac[Lfp_least] >> metis_tac[]
QED

(* Lean: Fragment.Lfp.unfold  IndLib.lean:118 *)
Theorem Lfp_unfold:
  !Phi. Mono Phi ==> !a. Lfp Phi a ==> Phi (Lfp Phi) a
Proof
  rpt strip_tac >>
  qspecl_then [`Phi`, `Phi (Lfp Phi)`] mp_tac Lfp_least >>
  impl_tac
  >- (qpat_assum `Mono Phi` (mp_tac o REWRITE_RULE [Mono_def]) >>
      disch_then (qspecl_then [`Phi (Lfp Phi)`, `Lfp Phi`] mp_tac) >>
      impl_tac >- metis_tac[Lfp_closed] >> simp[]) >>
  disch_then (qspec_then `a` mp_tac) >> simp[]
QED

(* Lean: Fragment.Lfp.induction  IndLib.lean:123 *)
Theorem Lfp_induction:
  !Phi. Mono Phi ==>
    !P. (!b. Phi (\c. Lfp Phi c /\ P c) b ==> P b) ==>
      !a. Lfp Phi a ==> P a
Proof
  rpt strip_tac >>
  qspecl_then [`Phi`, `\c. Lfp Phi c /\ P c`] mp_tac Lfp_least >>
  impl_tac
  >- (BETA_TAC >> rpt strip_tac
      >- (irule Lfp_closed >> simp[] >>
          qpat_x_assum `Mono Phi` (mp_tac o REWRITE_RULE [Mono_def]) >>
          disch_then (qspecl_then [`\c. Lfp Phi c /\ P c`, `Lfp Phi`] mp_tac) >>
          simp[] >> disch_then (qspec_then `b` mp_tac) >> simp[]) >>
      first_x_assum irule >> first_assum ACCEPT_TAC) >>
  disch_then (qspec_then `a` mp_tac) >> simp[]
QED
