Theory Frag_LfpSet_1
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Lib_1 Frag_Lib_2 Frag_Lib_3
  Frag_Lib_4 Frag_Lib_5 Frag_Univ_1 Frag_Univ_2

(* Lean: Fragment.InUniv  LfpSet.lean:52 *)
Definition InUniv_def:
  InUniv (L : 'V lib) n (WW : 'i -> 'V) <=>
    !i. L.Mem (WW i) (L.univv n)
End

(* Lean: Fragment.FamLe  LfpSet.lean:56 *)
Definition FamLe_def:
  FamLe (L : 'V lib) (WW : 'i -> 'V) WW' <=>
    !i. SetLib_Sub L (WW i) (WW' i)
End

(* Lean: Fragment.IsClosedFam  LfpSet.lean:64 *)
Definition IsClosedFam_def:
  IsClosedFam (L : 'V lib) n phi (WW : 'i -> 'V) <=>
    InUniv L n WW /\ FamLe L (phi WW) WW
End

(* Lean: Fragment.MonoFam  LfpSet.lean:69 *)
Definition MonoFam_def:
  MonoFam (L : 'V lib) n (phi : ('i -> 'V) -> 'i -> 'V) <=>
    !WW WW'. InUniv L n WW ==> InUniv L n WW' ==>
      FamLe L WW WW' ==> FamLe L (phi WW) (phi WW')
End

(* Lean: Fragment.MapsFam  LfpSet.lean:74 *)
Definition MapsFam_def:
  MapsFam (L : 'V lib) n (phi : ('i -> 'V) -> 'i -> 'V) <=>
    !WW. InUniv L n WW ==> InUniv L n (phi WW)
End

(* Lean: Fragment.lfpFamSet  LfpSet.lean:82 *)
Definition lfpFamSet_def:
  lfpFamSet (L : 'V lib) n (phi : ('i -> 'V) -> 'i -> 'V) =
    if (?X. IsClosedFam L n phi X) then
      (\i. L.sep ((@X. IsClosedFam L n phi X) i)
                   (\x. !X. IsClosedFam L n phi X ==> L.Mem x (X i)))
    else (\i. UnivLib_empty L)
End

Theorem lfp_setlib[local]:
  !L. UnivLib L ==> SetLib L
Proof
  simp[UnivLib_def]
QED

Theorem lfp_mem_sep[local]:
  !L A P x. UnivLib L ==> (L.Mem x (L.sep A P) <=> L.Mem x A /\ P x)
Proof
  rpt gen_tac >> disch_then (mp_tac o MATCH_MP lfp_setlib) >> simp[SetLib_def]
QED

Theorem lfp_sep_mem_univ[local]:
  !L n A P. UnivLib L ==> L.Mem A (L.univv n) ==>
    L.Mem (L.sep A P) (L.univv n)
Proof
  rpt gen_tac >> disch_then (mp_tac o MATCH_MP lfp_setlib) >> simp[SetLib_def]
QED

Theorem lfp_mem_one[local]:
  !L x. UnivLib L ==> (L.Mem x L.one <=> x = L.pt)
Proof
  rpt gen_tac >> disch_then (mp_tac o MATCH_MP lfp_setlib) >> simp[SetLib_def]
QED

Theorem lfp_mem_univ_zero[local]:
  !L A. UnivLib L ==> (L.Mem A (L.univv 0) <=> !x. L.Mem x A ==> x = L.pt)
Proof
  rpt gen_tac >> disch_then (mp_tac o MATCH_MP lfp_setlib) >> simp[SetLib_def]
QED

Theorem lfp_one_mem_univ_zero[local]:
  !L. UnivLib L ==> L.Mem L.one (L.univv 0)
Proof
  simp[lfp_mem_univ_zero, lfp_mem_one]
QED

Theorem lfp_univ_cumul[local]:
  !L m n x. UnivLib L ==> m <= n ==>
    L.Mem x (L.univv m) ==> L.Mem x (L.univv n)
Proof
  rpt gen_tac >> disch_then (mp_tac o MATCH_MP lfp_setlib) >>
  rewrite_tac[SetLib_def] >> rpt strip_tac >>
  qpat_x_assum `!m n x. m <= n ==> _` (mp_tac o Q.SPECL [`m`, `n`, `x`]) >>
  simp[]
QED

Theorem lfp_empty_mem_univ[local]:
  !L n. UnivLib L ==> L.Mem (UnivLib_empty L) (L.univv n)
Proof
  rw[UnivLib_empty_def] >> irule lfp_sep_mem_univ >> simp[] >>
  mp_tac (Q.SPECL [`L`, `0`, `n`, `L.one`] lfp_univ_cumul) >>
  simp[lfp_one_mem_univ_zero]
QED

(* Lean: Fragment.lfpFamSet_of_not  LfpSet.lean:95 *)
Theorem lfpFamSet_of_not:
  !L n phi. UnivLib L ==> ~(?X. IsClosedFam L n phi X) ==>
    lfpFamSet L n phi = (\i. UnivLib_empty L)
Proof
  simp[lfpFamSet_def]
QED

(* Lean: Fragment.mem_lfpFamSet  LfpSet.lean:99 *)
Theorem mem_lfpFamSet:
  !L n phi. UnivLib L ==> (?X. IsClosedFam L n phi X) ==>
    !i x. L.Mem x (lfpFamSet L n phi i) <=>
      !X. IsClosedFam L n phi X ==> L.Mem x (X i)
Proof
  rpt gen_tac >> disch_tac >> disch_tac >>
  `IsClosedFam L n phi (@X. IsClosedFam L n phi X)` by
    (first_assum (ACCEPT_TAC o SELECT_RULE)) >>
  simp[lfpFamSet_def, lfp_mem_sep] >> metis_tac[]
QED

(* Lean: Fragment.lfpFamSet_least  LfpSet.lean:106 *)
Theorem lfpFamSet_least:
  !L n phi X. UnivLib L ==> IsClosedFam L n phi X ==>
    FamLe L (lfpFamSet L n phi) X
Proof
  rw[FamLe_def, SetLib_Sub_def] >>
  `?Y. IsClosedFam L n phi Y` by metis_tac[] >>
  metis_tac[mem_lfpFamSet]
QED

(* Lean: Fragment.lfpFamSet_mem  LfpSet.lean:111 *)
Theorem lfpFamSet_mem:
  !L n phi. UnivLib L ==> InUniv L n (lfpFamSet L n phi)
Proof
  rw[InUniv_def] >> Cases_on `?X. IsClosedFam L n phi X` >>
  simp[lfpFamSet_def, lfp_empty_mem_univ] >>
  irule lfp_sep_mem_univ >> simp[] >>
  `IsClosedFam L n phi (@X. IsClosedFam L n phi X)` by
    (first_assum (ACCEPT_TAC o SELECT_RULE)) >>
  fs[IsClosedFam_def, InUniv_def]
QED

(* Lean: Fragment.lfpFamSet_closed  LfpSet.lean:121 *)
Theorem lfpFamSet_closed:
  !L n phi. UnivLib L ==> (?X. IsClosedFam L n phi X) ==> MonoFam L n phi ==>
    FamLe L (phi (lfpFamSet L n phi)) (lfpFamSet L n phi)
Proof
  rpt gen_tac >> disch_tac >> disch_tac >> disch_tac >>
  pure_rewrite_tac[FamLe_def, SetLib_Sub_def] >> rpt gen_tac >> disch_tac >>
  simp[mem_lfpFamSet] >> rpt strip_tac >>
  `FamLe L (lfpFamSet L n phi) X` by metis_tac[lfpFamSet_least] >>
  `InUniv L n (lfpFamSet L n phi)` by metis_tac[lfpFamSet_mem] >>
  `InUniv L n X /\ FamLe L (phi X) X` by fs[IsClosedFam_def] >>
  `FamLe L (phi (lfpFamSet L n phi)) (phi X)` by
    (qpat_x_assum `MonoFam L n phi`
       (mp_tac o Q.SPECL [`lfpFamSet L n phi`, `X`] o REWRITE_RULE [MonoFam_def]) >>
     simp[]) >>
  fs[FamLe_def, SetLib_Sub_def] >> metis_tac[]
QED

(* Lean: Fragment.lfpFamSet_fixed  LfpSet.lean:130 *)
Theorem lfpFamSet_fixed:
  !L n phi. UnivLib L ==> (?X. IsClosedFam L n phi X) ==>
    MonoFam L n phi ==> MapsFam L n phi ==>
    FamLe L (lfpFamSet L n phi) (phi (lfpFamSet L n phi))
Proof
  rpt gen_tac >> disch_tac >> disch_tac >> disch_tac >> disch_tac >>
  irule lfpFamSet_least >> simp[IsClosedFam_def] >>
  `InUniv L n (lfpFamSet L n phi)` by metis_tac[lfpFamSet_mem] >>
  `InUniv L n (phi (lfpFamSet L n phi))` by metis_tac[MapsFam_def] >>
  `FamLe L (phi (lfpFamSet L n phi)) (lfpFamSet L n phi)` by
    metis_tac[lfpFamSet_closed] >>
  qpat_x_assum `MonoFam L n phi`
    (mp_tac o Q.SPECL [`phi (lfpFamSet L n phi)`, `lfpFamSet L n phi`] o
      REWRITE_RULE [MonoFam_def]) >> simp[]
QED

Theorem lfp_ext[local]:
  !L A B. UnivLib L ==> (!x. L.Mem x A <=> L.Mem x B) ==> A = B
Proof
  rpt gen_tac >> disch_then (mp_tac o MATCH_MP lfp_setlib) >> simp[SetLib_def]
QED

(* Lean: Fragment.lfpFamSet_eq  LfpSet.lean:137 *)
Theorem lfpFamSet_eq:
  !L n phi. UnivLib L ==> (?X. IsClosedFam L n phi X) ==>
    MonoFam L n phi ==> MapsFam L n phi ==>
    !i. phi (lfpFamSet L n phi) i = lfpFamSet L n phi i
Proof
  rpt gen_tac >> disch_tac >> disch_tac >> disch_tac >> disch_tac >> gen_tac >>
  `FamLe L (phi (lfpFamSet L n phi)) (lfpFamSet L n phi)` by
    metis_tac[lfpFamSet_closed] >>
  `FamLe L (lfpFamSet L n phi) (phi (lfpFamSet L n phi))` by
    metis_tac[lfpFamSet_fixed] >>
  irule lfp_ext >> qexists_tac `L` >>
  fs[FamLe_def, SetLib_Sub_def] >> metis_tac[]
QED

(* Lean: Fragment.sepFam  LfpSet.lean:143 *)
Definition sepFam_def:
  sepFam (L : 'V lib) n (phi : ('i -> 'V) -> 'i -> 'V) P =
    (\i. L.sep (lfpFamSet L n phi i) (P i))
End

(* Lean: Fragment.sepFam_mem  LfpSet.lean:148 *)
Theorem sepFam_mem:
  !L n phi P. UnivLib L ==> InUniv L n (sepFam L n phi P)
Proof
  rw[InUniv_def, sepFam_def] >> irule lfp_sep_mem_univ >>
  simp[GSYM InUniv_def, lfpFamSet_mem] >> metis_tac[lfpFamSet_mem, InUniv_def]
QED

(* Lean: Fragment.sepFam_le  LfpSet.lean:151 *)
Theorem sepFam_le:
  !L n phi P. UnivLib L ==> FamLe L (sepFam L n phi P) (lfpFamSet L n phi)
Proof
  simp[FamLe_def, SetLib_Sub_def, sepFam_def, lfp_mem_sep]
QED

Theorem lfp_mem_sepFam[local]:
  !L n phi P i x. UnivLib L ==>
    (L.Mem x (sepFam L n phi P i) <=> L.Mem x (lfpFamSet L n phi i) /\ P i x)
Proof
  simp[sepFam_def, lfp_mem_sep]
QED

(* Lean: Fragment.lfpFamSet_induction  LfpSet.lean:154 *)
Theorem lfpFamSet_induction:
  !L n phi. UnivLib L ==> (?X. IsClosedFam L n phi X) ==> MonoFam L n phi ==>
    !P. (!i x. L.Mem x (phi (sepFam L n phi P) i) ==> P i x) ==>
      !i x. L.Mem x (lfpFamSet L n phi i) ==> P i x
Proof
  rpt gen_tac >> disch_tac >> disch_tac >> disch_tac >>
  gen_tac >> disch_tac >> rpt gen_tac >> disch_tac >>
  `InUniv L n (sepFam L n phi P)` by simp[sepFam_mem] >>
  `InUniv L n (lfpFamSet L n phi)` by simp[lfpFamSet_mem] >>
  `FamLe L (sepFam L n phi P) (lfpFamSet L n phi)` by simp[sepFam_le] >>
  `FamLe L (phi (sepFam L n phi P)) (phi (lfpFamSet L n phi))` by
    (qpat_x_assum `MonoFam L n phi`
       (mp_tac o Q.SPECL [`sepFam L n phi P`, `lfpFamSet L n phi`] o
         REWRITE_RULE [MonoFam_def]) >> simp[]) >>
  `FamLe L (phi (lfpFamSet L n phi)) (lfpFamSet L n phi)` by
    metis_tac[lfpFamSet_closed] >>
  `IsClosedFam L n phi (sepFam L n phi P)` by
    (simp[IsClosedFam_def, FamLe_def, SetLib_Sub_def, lfp_mem_sepFam] >>
     fs[FamLe_def, SetLib_Sub_def] >> metis_tac[]) >>
  `FamLe L (lfpFamSet L n phi) (sepFam L n phi P)` by metis_tac[lfpFamSet_least] >>
  `L.Mem x (sepFam L n phi P i)` by metis_tac[FamLe_def, SetLib_Sub_def] >>
  metis_tac[lfp_mem_sepFam]
QED

(* Lean: Fragment.closedFam_zero  LfpSet.lean:170 *)
Theorem closedFam_zero:
  !L phi. UnivLib L ==> MapsFam L 0 phi ==> ?X. IsClosedFam L 0 phi X
Proof
  rpt strip_tac >> qexists_tac `\i. L.one` >>
  `InUniv L 0 (phi (\i. L.one))` by
    (qpat_x_assum `MapsFam L 0 phi`
       (match_mp_tac o REWRITE_RULE [MapsFam_def]) >>
     simp[InUniv_def, lfp_one_mem_univ_zero]) >>
  simp[IsClosedFam_def, InUniv_def, FamLe_def, SetLib_Sub_def,
       lfp_one_mem_univ_zero, lfp_mem_one] >>
  metis_tac[InUniv_def, lfp_mem_univ_zero]
QED
