Theory Frag_Access_2
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Lib_1 Frag_Lib_2 Frag_Lib_3
  Frag_Lib_4 Frag_Lib_5 Frag_Univ_1 Frag_Univ_2 Frag_IndLib_1 Frag_LfpSet_1 Frag_Access_1
Libs inftreeTheory

Theorem access2_univ:
  IndLib L ==> UnivLib L
Proof simp[IndLib_def]
QED

Theorem access2_set:
  IndLib L ==> SetLib L
Proof simp[IndLib_def, UnivLib_def]
QED

Theorem access2_sep:
  SetLib L ==> (L.Mem a (L.sep B P) <=> L.Mem a B /\ P a)
Proof simp[SetLib_def]
QED

Theorem access2_one:
  SetLib L ==> (L.Mem a L.one <=> a = L.pt)
Proof simp[SetLib_def]
QED

Theorem access2_image:
  UnivLib L ==> (L.Mem a (L.image f B) <=> ?b. L.Mem b B /\ a = f b)
Proof simp[UnivLib_def]
QED

Theorem access2_power_univ:
  UnivLib L ==> n <> 0 ==> L.Mem A (L.univv n) ==>
  L.Mem (L.power A) (L.univv n)
Proof simp[UnivLib_def]
QED

Theorem access2_power:
  UnivLib L ==> (L.Mem a (L.power A) <=> SetLib_Sub L a A)
Proof simp[UnivLib_def, SetLib_Sub_def]
QED

Theorem access2_union_univ:
  IndLib L ==> n <> 0 ==> L.Mem A (L.univv n) ==>
  (!a. L.Mem a A ==> InUniv L n (FF a)) ==>
  InUniv L n (AccIter_unionFam L A FF)
Proof
  rw[InUniv_def, AccIter_unionFam_def] >>
  irule UnivLib_famUnion_mem_univ >> simp[] >> metis_tac[access2_univ]
QED

(* Lean: Fragment.AccIter.stage_mem  Access.lean:260 *)
Theorem AccIter_stage_mem:
  IndLib L ==> n <> 0 ==> L.Mem A (L.univv n) ==> MapsFam L n phi ==>
    !TT. InUniv L n (AccIter_stage L phi A TT)
Proof
  rpt disch_tac >>
  ho_match_mp_tac BT_tree_ind >> simp[AccIter_stage_eq] >>
  conj_tac
  >- (simp[InUniv_def] >> metis_tac[access2_univ, UnivLib_empty_mem_univ]) >>
  fs[MapsFam_def] >> rpt strip_tac >> first_x_assum irule >>
  irule access2_union_univ >> simp[]
QED

(* Lean: Fragment.AccIter.mem_limFam  Access.lean:269 *)
Theorem AccIter_mem_limFam:
  IndLib L ==> (L.Mem y (AccIter_limFam L phi A i) <=>
    ?TT. L.Mem y (AccIter_stage L phi A TT i))
Proof
  rpt strip_tac >>
  `UnivLib L` by metis_tac[access2_univ] >>
  simp[AccIter_limFam_def, UnivLib_mem_famUnion] >>
  eq_tac >- metis_tac[] >>
  strip_tac >> qexists_tac `AccIter_code L A TT` >> conj_tac
  >- (simp[access2_power, AccIter_code_sub]) >>
  Q.SUBGOAL_THEN `?t. AccIter_code L A t = AccIter_code L A TT`
    (fn th => assume_tac th >> assume_tac (SELECT_RULE th))
  >- (qexists_tac `TT` >> simp[]) >>
  simp[AccIter_pick_def] >>
  `AccIter_stage L phi A (@t. AccIter_code L A t = AccIter_code L A TT) =
   AccIter_stage L phi A TT` by metis_tac[AccIter_stage_eq_of_code] >> simp[]
QED

(* Lean: Fragment.AccIter.limFam_mem  Access.lean:284 *)
Theorem AccIter_limFam_mem:
  IndLib L ==> n <> 0 ==> L.Mem A (L.univv n) ==> MapsFam L n phi ==>
    InUniv L n (AccIter_limFam L phi A)
Proof
  rpt disch_tac >>
  `UnivLib L` by metis_tac[access2_univ] >>
  `L.Mem (L.power (accPaths L A)) (L.univv n)` by
    (irule access2_power_univ >> simp[] >> metis_tac[accPaths_mem_univ]) >>
  simp[InUniv_def, AccIter_limFam_def] >> gen_tac >>
  irule UnivLib_famUnion_mem_univ >> simp[] >>
  metis_tac[AccIter_stage_mem, InUniv_def]
QED

(* Lean: Fragment.AccIter.closed_of_acc  Access.lean:292 *)
Theorem AccIter_closed_of_acc:
  IndLib L ==> n <> 0 ==> L.Mem A (L.univv n) ==> MapsFam L n phi ==>
    AccFam L n phi A ==> ?LL. IsClosedFam L n phi LL
Proof
  rpt disch_tac >>
  `InUniv L n (AccIter_limFam L phi A)` by metis_tac[AccIter_limFam_mem] >>
  qexists_tac `AccIter_limFam L phi A` >> simp[IsClosedFam_def, FamLe_def, SetLib_Sub_def] >>
  rpt strip_tac >>
  qpat_x_assum `AccFam L n phi A` (mp_tac o REWRITE_RULE[AccFam_def]) >>
  disch_then (qspec_then `AccIter_limFam L phi A` mp_tac) >> simp[] >>
  disch_then (qspecl_then [`i`, `x`] mp_tac) >> simp[] >> strip_tac >>
  `!a. L.Mem a B ==> ?t. L.Mem (SND (g a)) (AccIter_stage L phi A t (FST (g a)))` by
    metis_tac[InFam_def, AccIter_mem_limFam] >>
  qabbrev_tac `f = \a. @t. L.Mem (SND (g a)) (AccIter_stage L phi A t (FST (g a)))` >>
  `!a. L.Mem a B ==> L.Mem (SND (g a)) (AccIter_stage L phi A (f a) (FST (g a)))` by
    (rw[Abbr`f`] >> SELECT_ELIM_TAC >> metis_tac[]) >>
  simp[AccIter_mem_limFam] >> qexists_tac `BT_node f` >> simp[AccIter_stage_eq] >>
  qpat_x_assum `!WW'. InUniv L n WW' ==> _`
    (qspec_then `AccIter_unionFam L A (\a. AccIter_stage L phi A (f a))` mp_tac) >>
  impl_tac
  >- (irule access2_union_univ >> simp[] >> metis_tac[AccIter_stage_mem]) >>
  disch_then irule >> simp[InFam_def, AccIter_mem_unionFam] >>
  rpt strip_tac >> qexists_tac `a` >> metis_tac[SetLib_Sub_def]
QED

(* Lean: Fragment.InUniv.elim  Access.lean:355 *)
Theorem InUniv_elim:
  IndLib L ==> InUniv L n X ==> InUniv L n Y ==>
    InUniv L n (\s. case s of INL a => X a | INR b => Y b)
Proof
  rpt disch_tac >> fs[InUniv_def] >> qx_gen_tac `s` >> Cases_on `s` >> simp[]
QED

(* Lean: Fragment.AccFam.section  Access.lean:365 *)
Theorem AccFam_section:
  IndLib L ==> AccFam L n theta A ==> !X. InUniv L n X ==>
    AccFam L n (\Y. theta (\s. case s of INL a => X a | INR b => Y b)) A
Proof
  rpt disch_tac >>
  `SetLib L` by metis_tac[access2_set] >>
  qx_gen_tac `X` >> disch_tac >>
  simp[AccFam_def] >> qx_gen_tac `Y` >> disch_tac >>
  rpt gen_tac >> disch_tac >>
  `InUniv L n (\s. case s of INL a => X a | INR b => Y b)` by
    metis_tac[InUniv_elim] >>
  qpat_x_assum `AccFam L n theta A` (mp_tac o REWRITE_RULE[AccFam_def]) >>
  disch_then (qspec_then `\s. case s of INL a => X a | INR b => Y b` mp_tac) >> simp[] >>
  disch_then (qspecl_then [`j`, `x`] mp_tac) >> simp[] >> strip_tac >>
  qexistsl_tac [`L.sep B (\a. ?k. FST (g a) = INR k)`,
     `\a. ((case FST (g a) of INL i => ARB | INR k => k), SND (g a))`] >>
  rpt conj_tac
  >- (simp[SetLib_Sub_def, access2_sep] >> metis_tac[SetLib_Sub_def])
  >- (simp[access2_sep, InFam_def] >> rpt strip_tac >>
      qpat_x_assum `!a. L.Mem a B ==> InFam L _ (g a)` (qspec_then `a` mp_tac) >>
      simp[InFam_def]) >>
  qx_gen_tac `Y'` >> rpt disch_tac >>
  qpat_x_assum `!WW'. InUniv L n WW' ==> _` (qspec_then
    `\s. case s of INL a => X a | INR b => Y' b` mp_tac) >>
  impl_tac >- metis_tac[InUniv_elim] >>
  disch_then irule >> simp[InFam_def] >> rpt strip_tac >>
  Cases_on `FST (g a)` >> simp[]
  >- (qpat_x_assum `!a. L.Mem a B ==> InFam L _ (g a)` (qspec_then `a` mp_tac) >>
      simp[InFam_def]) >>
  first_x_assum (qspec_then `a` mp_tac) >> simp[access2_sep, InFam_def]
QED

(* Lean: Fragment.lfpP  Access.lean:395 *)
Definition lfpP_def:
  lfpP (L : 'V lib) n (theta : ('i + 'k -> 'V) -> 'k -> 'V) X =
    lfpFamSet L n (\Y. theta (\s. case s of INL a => X a | INR b => Y b))
End

(* Lean: Fragment.skolem_supp  Access.lean:402 *)
Theorem skolem_supp:
  IndLib L ==>
  (!a. L.Mem a SS ==> ?B g. (QQ : 'V -> 'V -> ('V -> 'i # 'V) -> bool) a B g) ==>
    ?Bf gf. !a. L.Mem a SS ==> QQ a (Bf a) (gf a)
Proof
  rpt disch_tac >>
  `!a. ?bg. L.Mem a SS ==> QQ a (FST bg) (SND bg)` by
    (gen_tac >> Cases_on `L.Mem a SS` >> simp[] >> metis_tac[FST,SND]) >>
  fs[SKOLEM_THM] >> qexistsl_tac [`\a. FST (f a)`, `\a. SND (f a)`] >> simp[]
QED

(* Lean: Fragment.lfpP_acc  Access.lean:414 *)
Theorem lfpP_acc:
  IndLib L ==> (n <> 0 ==> L.Mem A (L.univv n)) ==>
  (!X Y. InUniv L n X ==> InUniv L n Y ==>
    InUniv L n (theta (\s. case s of INL a => X a | INR b => Y b))) ==>
  AccFam L n theta A ==> AccFam L n (lfpP L n theta) (accPaths L A)
Proof
  rpt disch_tac >>
  `UnivLib L` by metis_tac[access2_univ] >>
  `SetLib L` by metis_tac[access2_set] >>
  `!X. InUniv L n X ==>
      ?LL. IsClosedFam L n (\Y. theta (\s. case s of INL a => X a | INR b => Y b)) LL` by
    (rpt strip_tac >> Cases_on `n = 0`
     >- (gvs[] >> irule closedFam_zero >> simp[MapsFam_def]) >>
     irule AccIter_closed_of_acc >> simp[MapsFam_def] >>
     qexists_tac `A` >> simp[] >> metis_tac[AccFam_section]) >>
  `!X. InUniv L n X ==>
      MonoFam L n (\Y. theta (\s. case s of INL a => X a | INR b => Y b))` by
    (rpt strip_tac >> irule AccFam_mono >> simp[] >> qexists_tac `A` >>
     simp[] >> metis_tac[AccFam_section]) >>
  simp[AccFam_def] >> qx_gen_tac `X` >> disch_tac >>
  qabbrev_tac `P = \j y. ?B g. SetLib_Sub L B (accPaths L A) /\
      (!a. L.Mem a B ==> InFam L X (g a)) /\
      (!X'. InUniv L n X' ==>
        (!a. L.Mem a B ==> InFam L X' (g a)) ==> L.Mem y (lfpP L n theta X' j))` >>
  `!j y. L.Mem y (lfpP L n theta X j) ==> P j y` suffices_by
    simp[Abbr`P`] >>
  simp[lfpP_def] >>
  qspecl_then [`L`, `n`, `\Y. theta (\s. case s of INL a => X a | INR b => Y b)`]
    mp_tac lfpFamSet_induction >> simp[] >>
  disch_then (qspec_then `P` mp_tac) >> disch_then match_mp_tac >>
  qabbrev_tac `Z = sepFam L n (\Y. theta (\s. case s of INL a => X a | INR b => Y b)) P` >>
  `InUniv L n Z` by (simp[Abbr`Z`, sepFam_mem]) >>
  `InUniv L n (\s. case s of INL a => X a | INR b => Z b)` by
    metis_tac[InUniv_elim] >>
  qx_genl_tac [`j`, `y`] >> disch_tac >>
  qpat_x_assum `AccFam L n theta A` (mp_tac o REWRITE_RULE[AccFam_def]) >>
  disch_then (qspec_then `\s. case s of INL a => X a | INR b => Z b` mp_tac) >> simp[] >>
  disch_then (qspecl_then [`j`, `y`] mp_tac) >> simp[] >>
  disch_then (qx_choosel_then [`B0`, `g0`] strip_assume_tac) >>
  qabbrev_tac `QQ = \a B g. SetLib_Sub L B (accPaths L A) /\
      (!q. L.Mem q B ==> InFam L X (g q)) /\
      (!X'. InUniv L n X' ==>
        (!q. L.Mem q B ==> InFam L X' (g q)) ==>
        InFam L (\s. case s of INL i => X' i | INR k => lfpP L n theta X' k) (g0 a))` >>
  `!a. L.Mem a B0 ==> ?B g. QQ a B g` by
    (qx_gen_tac `a` >> disch_tac >>
     qpat_x_assum `!a. L.Mem a B0 ==> InFam L _ (g0 a)` (qspec_then `a` mp_tac) >>
     Cases_on `FST (g0 a)` >> simp[InFam_def, Abbr`QQ`] >> strip_tac
     >- (qexistsl_tac [`L.one`, `\q. (x, SND (g0 a))`] >>
         simp[SetLib_Sub_def, access2_one, pt_mem_accPaths, InFam_def] >>
         rpt strip_tac >> first_x_assum (qspec_then `L.pt` mp_tac) >> simp[access2_one]) >>
     qpat_x_assum `L.Mem _ (Z _)` mp_tac >>
     simp[Abbr`Z`, sepFam_def, access2_sep] >>
     simp[Abbr`P`, InFam_def]) >>
  `?Bf gf. !a. L.Mem a B0 ==> QQ a (Bf a) (gf a)` by metis_tac[skolem_supp] >>
  qpat_x_assum `Abbrev (QQ = _)` (fn th => fs[REWRITE_RULE[markerTheory.Abbrev_def] th]) >>
  simp[Abbr`P`] >>
  qexistsl_tac [`UnivLib_famUnion L B0 (\a. L.image (pcons L a) (Bf a))`,
                `\p. gf (pfst L p) (psnd L p)`] >>
  simp[UnivLib_mem_famUnion, access2_image] >> rpt conj_tac
  >- (simp[SetLib_Sub_def, UnivLib_mem_famUnion, access2_image] >>
      rpt strip_tac >> metis_tac[pcons_mem_accPaths, SetLib_Sub_def])
  >- (rpt strip_tac >> gvs[pfst_pcons, psnd_pcons] >> metis_tac[]) >>
  qx_gen_tac `X'` >> rpt disch_tac >>
  qabbrev_tac `Y' = lfpP L n theta X'` >>
  `InUniv L n Y'` by simp[Abbr`Y'`, lfpP_def, lfpFamSet_mem] >>
  `InUniv L n (\s. case s of INL a => X' a | INR b => Y' b)` by
    metis_tac[InUniv_elim] >>
  `FamLe L (theta (\s. case s of INL a => X' a | INR b => Y' b)) Y'` by
    (qspecl_then [`L`, `n`, `\Y. theta (\s. case s of INL a => X' a | INR b => Y b)`]
       mp_tac lfpFamSet_closed >> simp[Abbr`Y'`, lfpP_def]) >>
  `L.Mem y (theta (\s. case s of INL a => X' a | INR b => Y' b) j)` by
    (qpat_x_assum `!WW'. InUniv L n WW' ==> _` (qspec_then
       `\s. case s of INL a => X' a | INR b => Y' b` mp_tac) >>
     simp[] >> disch_then match_mp_tac >> rpt strip_tac >>
     qpat_x_assum `!a. L.Mem a B0 ==> _ /\ _` (qspec_then `a` mp_tac) >>
     simp[] >> strip_tac >>
     first_x_assum (qspec_then `X'` mp_tac) >> simp[] >>
     disch_then match_mp_tac >>
     rpt strip_tac >>
     qpat_x_assum `!a. (?b. _) ==> _` (qspec_then `pcons L a q` mp_tac) >>
     simp[pfst_pcons, psnd_pcons] >> metis_tac[]) >>
  fs[FamLe_def, SetLib_Sub_def] >> metis_tac[]
QED
