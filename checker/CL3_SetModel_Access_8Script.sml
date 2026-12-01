Theory CL3_SetModel_Access_8
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_SetTheory_Core CLT_SetTheory_Derive_Empty
  CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_LfpFam CLT_SetTheory_Derive_LfpTuple
  CLT_SetTheory_Derive_Pair CLT_SetTheory_Derive_Pt CLT_SetTheory_Derive_Tg CL_T3FEnvOk CL_T3InstancesPairM
  CL_T3PairM CL_T3TeleS CL_T3Triple CL_SetTheory_Derive_Pt_1 CLT_SetTheory_Derive_Sigma
  CL_SetTheory_Derive_Graphs_1 CL3_SetModel_Iter_1 CL3_SetTheory_Derive_LfpTuple_1
  CL3_SetTheory_Derive_LfpTuple_2 CL3_SetTheory_Derive_Sigma_1 CL3_SetTheory_Derive_Sigma_2
  CL3_SetModel_Access_1 CL3_SetModel_Access_2 CL3_SetModel_Access_3 CL3_SetModel_Access_4 CL3_SetModel_Access_5
  CL3_SetModel_Access_6 CL3_SetModel_Access_7
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SetTheory.skolem_suppG  SetModel_Access.lean:613 *)
(* the Lean binder [Nonempty beta] disappears: every HOL type is inhabited *)
Theorem CL_SetTheory_skolem_suppG:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(S:'V) (Q:'V -> 'V -> ('V -> 'beta) -> bool).
       (!(a:'V). L.Mem a S ==> (?(B:'V) (g:'V -> 'beta). Q a B g)) ==>
       (?(Bf:'V -> 'V) (gf:'V -> 'V -> 'beta). !(a:'V). L.Mem a S ==> Q a (Bf a) (gf a)))
Proof
  rpt strip_tac >>
  qexists_tac `\a. @B. ?g. Q a B g` >>
  qexists_tac `\a. @g. Q a (@B. ?g. Q a B g) g` >>
  rpt strip_tac >>
  first_x_assum (qspec_then `a` mp_tac) >> simp [] >>
  disch_then (ACCEPT_TAC o SELECT_RULE o SELECT_RULE)
QED

(* Lean: ConLeche.SetTheory.lfpP_acc_group  SetModel_Access.lean:625 *)
(* the Lean binder [Nonempty O] disappears: every HOL type is inhabited *)
Theorem CL_SetTheory_lfpP_acc_group:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (kY:num) (IsY:'P -> num -> 'V) (Sp:'P -> bool) (Rp:'P -> 'P -> bool) (HasP:'P -> 'OO -> bool)
      (G:num -> bool) (Theta:'P -> (num -> 'V) -> num -> 'V) (A:'P -> 'V).
       (!(p:'P) (p':'P). Rp p p' ==> (!(m:num). G m ==> IsY p m = IsY p' m)) ==>
       (!(p:'P). Sp p ==> (?(L1:num -> 'V). CL_SetTheory_IsClosedTuple L w kY (IsY p) (Theta p) L1)) ==>
       (!(p:'P). Sp p ==> CL_SetTheory_MapsTuple L w kY (IsY p) (Theta p)) ==>
       (!(p:'P).
          Sp p ==> (?(A':'V). CL_SetTheory_AccTuple L w kY (IsY p) kY (IsY p) (Theta p) A')) ==>
       CL_SetTheory_AccJointG L w kY IsY Sp Rp HasP G Theta A ==>
       (!(p:'P).
          Sp p ==>
          (!(m:num).
             m < kY ==>
             G m ==>
             (!(i:'V).
                L.Mem i (IsY p m) ==>
                (!(x:'V).
                   L.Mem x (CL_SetTheory_app L (CL_SetTheory_lfpTuple L w kY (IsY p) (Theta p) m) i) ==>
                   (?(B:'V) (g:'V -> 'OO).
                      CL_SetTheory_Subset L B (CL_SetTheory_accPaths L (A p)) /\
                      (!(b:'V). L.Mem b B ==> HasP p (g b)) /\
                      (!(p':'P).
                         Rp p p' ==>
                         Sp p' ==>
                         (!(b:'V). L.Mem b B ==> HasP p' (g b)) ==>
                         L.Mem x
                           (CL_SetTheory_app L (CL_SetTheory_lfpTuple L w kY (IsY p') (Theta p') m) i))))))))
Proof
  gen_tac >> disch_tac >> rpt gen_tac >> ntac 5 disch_tac
  >> gen_tac >> disch_tac
  (* First extract ordinary monotonicity for every section. *)
  >> `!p. Sp p ==> CL_SetTheory_MonoTuple L w kY (IsY p) (Theta p)` by
    metis_tac [CL_SetTheory_AccTuple_monoTuple]
  >> qabbrev_tac `Yf = \p. CL_SetTheory_lfpTuple L w kY (IsY p) (Theta p)`
  >> qabbrev_tac `Q = \m i x. G m ==>
        ?B (g:'V -> 'OO). CL_SetTheory_Subset L B (CL_SetTheory_accPaths L (A p)) /\
          (!b. L.Mem b B ==> HasP p (g b)) /\
          (!p'. Rp p p' ==> Sp p' ==> (!b. L.Mem b B ==> HasP p' (g b)) ==>
            L.Mem x (CL_SetTheory_app L (Yf p' m) i))`
  >> `!m i x. m < kY ==> L.Mem i (IsY p m) ==>
        L.Mem x (CL_SetTheory_app L (Yf p m) i) ==> Q m i x` suffices_by
    (disch_then assume_tac >> rpt strip_tac
     >> qpat_x_assum `!m i x. m < kY ==> _ ==> _ ==> Q m i x`
          (qspecl_then [`m`,`i`,`x`] mp_tac)
     >> simp [Abbr `Q`, Abbr `Yf`])
  >> qpat_assum `CL_SetTheory L`
       (qspecl_then [`w`,`kY`,`IsY p`,`Theta p`] mp_tac o
          MATCH_MP CL_SetTheory_lfpTuple_induction)
  >> impl_tac >- metis_tac []
  >> impl_tac >- metis_tac []
  >> impl_tac >- metis_tac []
  >> disch_then (qspec_then `Q` mp_tac)
  >> impl_tac
  >- (
    qabbrev_tac `Y0 = CL_SetTheory_sepTuple L w kY (IsY p) (Theta p) Q`
    >> rpt strip_tac
    (* Unfold Q only in the goal, keeping it folded inside Y0. *)
    >> qpat_assum `Abbrev (Q = _)`
         (fn th => SUBST1_TAC (REWRITE_RULE [markerTheory.Abbrev_def] th) >> BETA_TAC)
    >> strip_tac
    >> `CL_SetTheory_InTupleSpace L w kY (IsY p) Y0` by
      simp [Abbr `Y0`, CL_SetTheory_sepTuple_mem]
    >> qpat_x_assum `CL_SetTheory_AccJointG L w kY IsY Sp Rp HasP G Theta A`
        (mp_tac o REWRITE_RULE [CL_SetTheory_AccJointG_def])
    >> disch_then (qspecl_then [`p`,`Y0`] mp_tac)
    >> simp [] >> disch_then (qspec_then `m` mp_tac)
    >> simp [] >> disch_then (qspec_then `i` mp_tac)
    >> simp [] >> disch_then (qspec_then `x` mp_tac)
    >> simp [] >> disch_then (qx_choose_then `B0` (qx_choose_then `g0` strip_assume_tac))
    >> qabbrev_tac `R = \a B (g:'V -> 'OO).
       CL_SetTheory_Subset L B (CL_SetTheory_accPaths L (A p)) /\
       (!q. L.Mem q B ==> HasP p (g q)) /\
       (!p'. Rp p p' ==> Sp p' ==> (!q. L.Mem q B ==> HasP p' (g q)) ==>
          CL_SetTheory_ItemIn L kY G HasP (IsY p') p' (Yf p') (g0 a))`
    (* Build a sub-support for each parameter item or recursive item. *)
    >> `!a. L.Mem a B0 ==> ?C h. R a C h` by (
      rpt strip_tac
      >> `CL_SetTheory_ItemIn L kY G HasP (IsY p) p Y0 (g0 a)` by metis_tac []
      >> Cases_on `g0 a` >> fs [CL_SetTheory_ItemIn_def, CL_SetTheory_InTup_def]
      >> rpt (qpat_x_assum `_ /\ _` strip_assume_tac)
      >- (rename1 `g0 a = INL oo`
          >> qexists_tac `CL_SetTheory_unitSet L` >> qexists_tac `\q. oo`
          >> simp [Abbr `R`, CL_SetTheory_ItemIn_def, CL_SetTheory_Subset_def,
             CL_SetTheory_mem_unitSet_iff, CL_SetTheory_pt_mem_accPaths]
          >> metis_tac [CL_SetTheory_pt_mem_unitSet])
      >> rename1 `g0 a = INR t`
      >> `Q (FST t) (FST (SND t)) (SND (SND t))` by (
        qpat_assum `CL_SetTheory L` (mp_tac o MATCH_MP CL_SetTheory_mem_app_sepTuple_imp)
        >> disch_then (qspecl_then [`w`,`kY`,`IsY p`,`Theta p`,`Q`,
             `FST t`,`FST (SND t)`,`SND (SND t)`] mp_tac)
        >> Q.UNABBREV_TAC `Y0` >> simp [] >> metis_tac [])
      >> qpat_x_assum `Q (FST t) _ _` mp_tac
      >> qpat_assum `Abbrev (Q = _)`
           (fn th => SUBST1_TAC (REWRITE_RULE [markerTheory.Abbrev_def] th) >> BETA_TAC)
      >> impl_tac >- first_assum ACCEPT_TAC
      >> disch_then (qx_choose_then `C` (qx_choose_then `h` strip_assume_tac))
      >> qexists_tac `C` >> qexists_tac `h`
      >> simp [Abbr `R`, CL_SetTheory_ItemIn_def, CL_SetTheory_InTup_def]
      >> metis_tac [])
    >> `?Bf gf. !a. L.Mem a B0 ==> R a (Bf a) (gf a)` by
       (irule CL_SetTheory_skolem_suppG >> simp [])
    >> qpat_x_assum `!a. L.Mem a B0 ==> R a (Bf a) (gf a)`
         mp_tac >> simp [Abbr `R`] >> strip_tac
    (* Glue all the sub-supports into a single set of paths. *)
    >> qexists_tac `CL_SetTheory_sigmaPairs L B0 Bf`
    >> qexists_tac `\q. gf (CL_SetTheory_sfst L q) (CL_SetTheory_ssnd L q)`
    >> conj_tac
    >- (simp [CL_SetTheory_Subset_def, CL_SetTheory_mem_glue]
        >> rpt strip_tac >> gvs [] >> irule CL_SetTheory_kpair_mem_accPaths
        >> fs [CL_SetTheory_Subset_def] >> metis_tac [])
    >> conj_tac
    >- (simp [CL_SetTheory_mem_glue] >> rpt strip_tac
        >> simp [CL_SetTheory_sfst_kpair, CL_SetTheory_ssnd_kpair] >> metis_tac [])
    >> rpt strip_tac
    >> `L.Mem i (IsY p' m)` by metis_tac []
    >> `CL_SetTheory_InTupleSpace L w kY (IsY p') (Yf p')` by
         simp [Abbr `Yf`, CL_SetTheory_lfpTuple_mem]
    >> `CL_SetTheory_TupleLe L kY (IsY p') (Theta p' (Yf p')) (Yf p')` by
         (simp [Abbr `Yf`] >> irule CL_SetTheory_lfpTuple_closed >> metis_tac [])
    >> qpat_x_assum `CL_SetTheory_TupleLe L kY _ _ _`
        (mp_tac o REWRITE_RULE [CL_SetTheory_TupleLe_def, CL_SetTheory_FamLe_def, CL_SetTheory_Subset_def])
    >> disch_then (qspec_then `m` mp_tac) >> simp []
    >> disch_then (qspec_then `i` mp_tac) >> simp []
    >> disch_then (qspec_then `x` irule)
    >> qpat_x_assum `!p' Y'. Rp p p' ==> _` (qspecl_then [`p'`,`Yf p'`] irule)
    >> simp [] >> rpt strip_tac
    >> rename1 `L.Mem a B0`
    >> qpat_x_assum `!a. L.Mem a B0 ==> CL_SetTheory_Subset L (Bf a) _ /\ _`
         (qspec_then `a` mp_tac) >> simp [] >> strip_tac
    >> first_x_assum (qspecl_then [`p'`] irule) >> simp []
    >> rpt strip_tac
    >> `L.Mem (CL_SetTheory_kpair L a q) (CL_SetTheory_sigmaPairs L B0 Bf)` by
         (simp [CL_SetTheory_mem_glue] >> metis_tac [])
    >> qpat_x_assum `!b. L.Mem b (CL_SetTheory_sigmaPairs L B0 Bf) ==> _`
         (qspec_then `CL_SetTheory_kpair L a q` mp_tac)
    >> simp [CL_SetTheory_sfst_kpair, CL_SetTheory_ssnd_kpair]
  )
  >> simp [Abbr `Yf`] >> metis_tac []
QED
