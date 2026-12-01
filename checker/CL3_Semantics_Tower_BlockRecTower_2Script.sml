Theory CL3_Semantics_Tower_BlockRecTower_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Term_Const CLT_Prelude
  CLT_SetModel_Value CLT_SetTheory_Derive_Univ CLT_SetTheory_Derive_Graphs CLT_SetModel_Ops
  CLT_SetTheory_Derive_Sigma CLT_SetTheory_Core CLT_Term_Syntax CLT_Semantics_Interp CLT_Semantics_WellDenoted
  CL_SetModel_Ops_3 CL_SetModel_Ops_2 CL_Semantics_Interp_1 CL_SetTheory_Derive_Univ_1
  CL_Semantics_WellDenoted_1 CL_SetModel_Ops_1 CLT_SetTheory_Derive_Pt CLT_SetTheory_Derive_TypeU
  CL_SetTheory_Basic_1 CL_SetTheory_Derive_Sigma_1 CL_SetTheory_Derive_Pt_2 CLT_SetTheory_Derive_Empty
  CLT_SetTheory_Derive_Choice CLT_Term_Subst CL_Semantics_Kit_1 CL3_SetModel_Ops_1 CL3_SetModel_Ops_2
  CL3_SetModel_Value_1 CL3_SetModel_Value_2 CL3_SetModel_Value_3 CL3_SetModel_Value_4
  CL3_SetTheory_Derive_Sigma_1 CL3_SetTheory_Derive_Sigma_2 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_SetTheory_Derive_Choice_1 CL3_Semantics_Tower_BlockRecTower_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.psigmaV_uv_mem  Semantics_Tower_BlockRecTower.lean:304 *)
Theorem CL_Semantics_psigmaV_uv_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(u:num) (v:num).
       L.Mem (CL_SetModel_psigmaV L u v)
         (CL_SetModel_piR L (MAX u v + 1) (CL_SetTheory_univ L u)
            (\(A:'V).
               CL_SetModel_piR L (MAX u v + 1) (CL_SetModel_psigmaFibreSpace L v A)
                 (\(x:'V). CL_SetTheory_univ L (MAX u v)))))
Proof
  simp [CL_SetModel_psigmaV_eq_lamR] >> rpt strip_tac >>
  irule CL_SetModel_lamR_mem >> simp [] >> rpt strip_tac >>
  irule CL_SetModel_lamR_mem >> simp [] >> rpt strip_tac >>
  irule CL_SetTheory_sigma_mem_univ >> simp [] >> rpt strip_tac >>
  metis_tac [CL_SetModel_psigmaFibre_apply]
QED

(* Lean: ConLeche.Semantics.sigChain_lam_mem  Semantics_Tower_BlockRecTower.lean:313 *)
Theorem CL_Semantics_sigChain_lam_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(s:num) (rho:num -> 'V) (TT:CL_Term_Term) (Ts:CL_Term_Term list) (Q:CL_Term_Term).
       CL_Semantics_ChainOk L s rho (TT :: Ts) Q ==>
       L.Mem
         (CL_SetModel_lamV L (CL_Semantics_interp L rho TT)
            (\(r:'V). CL_Semantics_sigChainV L s (CL_Semantics_cons r rho) Ts Q))
         (CL_SetModel_psigmaFibreSpace L (CL_Semantics_tailLv s Ts) (CL_Semantics_interp L rho TT)))
Proof
  rw [CL_Semantics_ChainOk_def] >>
  irule CL_SetModel_lamV_mem_psigmaFibreSpace >> simp [] >>
  rpt strip_tac >> irule CL_Semantics_sigChainV_tail_univ >> simp []
QED

Theorem chain_lam_congr[local]:
  CL_SetTheory L ==>
  (!r. L.Mem r (CL_Semantics_interp L rho TT) ==>
       CL_Semantics_interp L (CL_Semantics_cons r rho) (CL_Semantics_sigChainAV s Ts Q) =
       CL_Semantics_sigChainV L s (CL_Semantics_cons r rho) Ts Q) ==>
  CL_Semantics_interp L rho (CL_Term_Term_lam TT (CL_Semantics_sigChainAV s Ts Q)) =
    CL_SetModel_lamV L (CL_Semantics_interp L rho TT)
      (\r. CL_Semantics_sigChainV L s (CL_Semantics_cons r rho) Ts Q)
Proof
  rw [CL_Semantics_interp_def] >> irule CL_SetModel_lamV_congr >> simp []
QED

Theorem chain_psigma_read[local]:
  CL_Semantics_interp L rho (CL_Term_Term_const CL_Term_BConst_psigma [s;v]) =
  CL_SetModel_psigmaV L s v
Proof
  simp [CL_Semantics_interp_def, CL_SetModel_bval_def, CL_Term_lv_def,
        CL_List_getD_def, CL_Option_getD_def, oEL_def, ONE]
QED

(* Lean: ConLeche.Semantics.interp_sigChainAV  Semantics_Tower_BlockRecTower.lean:320 *)
Theorem CL_Semantics_interp_sigChainAV:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(s:num) (rho:num -> 'V) (Ts:CL_Term_Term list) (Q:CL_Term_Term).
       CL_Semantics_ChainOk L s rho Ts Q ==>
       CL_Semantics_interp L rho (CL_Semantics_sigChainAV s Ts Q) = CL_Semantics_sigChainV L s rho Ts Q)
Proof
  rpt gen_tac >> disch_tac >> gen_tac >>
  Induct_on `Ts` >-
    simp [CL_Semantics_sigChainAV_def, CL_Semantics_sigChainV_def] >>
  rpt gen_tac >> disch_tac >>
  `CL_Semantics_interp L rho (CL_Term_Term_lam h (CL_Semantics_sigChainAV s Ts Q)) =
   CL_SetModel_lamV L (CL_Semantics_interp L rho h)
     (\r. CL_Semantics_sigChainV L s (CL_Semantics_cons r rho) Ts Q)` by
    (irule chain_lam_congr >> fs [CL_Semantics_ChainOk_def]) >>
  `L.Mem (CL_SetModel_lamV L (CL_Semantics_interp L rho h)
     (\r. CL_Semantics_sigChainV L s (CL_Semantics_cons r rho) Ts Q))
     (CL_SetModel_psigmaFibreSpace L (CL_Semantics_tailLv s Ts) (CL_Semantics_interp L rho h))` by
    (irule CL_Semantics_sigChain_lam_mem >> simp []) >>
  fs [CL_Semantics_ChainOk_def] >>
  simp [CL_Semantics_sigChainAV_def, CL_Semantics_sigAV_def, CL_Term_Term_mkAppN_def] >>
  simp [List.nth (CONJUNCTS CL_Semantics_interp_def,3), chain_psigma_read] >>
  fs [CL_SetModel_psigmaV_app, CL_Semantics_max_tailLv, CL_Semantics_sigChainV_def] >>
  irule CL_SetTheory_sigma_congr >> simp [CL_SetModel_app_lamV]
QED

Theorem psigma_two_applicable[local]:
  CL_SetTheory L ==>
  L.Mem A (CL_SetTheory_univ L u) ==>
  L.Mem Ff (CL_SetModel_psigmaFibreSpace L v A) ==>
  CL_SetModel_AppliesTo L (CL_SetModel_psigmaV L u v) A /\
  CL_SetModel_AppliesTo L (CL_SetTheory_app L (CL_SetModel_psigmaV L u v) A) Ff
Proof
  rpt strip_tac
  >- (qspecl_then [`L`, `MAX u v + 1`, `CL_SetTheory_univ L u`,
       `CL_SetModel_psigmaV L u v`, `A`,
       `\a. CL_SetModel_piR L (MAX u v + 1) (CL_SetModel_psigmaFibreSpace L v a)
         (\x. CL_SetTheory_univ L (MAX u v))`] mp_tac CL_SetModel_appliesTo_of_mem_piR >>
      simp [CL_SetTheory_IsTy_univ, CL_Semantics_psigmaV_uv_mem]) >>
  `L.Mem (CL_SetTheory_app L (CL_SetModel_psigmaV L u v) A)
    (CL_SetModel_piR L (MAX u v + 1) (CL_SetModel_psigmaFibreSpace L v A)
      (\x. CL_SetTheory_univ L (MAX u v)))` by
    (qspecl_then [`L`, `MAX u v + 1`, `CL_SetTheory_univ L u`,
       `CL_SetModel_psigmaV L u v`, `A`,
       `\a. CL_SetModel_piR L (MAX u v + 1) (CL_SetModel_psigmaFibreSpace L v a)
         (\x. CL_SetTheory_univ L (MAX u v))`] mp_tac CL_SetModel_app_mem_piR_pos >>
     simp [CL_Semantics_psigmaV_uv_mem]) >>
  qspecl_then [`L`,`MAX u v + 1`,`CL_SetModel_psigmaFibreSpace L v A`,
    `CL_SetTheory_app L (CL_SetModel_psigmaV L u v) A`,`Ff`,
    `\x. CL_SetTheory_univ L (MAX u v)`] mp_tac CL_SetModel_appliesTo_of_mem_piR >>
  simp [CL_SetModel_psigmaFibreSpace_def, CL_SetModel_IsTy_piV] >>
  fs [CL_SetModel_psigmaFibreSpace_def]
QED

(* Lean: ConLeche.Semantics.wd_sigChainAV  Semantics_Tower_BlockRecTower.lean:334 *)
Theorem CL_Semantics_wd_sigChainAV:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(s:num) (rho:num -> 'V) (Ts:CL_Term_Term list) (Q:CL_Term_Term).
       CL_Semantics_ChainOk L s rho Ts Q ==> CL_Semantics_WellDenoted L rho (CL_Semantics_sigChainAV s Ts Q))
Proof
  rpt gen_tac >> disch_tac >> gen_tac >>
  Induct_on `Ts` >-
    simp [CL_Semantics_sigChainAV_def, CL_Semantics_ChainOk_def] >>
  rpt gen_tac >> disch_tac >>
  `CL_Semantics_interp L rho (CL_Term_Term_lam h (CL_Semantics_sigChainAV s Ts Q)) =
   CL_SetModel_lamV L (CL_Semantics_interp L rho h)
     (\r. CL_Semantics_sigChainV L s (CL_Semantics_cons r rho) Ts Q)` by
    (irule chain_lam_congr >> fs [CL_Semantics_ChainOk_def, CL_Semantics_interp_sigChainAV]) >>
  drule_then (qspecl_then [`s`,`rho`,`h`,`Ts`,`Q`] mp_tac) CL_Semantics_sigChain_lam_mem >>
  simp [] >> disch_tac >> fs [CL_Semantics_ChainOk_def] >>
  simp [CL_Semantics_sigChainAV_def, CL_Semantics_sigAV_def, CL_Term_Term_mkAppN_def,
        CL_Semantics_WellDenoted_def, List.nth (CONJUNCTS CL_Semantics_interp_def,3),
        chain_psigma_read] >>
  metis_tac [CL_SetTheory_IsTy_of_mem_univ, psigma_two_applicable]
QED

(* Lean: ConLeche.Semantics.sigChainV_inhabited  Semantics_Tower_BlockRecTower.lean:356 *)
Theorem CL_Semantics_sigChainV_inhabited:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(s:num) (rho:num -> 'V) (Ts:CL_Term_Term list) (Q:CL_Term_Term) (rs:'V list).
       CL_Semantics_ChainOk L s rho Ts Q ==>
       CL_Semantics_SpineFit L rho Ts rs ==>
       L.Mem (CL_SetTheory_pt L) (CL_Semantics_interp L (CL_Semantics_consList rs rho) Q) ==>
       (?(x:'V). L.Mem x (CL_Semantics_sigChainV L s rho Ts Q)))
Proof
  gen_tac >> disch_tac >> gen_tac >> Induct_on `Ts` >>
  rpt gen_tac >> Cases_on `rs` >>
  simp [CL_Semantics_ChainOk_def, CL_Semantics_sigChainV_def,
        CL_Semantics_SpineFit_def, CL_Semantics_consList_def] >>
  rpt strip_tac
  >- (qexists_tac `CL_SetTheory_pt L` >> simp []) >>
  rename1 `CL_Semantics_SpineFit L (CL_Semantics_cons r rho) Ts rest` >>
  `?x. L.Mem x (CL_Semantics_sigChainV L s (CL_Semantics_cons r rho) Ts Q)` by
    (qpat_x_assum `!rho Q rs. _` (qspecl_then [`CL_Semantics_cons r rho`,`Q`,`rest`] mp_tac) >> simp []) >>
  Cases_on `s = 0`
  >- (gvs [] >> qexists_tac `CL_SetTheory_pt L` >>
      drule_then (qspecl_then [`CL_Semantics_interp L rho h`,
        `\a. CL_Semantics_sigChainV L 0 (CL_Semantics_cons a rho) Ts Q`,`r`,`x`]
        mp_tac) CL_SetTheory_pt_mem_sigma >> simp []) >>
  qexists_tac `CL_SetTheory_spair L r x` >>
  drule_then (qspecl_then [`s`,`CL_Semantics_interp L rho h`,
    `\a. CL_Semantics_sigChainV L s (CL_Semantics_cons a rho) Ts Q`,`r`,`x`]
    mp_tac) CL_SetTheory_spair_mem >> simp []
QED

(* This eliminator handles both collapsed and positive sigma sets. *)
Theorem chain_cons_projections[local]:
  CL_SetTheory L ==>
  CL_Semantics_ChainOk L s rho (TT::Ts) Q ==>
  L.Mem x (CL_Semantics_sigChainV L s rho (TT::Ts) Q) ==>
  ?a b. L.Mem a (CL_Semantics_interp L rho TT) /\
        CL_Semantics_ChainOk L s (CL_Semantics_cons a rho) Ts Q /\
        L.Mem b (CL_Semantics_sigChainV L s (CL_Semantics_cons a rho) Ts Q) /\
        CL_SetTheory_sfst L x = a /\ CL_SetTheory_ssnd L x = b
Proof
  rpt disch_tac >>
  `?a b. L.Mem a (CL_Semantics_interp L rho TT) /\
        L.Mem b (CL_Semantics_sigChainV L s (CL_Semantics_cons a rho) Ts Q) /\
        (s = 0 ==> x = CL_SetTheory_pt L) /\
        (s <> 0 ==> x = CL_SetTheory_spair L a b)` by
    (drule_then (qspecl_then [`s`, `CL_Semantics_interp L rho TT`,
       `\r. CL_Semantics_sigChainV L s (CL_Semantics_cons r rho) Ts Q`, `x`]
       mp_tac) CL_SetTheory_mem_sigma_elim >> fs [CL_Semantics_sigChainV_def]) >>
  qexistsl_tac [`a`,`b`] >> fs [CL_Semantics_ChainOk_def] >>
  Cases_on `s = 0`
  >- (`x = CL_SetTheory_pt L` by metis_tac [] >>
      `a = CL_SetTheory_pt L` by metis_tac [CL_SetTheory_mem_univ_zero] >>
      `b = CL_SetTheory_pt L` by metis_tac [CL_SetTheory_mem_univ_zero, CL_Semantics_sigChainV_univ] >>
      simp [CL_SetTheory_sfst_pt, CL_SetTheory_ssnd_pt]) >>
  `x = CL_SetTheory_spair L a b` by metis_tac [] >>
  simp [CL_SetTheory_sfst_spair, CL_SetTheory_ssnd_spair]
QED

(* Lean: ConLeche.Semantics.mem_sigChainV  Semantics_Tower_BlockRecTower.lean:374 *)
Theorem CL_Semantics_mem_sigChainV:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(s:num) (rho:num -> 'V) (Ts:CL_Term_Term list) (Q:CL_Term_Term) (x:'V).
       CL_Semantics_ChainOk L s rho Ts Q ==>
       L.Mem x (CL_Semantics_sigChainV L s rho Ts Q) ==>
       (?(rs:'V list).
          CL_Semantics_SpineFit L rho Ts rs /\
          L.Mem (CL_SetTheory_pt L) (CL_Semantics_interp L (CL_Semantics_consList rs rho) Q) /\
          (!(i:num).
             i < LENGTH Ts ==>
             CL_SetTheory_sfst L (CL_Semantics_ssndN L i x) = CL_List_getD rs i (CL_SetTheory_pt L) /\
             L.Mem (CL_Semantics_ssndN L i x)
               (CL_Semantics_sigChainV L s (CL_Semantics_consList (TAKE i rs) rho) (DROP i Ts) Q))))
Proof
  gen_tac >> disch_tac >> gen_tac >> Induct_on `Ts`
  >- (rw [CL_Semantics_ChainOk_def, CL_Semantics_sigChainV_def] >>
      qexists_tac `[]` >> simp [CL_Semantics_SpineFit_def, CL_Semantics_consList_def] >>
      metis_tac [CL_SetTheory_eq_pt_of_mem_univZero]) >>
  rpt gen_tac >> rpt disch_tac >>
  drule_all chain_cons_projections >> strip_tac >>
  last_x_assum (qspecl_then [`CL_Semantics_cons a rho`,`Q`,`b`] mp_tac) >> simp [] >> strip_tac >>
  qexists_tac `a::rs` >> simp [CL_Semantics_SpineFit_def, CL_Semantics_consList_def] >>
  gen_tac >> Cases_on `i` >>
  fs [CL_Semantics_consList_def, CL_Semantics_ssndN_def, CL_List_getD_def, CL_Option_getD_def, oEL_def] >>
  metis_tac []
QED

(* Lean: ConLeche.Semantics.wd_projChainAV  Semantics_Tower_BlockRecTower.lean:415 *)
Theorem CL_Semantics_wd_projChainAV:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(s:num) (i:num) (e:CL_Term_Term) (rho:num -> 'V) (rho':num -> 'V) (Ts:CL_Term_Term list) (Q:CL_Term_Term).
       CL_Semantics_ChainOk L s rho' Ts Q ==>
       L.Mem (CL_Semantics_interp L rho e) (CL_Semantics_sigChainV L s rho' Ts Q) ==>
       CL_Semantics_WellDenoted L rho e ==>
       i < LENGTH Ts ==>
       CL_Semantics_WellDenoted L rho (CL_Semantics_projChainAV i e))
Proof
  gen_tac >> disch_tac >> gen_tac >>
  Induct_on `Ts` >- simp [] >>
  rpt gen_tac >> rpt disch_tac >>
  `?u v A Bf.
     L.Mem (CL_Semantics_interp L rho e) (CL_SetTheory_sigmaSet L (MAX u v) A Bf) /\
     L.Mem A (CL_SetTheory_univ L u) /\
     (!x. L.Mem x A ==> L.Mem (Bf x) (CL_SetTheory_univ L v))` by
    (qexistsl_tac [`s`,`CL_Semantics_tailLv s Ts`,`CL_Semantics_interp L rho' h`,
      `\r. CL_Semantics_sigChainV L s (CL_Semantics_cons r rho') Ts Q`] >>
     fs [CL_Semantics_max_tailLv, CL_Semantics_sigChainV_def, CL_Semantics_ChainOk_def] >>
     metis_tac [CL_Semantics_sigChainV_tail_univ]) >>
  Cases_on `i`
  >- (simp [CL_Semantics_projChainAV_def, CL_Semantics_WellDenoted_fst] >> metis_tac []) >>
  fs [CL_Semantics_projChainAV_def] >>
  `CL_Semantics_WellDenoted L rho (CL_Term_Term_snd e)` by
     (simp [CL_Semantics_WellDenoted_snd] >> metis_tac []) >>
  drule_all chain_cons_projections >> strip_tac >>
  first_x_assum (qspecl_then [`n`, `CL_Term_Term_snd e`, `rho`, `CL_Semantics_cons a rho'`, `Q`] mp_tac) >>
  fs [CL_Semantics_interp_def]
QED

Theorem chain_choice_read[local]:
  CL_Semantics_interp L rho (CL_Term_Term_const CL_Term_BConst_choice [s]) =
  CL_SetModel_choiceV L s
Proof
  simp [CL_Semantics_interp_def, CL_SetModel_bval_def, CL_Term_lv_def,
        CL_List_getD_def, CL_Option_getD_def, oEL_def]
QED

Theorem choice_two_applicable[local]:
  CL_SetTheory L ==>
  L.Mem A (CL_SetTheory_univ L u) ==>
  L.Mem Ff (CL_SetModel_dnegSpace L A) ==>
  CL_SetModel_AppliesTo L (CL_SetModel_choiceV L u) A /\
  CL_SetModel_AppliesTo L (CL_SetTheory_app L (CL_SetModel_choiceV L u) A) Ff
Proof
  rpt strip_tac
  >- (qspecl_then [`L`, `CL_SetTheory_univ L u`, `CL_SetModel_choiceV L u`, `A`,
       `\a. CL_SetModel_piV L (CL_SetModel_dnegSpace L a) (\x. a)`]
       mp_tac CL_SetModel_appliesTo_of_mem_piV >>
      simp [CL_SetTheory_IsTy_univ, CL_SetModel_choiceV_mem]) >>
  `L.Mem (CL_SetTheory_app L (CL_SetModel_choiceV L u) A)
    (CL_SetModel_piV L (CL_SetModel_dnegSpace L A) (\x. A))` by
    (qspecl_then [`L`, `CL_SetTheory_univ L u`, `CL_SetModel_choiceV L u`, `A`,
       `\a. CL_SetModel_piV L (CL_SetModel_dnegSpace L a) (\x. a)`]
       mp_tac CL_SetModel_app_mem_piV >> simp [CL_SetModel_choiceV_mem]) >>
  qspecl_then [`L`, `CL_SetModel_dnegSpace L A`,
    `CL_SetTheory_app L (CL_SetModel_choiceV L u) A`,`Ff`, `\x. A`]
    mp_tac CL_SetModel_appliesTo_of_mem_piV >>
  simp [CL_SetModel_dnegSpace_def, CL_SetModel_IsTy_piR, CL_SetModel_IsTy_piV] >>
  fs [CL_SetModel_dnegSpace_def]
QED

(* Lean: ConLeche.Semantics.selChainAV_facts  Semantics_Tower_BlockRecTower.lean:445 *)
Theorem CL_Semantics_selChainAV_facts:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(s:num) (rho:num -> 'V) (Ts:CL_Term_Term list) (Q:CL_Term_Term).
       CL_Semantics_ChainOk L s rho Ts Q ==>
       (?(x:'V). L.Mem x (CL_Semantics_sigChainV L s rho Ts Q)) ==>
       CL_Semantics_interp L rho (CL_Semantics_selChainAV s Ts Q) =
         CL_SetTheory_schoice L (CL_Semantics_sigChainV L s rho Ts Q) /\
       CL_Semantics_WellDenoted L rho (CL_Semantics_selChainAV s Ts Q))
Proof
  rpt strip_tac >>
  simp [CL_Semantics_selChainAV_def, CL_Term_Term_mkAppN_def, CL_Semantics_WellDenoted_def,
        List.nth (CONJUNCTS CL_Semantics_interp_def,3), List.last (CONJUNCTS CL_Semantics_interp_def),
        chain_choice_read, CL_Semantics_interp_sigChainAV, CL_Semantics_wd_sigChainAV] >>
  `L.Mem (CL_Semantics_sigChainV L s rho Ts Q) (CL_SetTheory_univ L s)` by
     simp [CL_Semantics_sigChainV_univ] >>
  `L.Mem (CL_SetTheory_pt L) (CL_SetModel_dnegSpace L (CL_Semantics_sigChainV L s rho Ts Q))` by
     metis_tac [CL_Semantics_pt_mem_dnegSpace_of] >>
  metis_tac [CL_SetModel_choiceV_app, choice_two_applicable]
QED

(* Lean: ConLeche.Semantics.sigChain_choice  Semantics_Tower_BlockRecTower.lean:469 *)
Theorem CL_Semantics_sigChain_choice:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(s:num) (rho:num -> 'V) (Ts:CL_Term_Term list) (Q:CL_Term_Term).
       CL_Semantics_ChainOk L s rho Ts Q ==>
       (?(x:'V). L.Mem x (CL_Semantics_sigChainV L s rho Ts Q)) ==>
       (?(rs:'V list).
          CL_Semantics_SpineFit L rho Ts rs /\
          L.Mem (CL_SetTheory_pt L) (CL_Semantics_interp L (CL_Semantics_consList rs rho) Q) /\
          (!(i:num).
             i < LENGTH Ts ==>
             CL_Semantics_interp L rho (CL_Semantics_projChainAV i (CL_Semantics_selChainAV s Ts Q)) =
               CL_List_getD rs i (CL_SetTheory_pt L) /\
             CL_Semantics_WellDenoted L rho (CL_Semantics_projChainAV i (CL_Semantics_selChainAV s Ts Q)))))
Proof
  gen_tac >> disch_tac >> rpt gen_tac >> rpt disch_tac >>
  drule_then (qspecl_then [`s`,`rho`,`Ts`,`Q`] mp_tac) CL_Semantics_selChainAV_facts >>
  simp [] >> strip_tac >>
  qpat_x_assum `?x. L.Mem x _` strip_assume_tac >>
  `L.Mem (CL_SetTheory_schoice L (CL_Semantics_sigChainV L s rho Ts Q))
     (CL_Semantics_sigChainV L s rho Ts Q)` by metis_tac [CL_SetTheory_schoice_mem] >>
  drule_then (qspecl_then [`s`,`rho`,`Ts`,`Q`,
       `CL_SetTheory_schoice L (CL_Semantics_sigChainV L s rho Ts Q)`] mp_tac)
    CL_Semantics_mem_sigChainV >>
  simp [] >> strip_tac >>
  qexists_tac `rs` >> simp [CL_Semantics_interp_projChainAV] >>
  metis_tac [CL_Semantics_wd_projChainAV]
QED

(* Lean: ConLeche.Semantics.blockTsAV  Semantics_Tower_BlockRecTower.lean:490 *)
Definition CL_Semantics_blockTsAV_def:
  (CL_Semantics_blockTsAV : num -> (num -> CL_Term_Term) -> CL_Term_Term list) (k:num)
    (TT:num -> CL_Term_Term) =
    MAP (\(mm:num). CL_Term_Term_liftN mm (TT mm) 0) (COUNT_LIST k)
End

(* Lean: ConLeche.Semantics.blockRecAVI  Semantics_Tower_BlockRecTower.lean:494 *)
Definition CL_Semantics_blockRecAVI_def:
  (CL_Semantics_blockRecAVI : num -> num -> (num -> CL_Term_Term) -> CL_Term_Term list -> num -> CL_Term_Term)
    (s:num)
    (k:num)
    (TT:num -> CL_Term_Term)
    (eqs:CL_Term_Term list)
    (mm:num) =
    CL_Semantics_projChainAV mm
      (CL_Semantics_selChainAV s (CL_Semantics_blockTsAV k TT) (CL_Semantics_andChainAV eqs))
End

(* Lean: ConLeche.Semantics.blockTsAV_length  Semantics_Tower_BlockRecTower.lean:500 *)
Theorem CL_Semantics_blockTsAV_length:
  !(k:num) (TT:num -> CL_Term_Term). LENGTH (CL_Semantics_blockTsAV k TT) = k
Proof
  simp [CL_Semantics_blockTsAV_def, LENGTH_COUNT_LIST]
QED

(* Lean: ConLeche.Semantics.interp_liftN_consList  Semantics_Tower_BlockRecTower.lean:503 *)
Theorem CL_Semantics_interp_liftN_consList:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(e:CL_Term_Term) (rs:'V list) (rho:num -> 'V).
       CL_Semantics_interp L (CL_Semantics_consList rs rho) (CL_Term_Term_liftN (LENGTH rs) e 0) =
         CL_Semantics_interp L rho e)
Proof
  simp [CL_Semantics_interp_liftN, CL_Semantics_shiftE_consList]
QED

(* Lean: ConLeche.Semantics.wd_liftN_consList  Semantics_Tower_BlockRecTower.lean:508 *)
Theorem CL_Semantics_wd_liftN_consList:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(e:CL_Term_Term) (rs:'V list) (rho:num -> 'V).
       CL_Semantics_WellDenoted L (CL_Semantics_consList rs rho) (CL_Term_Term_liftN (LENGTH rs) e 0) <=>
         CL_Semantics_WellDenoted L rho e)
Proof
  simp [CL_Semantics_WellDenoted_liftN, CL_Semantics_shiftE_consList]
QED

(* Lean: ConLeche.Semantics.blockTs_drop_cons  Semantics_Tower_BlockRecTower.lean:512 *)
Theorem CL_Semantics_blockTs_drop_cons:
  !(k:num) (TT:num -> CL_Term_Term) (p:num).
    p < k ==>
    MAP (\(mm:num). CL_Term_Term_liftN mm (TT mm) 0) (DROP p (COUNT_LIST k)) =
      CL_Term_Term_liftN p (TT p) 0 ::
        MAP (\(mm:num). CL_Term_Term_liftN mm (TT mm) 0) (DROP (p + 1) (COUNT_LIST k))
Proof
  rpt strip_tac >>
  `DROP p (COUNT_LIST k) = p :: DROP (SUC p) (COUNT_LIST k)` by
    (qspecl_then [`p`, `COUNT_LIST k`] mp_tac DROP_CONS_EL >> simp [EL_COUNT_LIST, LENGTH_COUNT_LIST]) >>
  asm_simp_tac bool_ss [MAP, GSYM ADD1]
QED

(* Lean: ConLeche.Semantics.blockTs_drop_nil  Semantics_Tower_BlockRecTower.lean:519 *)
Theorem CL_Semantics_blockTs_drop_nil:
  !(k:num) (TT:num -> CL_Term_Term) (p:num).
    k <= p ==> MAP (\(mm:num). CL_Term_Term_liftN mm (TT mm) 0) (DROP p (COUNT_LIST k)) = []
Proof
  simp [LENGTH_COUNT_LIST]
QED
