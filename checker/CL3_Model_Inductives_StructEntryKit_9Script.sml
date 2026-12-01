Theory CL3_Model_Inductives_StructEntryKit_9
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL_Verify_Shift_1 CLT_Term_Syntax CLT_Verify_Denote CLT_SetTheory_Derive_Pt CL_Verify_Denote_Lemmas_1
  CLT_Verify_Denote_VClosed CLT_Kernel_Expr CLT_Kernel_Name CLT_Semantics_Interp CLT_Kernel_ExprOps
  CLT_SetTheory_Derive_Univ CLT_Semantics_WellDenoted CLT_Semantics_Tower_TowerKit CL_Kernel_ExprOps_1
  CLT_Term_Subst CLT_Kernel_Level CLT_Semantics_Sat CLT_Model_Env_Laws CLT_Kernel_Env CLT_SetTheory_Core
  CLT_Model_Env_EnvModel CL_Model_Rules_InferSoundKit_4 CL_Model_Env_EnvModel_1 CL_Model_WellDenotedTransport_1
  CL_Verify_Denote_Closed_1 CLT_Verify_Shift CLT_Verify_Denote_Lemmas CL_Semantics_Kit_1
  CL3_Model_Inductives_StructRecKit_1 CL3_Model_Inductives_StructRecKit_2 CL3_Verify_Denote_TeleOpen_1
  CL3_Verify_Inductives_DirectGen_1 CL3_Verify_Inductives_DirectGen_2 CL3_Semantics_Tower_SumTower_1
  CL3_Semantics_Tower_SumTower_2 CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4
  CL3_Semantics_Tower_SumTower_5 CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7
  CL3_Semantics_Tower_SumTower_8 CL3_Semantics_Tower_SumTower_9 CL3_Semantics_Tower_SumTower_10
  CL3_Semantics_Tower_SumTower_11 CL3_Semantics_Tower_SumTower_12 CL3_Semantics_Tower_SumTower_13
  CL3_Semantics_Tower_SumTower_14 CL3_Semantics_Tower_SumTower_15 CL3_Semantics_Tower_SumTower_16
  CL3_Semantics_Tower_SumTower_17 CL3_Semantics_Tower_SumTower_18 CL3_Semantics_Tower_SumTower_19
  CL3_Semantics_Tower_SumTower_20 CL3_Semantics_Tower_SumTower_21 CL3_Semantics_Tower_SumTower_22
  CL3_Semantics_Tower_SumTower_23 CL3_Semantics_Tower_SumTower_24 CL3_SetModel_TupleTower_1
  CL3_SetModel_TupleTower_2 CL3_SetModel_TupleTower_3 CL3_SetModel_TupleTower_4 CL3_SetModel_TupleTower_5
  CL3_SetModel_TupleTower_6 CL3_SetModel_TupleTower_7 CL3_SetModel_TupleTower_8 CL3_SetModel_TupleTower_9
  CL3_Model_IndPinGrade_1 CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
  CL3_Model_IndTele_1 CL3_Model_IndFrame_1 CL3_Model_IndFrame_2 CL3_Model_Inductives_StructEntryKit_1
  CL3_Model_Inductives_StructEntryKit_2 CL3_Model_Inductives_StructEntryKit_3
  CL3_Model_Inductives_StructEntryKit_4 CL3_Model_Inductives_StructEntryKit_5
  CL3_Model_Inductives_StructEntryKit_6 CL3_Model_Inductives_StructEntryKit_7
  CL3_Model_Inductives_StructEntryKit_8
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem bodyFrames_peel_domain[local]:
  !ds b ws k A B.
    LENGTH ws = k /\ k < LENGTH ds /\
    CL_Term_Term_peelPis (CL_Semantics_mkPisAV ds b) ws =
      SOME (CL_Term_Term_pi A B) ==>
    A = CL_Term_Term_instSeq ws (LENGTH ws - 1)
          (CL_List_getD ds k CL_Term_instInhabitedTerm)
Proof
  rpt strip_tac >>
  `CL_Model_PiTeleAV k (CL_Semantics_mkPisAV ds b) (REVERSE (TAKE k ds))
     (CL_Semantics_mkPisAV (DROP k ds) b)` by
    (mp_tac (Q.SPECL [`TAKE k ds`, `CL_Semantics_mkPisAV (DROP k ds) b`]
               CL_Model_piTeleAV_mkPisAV) >>
     simp [GSYM CL_Model_mkPisAV_append, TAKE_DROP, LENGTH_TAKE,
           LESS_IMP_LESS_OR_EQ]) >>
  drule_then (qspec_then `ws` mp_tac) CL_Model_peelPis_of_piTeleAV >>
  simp [] >>
  `DROP k ds = CL_List_getD ds k CL_Term_instInhabitedTerm :: DROP (k + 1) ds` by
    simp [DROP_EL_CONS, CL_List_getD_def, oEL_THM, CL_Option_getD_def] >>
  pop_assum SUBST1_TAC >> simp [CL_Semantics_mkPisAV_def] >>
  qspecl_then [`ws`, `k - 1`, `CL_List_getD ds k CL_Term_instInhabitedTerm`,
               `CL_Semantics_mkPisAV (DROP (k + 1) ds) b`] strip_assume_tac
    CL_Model_instSeq_pi_dom >>
  simp []
QED

(* Lean: ConLeche.Model.bodyFrames  Model_Inductives_StructEntryKit.lean:1083 *)
Theorem CL_Model_bodyFrames:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(nP:num) (nF:num) (i:num) (TT:CL_Name) (cty:CL_Expr) (cds:CL_Expr list) (bodyC:CL_Expr) (body:CL_Expr).
          CL_Expr_instPisAt (CL_fvsD nP ++ CL_projArgsD TT i nP) cty =
            SOME (cds, CL_Expr_forallE (CL_Expr_instSpine (CL_fvsD nP ++ [CL_tfvD nP]) nP body) bodyC) ==>
          ~CL_Expr_hasFvar cty ==>
          CL_Expr_looseBVarsBounded 0 cty ==>
          (!(j:num). j < i ==> (?(entry:CL_ProjEntry). CL_Env_findProjQ env TT j = SOME entry)) ==>
          i < nF ==>
          (!(ds:CL_Term_Term list) (bodyA:CL_Term_Term) (psi:CL_Name -> num) (w:num).
             LENGTH ds = nP + nF ==>
             CL_Semantics_DomsBelow 0 ds ==>
             CL_Verify_denote m env psi 0 cty = SOME (CL_Semantics_mkPisAV ds bodyA) ==>
             (!(sorts:CL_Level list).
                (!(rho:num -> 'V).
                   CL_Semantics_Sat L (REVERSE (TAKE nP ds)) rho ==>
                   CL_Semantics_FieldsOkB L w rho (DROP nP ds)) ==>
                (!(rho:num -> 'V).
                   CL_Semantics_Sat L (REVERSE (TAKE nP ds)) rho ==>
                   (!(j:num).
                      j < nF ==>
                      (!(ass:'V list).
                         CL_Semantics_SpineFit L rho (TAKE j (DROP nP ds)) ass ==>
                         L.Mem
                           (CL_Semantics_interp L (CL_Semantics_consList ass rho)
                              (CL_List_getD (DROP nP ds) j CL_Term_instInhabitedTerm))
                           (CL_SetTheory_univ L (CL_Level_eval psi (CL_List_getD sorts j CL_Level_zero)))))) ==>
                (!(used:num -> bool).
                   (!(j:num).
                      j < i ==>
                      ~used j ==>
                      (?(X:CL_Term_Term).
                         CL_List_getD (DROP nP ds) i CL_Term_instInhabitedTerm =
                           CL_Term_Term_liftN 1 X (i - 1 - j))) ==>
                   (!(Frame:(num -> 'V) -> bool).
                      (!(rho:num -> 'V).
                         Frame rho ==>
                         CL_Semantics_Sat L (REVERSE (TAKE nP ds)) (\(j:num). rho (j + 1)) ==>
                         w = 0 ==>
                         rho 0 = CL_SetTheory_pt L /\
                         (?(as':'V list). CL_Semantics_SpineFit L (\(j:num). rho (j + 1)) (DROP nP ds) as')) ==>
                      (!(rho:num -> 'V).
                         Frame rho ==>
                         CL_Semantics_Sat L (REVERSE (TAKE nP ds)) (\(j:num). rho (j + 1)) ==>
                         w <> 0 ==>
                         CL_Semantics_SpineFit L (\(j:num). rho (j + 1)) (DROP nP ds)
                           (CL_SetTheory_Tower_projList L nF (CL_SetTheory_Tower_dropS L 1 (rho 0)))) ==>
                      (!(rho:num -> 'V).
                         Frame rho ==>
                         CL_Semantics_Sat L (REVERSE (TAKE nP ds)) (\(j:num). rho (j + 1)) ==>
                         (!(j:num).
                            j < nF ==>
                            CL_Semantics_WellDenoted L rho (CL_Verify_projNV (j + 1) (CL_Term_Term_bvar 0)))) ==>
                      (?(fdomA:CL_Term_Term).
                         CL_Verify_denote m env psi (nP + 1)
                           (CL_Expr_instSpine (CL_fvsD nP ++ [CL_tfvD nP]) nP body) =
                           SOME fdomA /\
                         ((w = 0 ==>
                           (!(j:num).
                              j < i ==>
                              used j ==>
                              CL_Level_eval psi (CL_List_getD sorts j CL_Level_zero) = 0)) ==>
                          (!(rho:num -> 'V).
                             Frame rho ==>
                             CL_Semantics_Sat L (REVERSE (TAKE nP ds)) (\(j:num). rho (j + 1)) ==>
                             CL_Semantics_WellDenoted L rho fdomA)) /\
                         (!(rho:num -> 'V).
                            Frame rho ==>
                            CL_Semantics_Sat L (REVERSE (TAKE nP ds)) (\(j:num). rho (j + 1)) ==>
                            CL_Semantics_interp L rho fdomA =
                              CL_Semantics_interp L
                                (CL_Semantics_consList
                                   (CL_SetTheory_Tower_projList L i (CL_SetTheory_Tower_dropS L 1 (rho 0)))
                                   (\(j:num). rho (j + 1)))
                                (CL_List_getD (DROP nP ds) i CL_Term_instInhabitedTerm)))))))))
Proof
  rpt strip_tac >>
  `!n ps k. CL_Term_Term_liftN 1 (m n ps) k = m n ps` by
    metis_tac [CL_Model_EnvModel_acval_closed] >>
  `!n ps. CL_Term_Term_Closed (m n ps)` by fs [CL_Model_EnvModel_def] >>
  `!n ps y k. CL_Term_Term_inst (m n ps) y k = m n ps` by
    metis_tac [CL_Model_acval_inst_self] >>
  `CL_Verify_denote m env psi (nP + 1) cty = SOME (CL_Semantics_mkPisAV ds bodyA)` by
    (irule CL_Verify_denote_depth_of_closed >> simp [] >>
     metis_tac [CL_Verify_denote_liftN_eq_self]) >>
  `!k x. oEL k (CL_fvsD nP) = SOME x ==> ?ty. x = CL_Expr_fvar k ty` by
    (rpt gen_tac >> disch_tac >>
     `k < nP` by fs [oEL_EQ_EL, CL_fvsD_length] >>
     drule (Q.SPEC `nP` CL_fvsD_getElemQ) >> simp []) >>
  `!a. MEM a (CL_fvsD nP ++ CL_projArgsD TT i nP) ==>
       CL_Expr_WScoped (nP + 1) a /\ CL_Expr_looseBVarsBounded 0 a` by
    (rw [CL_fvsD_def, CL_projArgsD_def, CL_tfvD_def, MEM_APPEND, MEM_MAP,
         MEM_COUNT_LIST] >>
     gvs [CL_Expr_WScoped_def, CL_Expr_looseBVarsBounded_def]) >>
  `CL_Verify_DenoteSpine m env psi (nP + 1) (CL_fvsD nP) (CL_Model_entryParamBvars nP)` by
    (irule CL_Model_denoteSpine_entryParams >> simp [CL_fvsD_length]) >>
  `CL_Verify_DenoteSpine m env psi (nP + 1) (CL_projArgsD TT i nP) (CL_Model_entryProjAVs i)` by
    (simp [CL_projArgsD_def, CL_tfvD_def] >> irule CL_Model_denoteSpine_entryProjs >> simp []) >>
  qabbrev_tac `ws = CL_Model_entryParamBvars nP ++ CL_Model_entryProjAVs i` >>
  `CL_Verify_DenoteSpine m env psi (nP + 1) (CL_fvsD nP ++ CL_projArgsD TT i nP) ws` by
    (unabbrev_all_tac >> metis_tac [CL_Verify_DenoteSpine_append]) >>
  `?restA. CL_Verify_denote m env psi (nP + 1)
       (CL_Expr_forallE (CL_Expr_instSpine (CL_fvsD nP ++ [CL_tfvD nP]) nP body) bodyC) = SOME restA /\
     CL_Term_Term_peelPis (CL_Semantics_mkPisAV ds bodyA) ws = SOME restA` by
    (`CL_Expr_WScoped (nP + 1) cty` by simp [CL_Expr_WScoped_of_not_hasFvar] >>
     mp_tac (CL_Model_Rules_denote_instPisAt_peel
       |> UNDISCH |> UNDISCH
       |> Q.INST [`acval` |-> `m`, `env` |-> `env`, `phi` |-> `psi`]
       |> Q.SPECL [`nP + 1`, `CL_fvsD nP ++ CL_projArgsD TT i nP`, `cty`,
           `CL_Expr_forallE (CL_Expr_instSpine (CL_fvsD nP ++ [CL_tfvD nP]) nP body) bodyC`,
           `cds`, `CL_Semantics_mkPisAV ds bodyA`, `ws`]
       |> DISCH_ALL) >> simp []) >>
  drule CL_Verify_denote_forallE_inv >> strip_tac >>
  `LENGTH ws = nP + i` by
    simp [Abbr `ws`, CL_Model_entryParamBvars_length, CL_Model_entryProjAVs_length] >>
  `nP + i < LENGTH ds` by simp [] >>
  `ta = CL_Term_Term_instSeq ws (LENGTH ws - 1)
     (CL_List_getD ds (nP + i) CL_Term_instInhabitedTerm)` by
    (irule bodyFrames_peel_domain >> metis_tac []) >>
  `CL_Term_Term_bvarsBelow (nP + i) (CL_List_getD ds (nP + i) CL_Term_instInhabitedTerm)` by
    (mp_tac (Q.SPECL [`0`, `ds`, `nP + i`] CL_Model_DomsBelow_getD_below) >> simp []) >>
  `CL_List_getD (DROP nP ds) i CL_Term_instInhabitedTerm =
   CL_List_getD ds (nP + i) CL_Term_instInhabitedTerm` by simp [CL_List_getD_def, oEL_DROP] >>
  `LENGTH (DROP nP ds) = nF` by simp [LENGTH_DROP] >>
  qexists_tac `ta` >> conj_tac >- first_assum ACCEPT_TAC >> conj_tac
  >- (
    rpt strip_tac >>
    qabbrev_tac `sigm = \j. rho (j + 1)` >>
    qabbrev_tac `ps = CL_SetTheory_Tower_projList L i (CL_SetTheory_Tower_dropS L 1 (rho 0))` >>
    `CL_Semantics_FieldsOkB L w sigm (DROP nP ds)` by (qpat_x_assum `!r. CL_Semantics_Sat L _ r ==> CL_Semantics_FieldsOkB L w r _`
       (qspec_then `\j. rho (j + 1)` mp_tac) >> simp [Abbr `sigm`]) >>
    `CL_Semantics_WellDenoted L (CL_Semantics_consList ps sigm)
      (CL_List_getD (DROP nP ds) i CL_Term_instInhabitedTerm)` by
      (Cases_on `w = 0`
       >- (
         `?ass. rho 0 = CL_SetTheory_pt L /\ CL_Semantics_SpineFit L sigm (DROP nP ds) ass` by
           (qpat_x_assum `!r. Frame r ==> _ ==> w = 0 ==> _` (qspec_then `rho` mp_tac) >>
            simp [Abbr `sigm`]) >>
         `ps = REPLICATE i (CL_SetTheory_pt L)` by
           simp [Abbr `ps`, CL_SetTheory_Tower_dropS_pt, CL_SetTheory_Tower_projList_pt] >>
         `CL_Semantics_SpineFit L sigm (TAKE i (DROP nP ds)) (TAKE i ass)` by
           metis_tac [CL_Model_spineFit_prefix_next] >>
         `LENGTH (TAKE i ass) = i` by metis_tac [CL_Model_spineFit_take_length, LESS_IMP_LESS_OR_EQ] >>
         `CL_Semantics_WellDenoted L (CL_Semantics_consList (TAKE i ass) sigm)
             (CL_List_getD (DROP nP ds) i CL_Term_instInhabitedTerm)` by
           metis_tac [CL_Model_fieldsOkB_getD] >>
         `!k. k < i ==> CL_Semantics_consList (REPLICATE i (CL_SetTheory_pt L)) sigm k <>
             CL_Semantics_consList (TAKE i ass) sigm k ==>
             ?X. CL_List_getD (DROP nP ds) i CL_Term_instInhabitedTerm = CL_Term_Term_liftN 1 X k` by
           (mp_tac (Q.SPECL [`nP`, `nF`, `i`, `ds`, `sorts`, `psi`, `sigm`, `used`]
               (MATCH_MP CL_Model_free_of_diff (ASSUME ``CL_SetTheory (L:'V CL_SetTheory_ops)``))
               |> UNDISCH |> UNDISCH |> UNDISCH |> UNDISCH |> UNDISCH |> Q.SPEC `ass` |> DISCH_ALL) >>
            simp [] >>
            qpat_x_assum `!r. CL_Semantics_Sat L _ r ==> !j. _` (qspec_then `\j. rho (j + 1)` mp_tac) >>
            simp [Abbr `sigm`]) >>
         `!k. i <= k ==> CL_Semantics_consList (REPLICATE i (CL_SetTheory_pt L)) sigm k =
              CL_Semantics_consList (TAKE i ass) sigm k` by
           metis_tac [CL_Model_consList_prefix_agree] >>
         mp_tac (Q.SPECL [`i`, `CL_List_getD (DROP nP ds) i CL_Term_instInhabitedTerm`,
                   `CL_Semantics_consList (REPLICATE i (CL_SetTheory_pt L)) sigm`,
                   `CL_Semantics_consList (TAKE i ass) sigm`]
                   (MATCH_MP CL_Model_wellDenoted_congr_lifts
                         (ASSUME ``CL_SetTheory (L:'V CL_SetTheory_ops)``))) >> simp []) >>
       `CL_Semantics_SpineFit L sigm (DROP nP ds)
           (CL_SetTheory_Tower_projList L nF (CL_SetTheory_Tower_dropS L 1 (rho 0)))` by
         (qpat_x_assum `!r. Frame r ==> _ ==> w <> 0 ==> _` (qspec_then `rho` mp_tac) >>
          simp [Abbr `sigm`]) >>
       `CL_Semantics_SpineFit L sigm (TAKE i (DROP nP ds)) ps` by
         (mp_tac (Q.SPECL [`DROP nP ds`, `sigm`,
             `CL_SetTheory_Tower_projList L nF (CL_SetTheory_Tower_dropS L 1 (rho 0))`]
             (MATCH_MP CL_Model_spineFit_prefix_next (ASSUME ``CL_SetTheory (L:'V CL_SetTheory_ops)``))
             |> UNDISCH |> Q.SPEC `i` |> DISCH_ALL) >>
          simp [Abbr `ps`, CL_SetTheory_Tower_projList_take, LESS_IMP_LESS_OR_EQ]) >>
       metis_tac [CL_Model_fieldsOkB_getD]) >>
    qpat_x_assum `ta = _` (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
    irule CL_Model_wellDenoted_instSeq >> simp [] >> conj_tac
    >- (simp [Abbr `ws`, CL_Model_entryParamBvars_def, CL_Model_entryProjAVs_def,
          MEM_APPEND, MEM_MAP, MEM_COUNT_LIST] >>
        rpt strip_tac >> gvs [CL_Semantics_WellDenoted_def] >>
        metis_tac [LESS_TRANS]) >>
    `!k. k < nP + i ==> CL_Model_chain L rho ws k = CL_Semantics_consList ps sigm k` by
      simp [Abbr `ws`, Abbr `ps`, Abbr `sigm`, CL_Model_chain_entry_agree] >>
    `CL_Semantics_WellDenoted L (CL_Semantics_consList ps sigm)
       (CL_List_getD ds (nP + i) CL_Term_instInhabitedTerm)` by metis_tac [] >>
    mp_tac (Q.SPECL [`CL_List_getD ds (nP + i) CL_Term_instInhabitedTerm`, `nP + i`,
                     `CL_Model_chain L rho ws`, `CL_Semantics_consList ps sigm`]
              (MATCH_MP CL_Model_WellDenoted_congr_below (ASSUME ``CL_SetTheory (L:'V CL_SetTheory_ops)``))) >> simp []) >>
  rpt strip_tac >>
  qpat_x_assum `ta = _` (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
  PURE_ONCE_REWRITE_TAC [MATCH_MP CL_Model_interp_instSeq
    (ASSUME ``CL_SetTheory (L:'V CL_SetTheory_ops)``)] >>
  qpat_assum `CL_SetTheory L` (fn h =>
    mp_tac (ISPEC (rand (concl h)) CL_Semantics_interp_congr_below
      |> Q.SPECL [`CL_List_getD ds (nP + i) CL_Term_instInhabitedTerm`, `nP + i`,
                   `CL_Model_chain L rho ws`,
                   `CL_Semantics_consList
                      (CL_SetTheory_Tower_projList L i (CL_SetTheory_Tower_dropS L 1 (rho 0)))
                      (\j. rho (j + 1))`]
      |> (fn th => MATCH_MP th h))) >>
  simp [Abbr `ws`, CL_Model_chain_entry_agree, CL_List_getD_def, oEL_DROP]
QED
