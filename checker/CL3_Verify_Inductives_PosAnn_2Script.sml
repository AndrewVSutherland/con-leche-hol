Theory CL3_Verify_Inductives_PosAnn_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Kernel_Name CLT3_Kernel_Inductives_Positivity CL3_Verify_Inductives_PosNodes_1
  CL3_Verify_Inductives_PosDeriv_1 CL3_Verify_Inductives_PosDeriv_2 CL3_Verify_Inductives_PosDeriv_3
  CL3_Verify_Inductives_PosAnn_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem ann_oEL_append:
  !xs ys q. oEL q (xs ++ ys) =
    if q < LENGTH xs then oEL q xs else oEL (q - LENGTH xs) ys
Proof
  simp [oEL_THM, EL_APPEND, LENGTH_APPEND] >> rpt gen_tac >>
  rpt IF_CASES_TAC >> fs [] >> intLib.ARITH_TAC
QED

Theorem ann_node_segment:
  !occ anc key grp kids par off.
    CL_AnnParOk (off + 1) (off + 1) kids (CL_PosTree_annF (off + 1) (off + 1) kids) /\
    CL_AnnKidsOk (off + 1) (CL_PosTree_annF (off + 1) (off + 1) kids) ==>
    CL_AnnParOk par off [CL_PosTree_node occ anc key grp kids]
      (CL_PosTree_ann par off (CL_PosTree_node occ anc key grp kids)) /\
    CL_AnnKidsOk off (CL_PosTree_ann par off (CL_PosTree_node occ anc key grp kids))
Proof
  rw [CL_AnnParOk_def, CL_AnnKidsOk_def, CL_PosTree_ann_def] >>
  Cases_on `q` >> gvs [oEL_def, CL_PosTree_kids_def, ADD1]
  >- (qpat_x_assum `!q u p. _ ==> _ \/ _` drule >> strip_tac
      >- (DISJ2_TAC >> gvs [CL_PosTree_kids_def])
      >> DISJ2_TAC >> rpt conj_tac
      >- intLib.ARITH_TAC
      >- intLib.ARITH_TAC
      >> qexists_tac `e` >> `~(p <= off + 1)` by intLib.ARITH_TAC >> fs [])
  >- (mp_tac (Q.SPECL [`off + 1`, `off + 1`, `kids`, `k`] CL_PosTree_annF_root) >> impl_tac >- (first_assum ACCEPT_TAC) >>
      strip_tac >> qexists_tac `SUC q` >> fs [])
  >- (qpat_x_assum `!q u p. _ ==> !k. _` drule >> disch_then drule >> strip_tac >>
      qexists_tac `SUC q'` >> simp [] >>
      `off + (n + 2) = n + (off + 2)` by intLib.ARITH_TAC >> fs [])
QED

Theorem ann_append_segment:
  !par off t ts xs ys.
    CL_AnnParOk par off [t] xs /\ CL_AnnKidsOk off xs /\
    CL_AnnParOk par (off + LENGTH xs) ts ys /\ CL_AnnKidsOk (off + LENGTH xs) ys ==>
    CL_AnnParOk par off (t::ts) (xs ++ ys) /\ CL_AnnKidsOk off (xs ++ ys)
Proof
  rw [CL_AnnParOk_def, CL_AnnKidsOk_def] >>
  Cases_on `q < LENGTH xs` >> fs [ann_oEL_append]
  >- (qpat_x_assum `!q u p. oEL q xs = _ ==> _ \/ _` drule >> strip_tac >- fs [] >>
      DISJ2_TAC >> simp [] >> qexists_tac `e` >>
      `p - 1 - off < LENGTH xs` by fs [oEL_EQ_EL] >> simp [])
  >- (qpat_x_assum `!q u p. oEL q ys = _ ==> _ \/ _` drule >> strip_tac >- fs [] >>
      DISJ2_TAC >> rpt conj_tac
      >- intLib.ARITH_TAC
      >- intLib.ARITH_TAC
      >> qexists_tac `e` >>
      `~(p - 1 - off < LENGTH xs) /\
       p - 1 - off - LENGTH xs = p - 1 - (off + LENGTH xs)` by intLib.ARITH_TAC >> simp [])
  >- (qpat_x_assum `!q u p. oEL q xs = _ ==> !k. _` drule >> disch_then drule >> strip_tac >>
      qexists_tac `q'` >> `q' < LENGTH xs` by fs [oEL_EQ_EL] >> simp [])
  >- (qpat_x_assum `!q u p. oEL q ys = _ ==> !k. _` drule >> disch_then drule >> strip_tac >>
      qexists_tac `q' + LENGTH xs` >> simp [] >>
      `off + LENGTH xs + (q - LENGTH xs) + 1 = off + q + 1` by intLib.ARITH_TAC >>
      fs [])
QED

(* Lean: ConLeche.PosTree.ann_spec  Verify_Inductives_PosAnn.lean:85 *)
Theorem CL_PosTree_ann_spec:
  !(n:num).
    (!(t:CL_PosTree).
       CL_PosTree_height t <= n ==>
       (!(par:num) (off:num).
          CL_AnnParOk par off [t] (CL_PosTree_ann par off t) /\ CL_AnnKidsOk off (CL_PosTree_ann par off t))) /\
    (!(ts:CL_PosTree list).
       CL_PosTree_forestHeight ts <= n ==>
       (!(par:num) (off:num).
          CL_AnnParOk par off ts (CL_PosTree_annF par off ts) /\
          CL_AnnKidsOk off (CL_PosTree_annF par off ts)))
Proof
  Induct
  >- (conj_tac
      >- (Cases >> simp [CL_PosTree_height_def])
      >> Cases_on `ts` >> simp [CL_PosTree_height_def, MAX_LE, CL_PosTree_ann_def,
                                 CL_AnnParOk_def, CL_AnnKidsOk_def, oEL_def] >>
      Cases_on `h` >> simp [CL_PosTree_height_def])
  >> qpat_x_assum `_ /\ _` strip_assume_tac >>
  `!t. CL_PosTree_height t <= SUC n ==> !par off.
      CL_AnnParOk par off [t] (CL_PosTree_ann par off t) /\
      CL_AnnKidsOk off (CL_PosTree_ann par off t)` by
    (Cases >> simp [CL_PosTree_height_def, GSYM ADD1] >> rpt gen_tac >> strip_tac >> rpt gen_tac >>
     irule ann_node_segment >>
     qpat_x_assum `!ts. CL_PosTree_forestHeight ts <= _ ==> _` drule >>
     simp [])
  >> conj_tac >- first_assum ACCEPT_TAC
  >> Induct_on `ts`
  >- simp [CL_PosTree_height_def, CL_PosTree_ann_def,
           CL_AnnParOk_def, CL_AnnKidsOk_def, oEL_def]
  >> simp [CL_PosTree_height_def, MAX_LE, CL_PosTree_ann_def]
  >> rpt gen_tac >> strip_tac >> rpt gen_tac >>
  qpat_x_assum `!t. CL_PosTree_height t <= SUC n ==> _`
    (drule_then (qspecl_then [`par`, `off`] strip_assume_tac)) >>
  qpat_x_assum `CL_PosTree_forestHeight ts <= _ ==> _`
    (drule_then (qspecl_then [`par`, `off + LENGTH (CL_PosTree_nodes h)`] strip_assume_tac)) >>
  mp_tac (Q.SPECL [`par`, `off`, `h`, `ts`, `CL_PosTree_ann par off h`,
                    `CL_PosTree_annF par (off + LENGTH (CL_PosTree_nodes h)) ts`] ann_append_segment) >>
  simp [CL_PosTree_ann_length]
QED
