Theory CL3_Model_Inductives_TargetCallLand_5
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL_Semantics_Interp_1 CLT_Term_Syntax CLT_SetTheory_Derive_Pt CLT_Semantics_Interp CLT_SetTheory_Core
  CL3_Model_Reading_SubstFvars_1 CL3_Semantics_NoBVar_1 CL3_Semantics_SubstAV_1 CL3_Semantics_SubstAV_2
  CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3
  CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6
  CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9
  CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12
  CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14 CL3_Model_Inductives_NestPosMono_1
  CL3_Model_Inductives_NestPosMono_2 CL3_Model_Inductives_NestPosMono_3 CL3_Model_Inductives_StructRecKit_1
  CL3_Model_Inductives_StructRecKit_2 CL3_Model_Inductives_TargetCallLand_1
  CL3_Model_Inductives_TargetCallLand_2 CL3_Model_Inductives_TargetCallLand_3
  CL3_Model_Inductives_TargetCallLand_4
Libs intLib wordsLib Omega

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem wStar_list_index[local]:
  !(L:'V CL_SetTheory_ops) (xs:'V list) rho k.
    CL_SetTheory L ==> k < LENGTH xs ==>
    CL_Semantics_consList xs rho k = EL (LENGTH xs - 1 - k) xs
Proof
  rpt strip_tac >>
  drule CL_Semantics_consList_getD_of_lt >> disch_tac >>
  `LENGTH xs - 1 - k < LENGTH xs` by Omega.OMEGA_TAC >>
  asm_simp_tac (srw_ss()) [CL_List_getD_def, oEL_THM, CL_Option_getD_def]
QED

Theorem wStar_tail_index[local]:
  !xs rho p. LENGTH xs <= p ==>
    CL_Semantics_consList xs rho p = rho (p - LENGTH xs)
Proof
  rpt strip_tac >>
  `p - LENGTH xs + LENGTH xs = p` by Omega.OMEGA_TAC >>
  pop_assum (fn th => CONV_TAC (LAND_CONV (RAND_CONV (REWR_CONV (GSYM th))))) >>
  simp [CL_Semantics_consList_apply_add]
QED

(* Lean: ConLeche.Model.wStar_agree  Model_Inductives_TargetCallLand.lean:149 *)
Theorem CL_Model_wStar_agree:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(nP:num) (hiP:num) (i:num) (rP:num) (B:num) (x:num -> CL_Term_Term) (xs:'V list) (fs:'V list).
       B = rP + LENGTH fs ==>
       LENGTH xs = rP ==>
       nP <= rP ==>
       i <= LENGTH fs ==>
       nP <= hiP ==>
       (!(v:num). v < nP ==> x v = CL_Term_Term_bvar (B - 1 - v)) ==>
       (!(l:num). l < i ==> x (hiP + l) = CL_Term_Term_bvar (B - 1 - (rP + l))) ==>
       (!(rho:num -> 'V) (sigmaW:num -> 'V).
          (!(v:num). v < nP ==> sigmaW (hiP - 1 - v) = CL_List_getD xs v (CL_SetTheory_pt L)) ==>
          (!(q:num). sigmaW (q + hiP) = rho q) ==>
          CL_Semantics_AgreeOff (CL_Model_holeP (hiP + i) nP hiP)
            (CL_Semantics_substE L (CL_Model_substTau (hiP + i) B x) 0 (CL_Semantics_consList (xs ++ fs) rho))
            (CL_Semantics_consList (TAKE i fs) sigmaW)))
Proof
  let
    fun arith qs = MAP_EVERY (fn q => qpat_x_assum q
      (mp_tac o REWRITE_RULE [markerTheory.Abbrev_def])) qs >>
      CONV_TAC Omega.OMEGA_CONV
    fun rew q = qpat_x_assum q (fn th => PURE_REWRITE_TAC [th])
    fun rewrite_when th = mp_tac th >> impl_tac >- first_assum ACCEPT_TAC >>
      disch_then (fn eq => PURE_ONCE_REWRITE_TAC [eq])
    fun list_at args =
      qpat_x_assum `!ys env k. k < LENGTH ys ==> _` (fn th =>
        ASSUME_TAC th >> Q.SPECL_THEN args rewrite_when th)
    fun tail_at args = Q.SPECL_THEN args rewrite_when wStar_tail_index
    fun bvar () = qpat_x_assum `CL_SetTheory L` (fn th =>
      PURE_REWRITE_TAC [MATCH_MP CL_Semantics_interp_bvar th])
  in
  PURE_REWRITE_TAC [CL_Semantics_AgreeOff_def] >>
  rpt (gen_tac ORELSE disch_tac) >>
  rename1 `CL_Semantics_substE _ _ _ _ p = _` >>
  RULE_ASSUM_TAC (REWRITE_RULE [CL_Model_holeP_def]) >>
  SIMP_TAC bool_ss [CL_Semantics_substE_def,
    CL_Semantics_shiftE_zero_zero, prim_recTheory.NOT_LESS_0,
    arithmeticTheory.SUB_0, CL_Model_substTau_def] >>
  `LENGTH (xs ++ fs) = B` by simp [] >>
  `LENGTH (TAKE i fs) = i` by simp [] >>
  drule wStar_list_index >> disch_tac >>
  Cases_on `p < hiP + i` >> first_assum (fn th => REWRITE_TAC [th])
  >- (qabbrev_tac `v = hiP + i - 1 - p` >> Cases_on `v < nP`
      >- (`v < LENGTH xs` by Omega.OMEGA_TAC >>
          `v < LENGTH (xs ++ fs)` by Omega.OMEGA_TAC >>
          `B - 1 - v < LENGTH (xs ++ fs)` by Omega.OMEGA_TAC >>
          `LENGTH (xs ++ fs) - 1 - (B - 1 - v) = v` by Omega.OMEGA_TAC >>
          `LENGTH (TAKE i fs) <= p` by
            (arith [`Abbrev (v = _)`, `v < nP`, `nP <= hiP`,
                    `p < hiP + i`, `LENGTH (TAKE i fs) = i`]) >>
          `p - LENGTH (TAKE i fs) = hiP - 1 - v` by
            (arith [`Abbrev (v = _)`, `v < nP`, `nP <= hiP`,
                    `p < hiP + i`, `LENGTH (TAKE i fs) = i`]) >>
          qpat_x_assum `!z. z < nP ==> x z = _` (fn th => rewrite_when (Q.SPEC `v` th)) >>
          bvar () >> list_at [`xs ++ fs`, `rho`, `B - 1 - v`] >>
          rew `LENGTH (xs ++ fs) - 1 - (B - 1 - v) = v` >>
          tail_at [`TAKE i fs`, `sigmaW`, `p`] >>
          rew `p - LENGTH (TAKE i fs) = hiP - 1 - v` >>
          qpat_x_assum `!z. z < nP ==> sigmaW _ = _` (fn th => rewrite_when (Q.SPEC `v` th)) >>
          simp [EL_APPEND_EQN, CL_List_getD_def, oEL_THM, CL_Option_getD_def]) >>
      `hiP <= v` by Omega.OMEGA_TAC >>
      qabbrev_tac `l = v - hiP` >>
      `v = hiP + l` by (arith [`Abbrev (l = _)`, `hiP <= v`]) >>
      `l < i` by (arith [`Abbrev (v = _)`, `v = hiP + l`, `p < hiP + i`]) >>
      `rP + l < LENGTH (xs ++ fs)` by Omega.OMEGA_TAC >>
      `p < LENGTH (TAKE i fs)` by
        (arith [`Abbrev (v = _)`, `v = hiP + l`, `p < hiP + i`,
                `LENGTH (TAKE i fs) = i`]) >>
      `LENGTH (TAKE i fs) - 1 - p = l` by
        (arith [`Abbrev (v = _)`, `v = hiP + l`, `p < hiP + i`,
                `LENGTH (TAKE i fs) = i`]) >>
      `B - 1 - (rP + l) < LENGTH (xs ++ fs)` by Omega.OMEGA_TAC >>
      `LENGTH (xs ++ fs) - 1 - (B - 1 - (rP + l)) = rP + l` by Omega.OMEGA_TAC >>
      rew `v = hiP + l` >>
      qpat_x_assum `!j. j < i ==> x (hiP + j) = _` (fn th => rewrite_when (Q.SPEC `l` th)) >>
      bvar () >> list_at [`xs ++ fs`, `rho`, `B - 1 - (rP + l)`] >>
      rew `LENGTH (xs ++ fs) - 1 - (B - 1 - (rP + l)) = rP + l` >>
      list_at [`TAKE i fs`, `sigmaW`, `p`] >>
      rew `LENGTH (TAKE i fs) - 1 - p = l` >>
      `~(rP + l < LENGTH xs)` by Omega.OMEGA_TAC >>
      `rP + l - LENGTH xs = l` by Omega.OMEGA_TAC >>
      PURE_REWRITE_TAC [EL_APPEND_EQN] >>
      rew `~(rP + l < LENGTH xs)` >> rew `rP + l - LENGTH xs = l` >>
      simp [EL_TAKE]) >>
  `LENGTH (TAKE i fs) <= p` by Omega.OMEGA_TAC >>
  `p - LENGTH (TAKE i fs) = p - (hiP + i) + hiP` by Omega.OMEGA_TAC >>
  `LENGTH (xs ++ fs) <= p - (hiP + i) + B` by Omega.OMEGA_TAC >>
  `(p - (hiP + i) + B) - LENGTH (xs ++ fs) = p - (hiP + i)` by Omega.OMEGA_TAC >>
  bvar () >> tail_at [`xs ++ fs`, `rho`, `p - (hiP + i) + B`] >>
  tail_at [`TAKE i fs`, `sigmaW`, `p`] >>
  rew `(p - (hiP + i) + B) - LENGTH (xs ++ fs) = p - (hiP + i)` >>
  rew `p - LENGTH (TAKE i fs) = p - (hiP + i) + hiP` >>
  qpat_x_assum `!q. sigmaW (q + hiP) = rho q` (qspec_then `p - (hiP + i)` (fn th => PURE_REWRITE_TAC [th])) >> REFL_TAC
  end
QED
