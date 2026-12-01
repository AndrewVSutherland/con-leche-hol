Theory CL3_Model_Inductives_ContAcc_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Inductives_Positivity CLT_Kernel_Name
  CLT_SetTheory_Core CLT_Term_Syntax CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_Tg CLT_Term_Subst CLT_SetTheory_Derive_Empty
  CL_SetTheory_Derive_Empty_1 CLT_Kernel_Env CLT_SetTheory_Derive_Pt CLT_Kernel_Expr CLT_Semantics_Interp
  CLT_Semantics_Sat CLT_Model_Env_EnvModel CLT_Model_Rules_Motive CLT_Verify_Level CLT_Verify_Shift
  CLT_Model_Currency CLT_Verify_Denote_Lemmas CLT_Kernel_ExprOps CLT_Verify_Denote CLT3_Kernel_Error
  CLT3_Kernel_Env CL_Model_Rules_IotaSoundKit_1 CL_Verify_Shift_2 CLT3_Kernel_ExprOps CL_Verify_Denote_Lemmas_1
  CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4
  CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8
  CL3_Model_Inductives_ContAccFrame_1 CL3_Model_Inductives_ContAccFrame_2 CL3_Model_Inductives_ContAccFrame_3
  CL3_Model_Inductives_ContAccFrame_4 CL3_Model_Inductives_ContAccFrame_5 CL3_Model_Inductives_ContAccFrame_6
  CL3_Model_Inductives_ContAccFrame_7 CL3_Model_Inductives_ContAccFrame_8 CL3_Model_Inductives_ContAccFrame_9
  CL3_Semantics_Inductives_HoleMono_1 CL3_Semantics_Inductives_HoleMono_2 CL3_Model_Inductives_ContLeaf_1
  CL3_Model_Inductives_ContLeaf_2 CL3_Model_Inductives_ContLeaf_3 CL3_Model_Inductives_ContLeaf_4
  CL3_Model_Inductives_ContLeaf_5 CL3_Model_Inductives_ContLeaf_6 CL3_Model_Inductives_ContSem_1
  CL3_Model_Inductives_ContSem_2 CL3_Model_Inductives_ContSem_3 CL3_Model_Inductives_ContSem_4
  CL3_Model_Inductives_ContSem_5 CL3_Model_Inductives_NestPosAcc_1 CL3_Model_Inductives_NestPosAcc_2
  CL3_Model_Inductives_ContFrame_1 CL3_Model_Inductives_ContFrame_2 CL3_Model_Inductives_ContFrame_3
  CL3_Semantics_Inductives_HoleAcc_1 CL3_Semantics_Inductives_HoleAcc_2 CL3_Semantics_Inductives_HoleAcc_3
  CL3_Model_Inductives_ContN2_1 CL3_Model_Inductives_ContN2_2 CL3_Model_Inductives_ContN2_3
  CL3_Model_Inductives_ContN2_4 CL3_Model_Inductives_ContN2_5 CL3_Model_Inductives_ContN2_6
  CL3_Model_Inductives_ContN2_7 CL3_Model_Inductives_ContN2_8 CL3_Model_Inductives_ContN2_9
  CL3_Model_Inductives_ContN2_10 CL3_Model_Env_LfpAcc_1 CL3_Model_Env_LfpAcc_2 CL3_Model_Env_LfpAcc_3
  CL3_Model_Env_LfpAcc_4 CL3_Model_Env_LfpAcc_5 CL3_Model_Env_LfpAcc_6 CL3_Model_Env_LfpAcc_7
  CL3_Model_Env_LfpAcc_8 CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
  CL3_Model_Inductives_NestPosAccKit_1 CL3_Semantics_Tower_FixTower_1 CL3_Semantics_Tower_FixTower_2
  CL3_Semantics_Tower_FixTower_3 CL3_Semantics_Tower_FixTower_4 CL3_Semantics_Tower_FixTower_5
  CL3_Semantics_Tower_FixTower_6 CL3_Semantics_Tower_FixTower_7 CL3_Semantics_Tower_FixTower_8
  CL3_Semantics_Tower_FixTower_9 CL3_Semantics_Tower_FixTower_10 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_CtxOkP_1
  CL3_Model_Inductives_NestPosMono_1 CL3_Model_Inductives_NestPosMono_2 CL3_Model_Inductives_NestPosMono_3
  CL3_Verify_Cached_Erase_1 CL3_Verify_Cached_Erase_2 CL3_Verify_Cached_Erase_3
  CL3_Verify_Inductives_NestScope_1 CL3_Verify_Inductives_NestScope_2 CL3_Kernel_Inductives_Positivity_1
  CL3_Kernel_CheckerBase_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.FrameAccOut.mono  Model_Inductives_ContAcc.lean:50 *)
Theorem CL_Model_FrameAccOut_mono:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (ctx:CL_NestCtx) (prog:CL_NestHole list) (hi:num) (R0:(num -> 'V) -> (num -> 'V) -> bool) (D:'V CL_Model_LfpDatum) (psi:CL_Name -> num) (dsa:CL_Term_Term list) (G:num -> bool) (G':num -> bool).
       CL_Model_FrameAccOut L w ctx prog hi R0 D psi dsa G ==>
       (!(c:num). G' c ==> G c) ==>
       CL_Model_FrameAccOut L w ctx prog hi R0 D psi dsa G')
Proof
  rw [CL_Model_FrameAccOut_def] >> qexists_tac `A` >> metis_tac []
QED

Theorem contacc_unextend_hole:
  !ctx prog k p n. k = LENGTH prog /\ k <= p /\
    CL_Model_HoleQ ctx prog (CL_NestCtx_hiAt ctx 0 + k) p n ==>
    CL_Model_HoleQ ctx [] (CL_NestCtx_hiAt ctx 0) (p - k) n
Proof
  rw [CL_Model_HoleQ_def, CL_NestCtx_hiAt_def]
  >- (qexists_tac `t` >> simp [] >> decide_tac) >>
  `F` suffices_by simp [] >> decide_tac
QED

(* Lean: ConLeche.Model.frameAccOut_unextend  Model_Inductives_ContAcc.lean:57 *)
Theorem CL_Model_frameAccOut_unextend:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (ctx:CL_NestCtx) (prog:CL_NestHole list) (R00:(num -> 'V) -> (num -> 'V) -> bool) (D:'V CL_Model_LfpDatum) (psi:CL_Name -> num) (dsa0:CL_Term_Term list) (G:num -> bool).
       CL_Model_FrameAccOut L w ctx prog (CL_NestCtx_hiAt ctx (LENGTH prog))
         (CL_Model_fitRel L
            (\(sigma:num -> 'V) (sigma':num -> 'V).
               ?(rho:num -> 'V) (rho':num -> 'V).
                 R00 rho rho' /\
                 sigma = CL_Semantics_consList (REPLICATE (LENGTH prog) (CL_SetTheory_empty L)) rho /\
                 sigma' = CL_Semantics_consList (REPLICATE (LENGTH prog) (CL_SetTheory_empty L)) rho')
            D psi (MAP (\(x:CL_Term_Term). CL_Term_Term_liftN (LENGTH prog) x 0) dsa0)
            (CL_NestCtx_hiAt ctx (LENGTH prog)))
         D psi (MAP (\(x:CL_Term_Term). CL_Term_Term_liftN (LENGTH prog) x 0) dsa0) G ==>
       CL_Model_FrameAccOut L w ctx [] (CL_NestCtx_hiAt ctx 0)
         (CL_Model_fitRel L R00 D psi dsa0 (CL_NestCtx_hiAt ctx 0)) D psi dsa0 G)
Proof
  rw [CL_Model_FrameAccOut_def] >>
  qabbrev_tac `pfx = CL_Semantics_consList (REPLICATE (LENGTH prog) (CL_SetTheory_empty L))` >>
  qabbrev_tac `hi = CL_NestCtx_hiAt ctx 0` >>
  qabbrev_tac `h = CL_NestCtx_hiAt ctx (LENGTH prog)` >>
  qabbrev_tac `k = LENGTH prog` >>
  qabbrev_tac `dsa = MAP (\x. CL_Term_Term_liftN k x 0) dsa0` >>
  `h = hi + k` by simp [Abbr`h`, Abbr`hi`, Abbr`k`, CL_NestCtx_hiAt_def] >>
  `!r. CL_Model_keyFrame L dsa h (pfx r) = CL_Model_keyFrame L dsa0 hi r` by
    (drule_then (qspecl_then [`dsa0`,`hi`,`REPLICATE k (CL_SetTheory_empty L)`] mp_tac)
       CL_Model_keyFrame_lift >> simp [Abbr`dsa`, Abbr`pfx`, LENGTH_REPLICATE, Abbr`k`]) >>
  `!r p. pfx r (p + k) = r p` by
    (qspecl_then [`REPLICATE k (CL_SetTheory_empty L)`] mp_tac CL_Semantics_consList_apply_add >>
     simp [Abbr`pfx`, LENGTH_REPLICATE, Abbr`k`]) >>
  `!r r'. CL_Model_fitRel L R00 D psi dsa0 hi r r' ==>
         CL_Model_fitRel L (\s s'. ?u u'. R00 u u' /\ s = pfx u /\ s' = pfx u') D psi dsa h (pfx r) (pfx r')` by
    (rw [CL_Model_fitRel_def, CL_Model_KeyFit_def] >> metis_tac []) >>
  qexists_tac `\r. A (pfx r)` >> simp [] >> conj_tac
  >- (rw [CL_Semantics_InvOn_def] >>
      qpat_x_assum `CL_Semantics_InvOn _ A` (irule o REWRITE_RULE [CL_Semantics_InvOn_def]) >>
      rw [CL_Model_ParamPos_def] >>
      `ctx.nP <= hi` by (simp [Abbr`hi`, CL_NestCtx_hiAt_def]) >>
      `k <= i` by decide_tac >>
      `i = (i - k) + k` by decide_tac >>
      `CL_Model_ParamPos hi ctx.nP (i - k)` by (simp [CL_Model_ParamPos_def] >> decide_tac) >>
      qpat_x_assum `!j. CL_Model_ParamPos hi ctx.nP j ==> _` (qspec_then `i - k` mp_tac) >>
      asm_simp_tac std_ss [] >>
      disch_then (fn th =>
        qpat_x_assum `i = (i - k) + k` (fn eq =>
          ONCE_REWRITE_TAC [eq]) >> simp [th])) >>
  rpt strip_tac >>
  `CL_Model_fitRel L (\s s'. ?u u'. R00 u u' /\ s = pfx u /\ s' = pfx u') D psi dsa h (pfx rho) (pfx rho0)` by metis_tac [] >>
  qpat_x_assum `!c. G c ==> _` (qspecl_then [`c`] mp_tac) >>
  impl_tac >- simp [] >>
  disch_then (qspecl_then [`pfx rho`,`pfx rho0`] mp_tac) >> simp [] >>
  disch_then (qspec_then `i` mp_tac) >> simp [] >>
  disch_then (qspec_then `x` mp_tac) >> simp [] >> strip_tac >>
  `!v. L.Mem v B ==> k <= FST (g v)` by
    (rpt strip_tac >> CCONTR_TAC >>
     `FST (g v) < k` by decide_tac >>
     `pfx rho (FST (g v)) = CL_SetTheory_empty L` by
       (simp [Abbr`pfx`] >> fs [Abbr`k`] >>
        metis_tac [CL_Model_consList_replicate_lt]) >>
     qpat_x_assum `!b. L.Mem b B ==> _` (qspec_then `v` mp_tac) >>
     asm_simp_tac std_ss [CL_Semantics_Holds_def] >>
     metis_tac [CL_Model_foldlApp_empty, CL_SetTheory_not_mem_empty]) >>
  `!r v. L.Mem v B ==>
       (CL_Semantics_Holds L r (FST (g v) - k, SND (g v)) <=> CL_Semantics_Holds L (pfx r) (g v))` by
    (rw [CL_Semantics_Holds_def] >> `FST (g v) = FST (g v) - k + k` by (res_tac >> decide_tac) >>
     metis_tac []) >>
  qexistsl_tac [`B`,`\v. (FST (g v) - k, SND (g v))`] >> simp [] >> conj_tac
  >- (rw [CL_Semantics_Adm_def] >>
      qpat_x_assum `!b. L.Mem b B ==> CL_Semantics_Adm _ _ /\ _` (qspec_then `b` mp_tac) >>
      simp [CL_Semantics_Adm_def] >> strip_tac >>
      `k <= FST (g b)` by res_tac >>
      `k = LENGTH prog` by simp [Abbr`k`] >>
      `hi = CL_NestCtx_hiAt ctx 0` by simp [Abbr`hi`] >>
      metis_tac [contacc_unextend_hole]) >>
  rpt strip_tac >>
  qpat_x_assum `!r. _ ==> _ ==> L.Mem x _` (qspec_then `pfx rho'` mp_tac) >>
  simp [] >> metis_tac []
QED

(* Lean: ConLeche.Model.accConcl_of_frameAccOut  Model_Inductives_ContAcc.lean:135 *)
Theorem CL_Model_accConcl_of_frameAccOut:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(D:'V CL_Model_LfpDatum).
          MEM D (SND mp) ==>
          (!(mm:num).
             mm < D.k ==>
             (!(cv:CL_ConstantVal) (caps:CL_IndCaps).
                CL_Env_findQ env (CL_Model_LfpDatum_member D mm) = SOME (CL_ConstantInfo_indInfo cv caps) ==>
                (!(us:CL_Level list) (dep:num) (b:num).
                   b <= dep ==>
                   (!(ds:CL_Expr list) (is:CL_Expr list) (wa:CL_Term_Term).
                      CL_Verify_denote (FST mp) env phi dep
                        (CL_Expr_mkAppN (CL_Expr_const (CL_Model_LfpDatum_member D mm) us) (ds ++ is)) =
                        SOME wa ==>
                      LENGTH ds = LENGTH (D.params (CL_Level_substFn phi cv.levelParams us)) ==>
                      LENGTH is = LENGTH (D.ids mm (CL_Level_substFn phi cv.levelParams us)) ==>
                      (!(x:CL_Expr). MEM x ds ==> CL_Expr_WScoped b x) ==>
                      (!(dsa:CL_Term_Term list).
                         CL_Verify_DenoteSpine (FST mp) env phi b ds dsa ==>
                         (!(w:num) (ctx:CL_NestCtx) (prog:CL_NestHole list) (Deltaa:CL_Term_Term list) (R:(num -> 'V) -> (num -> 'V) -> bool).
                            CL_Model_HoleRelA L env (FST mp) phi w ctx prog dep Deltaa R ==>
                            CL_Model_Rules_GradedTy L Deltaa wa ==>
                            (!(isa:CL_Term_Term list).
                               CL_Verify_DenoteSpine (FST mp) env phi dep is isa ==>
                               (!(v:CL_Term_Term). MEM v isa ==> CL_Semantics_ConstOn L R v)) ==>
                            (!(sigma:num -> 'V) (sigma':num -> 'V).
                               CL_Model_fitRel L (CL_Semantics_FrameRel_drop R (dep - b)) D
                                 (CL_Level_substFn phi cv.levelParams us) dsa b sigma sigma' ==>
                               D.w (CL_Level_substFn phi cv.levelParams us) = w) ==>
                            (!(G:num -> bool).
                               CL_Model_FrameAccOut L w ctx prog b
                                 (CL_Model_fitRel L (CL_Semantics_FrameRel_drop R (dep - b)) D
                                    (CL_Level_substFn phi cv.levelParams us) dsa b)
                                 D (CL_Level_substFn phi cv.levelParams us) dsa G ==>
                               G mm ==>
                               CL_Model_AccConcl L w ctx prog dep
                                 (CL_Expr_mkAppN (CL_Expr_const (CL_Model_LfpDatum_member D mm) us) (ds ++ is))
                                 (CL_Expr_mkAppN (CL_Expr_const (CL_Model_LfpDatum_member D mm) us) (ds ++ is))
                                 R wa)))))))))
Proof
  rpt strip_tac >>
  `CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp)` by simp [] >>
  `CL_Model_LfpClause L (FST mp) D` by metis_tac [CL_Model_EnvModelM_lfpClause_of_mem] >>
  drule_all_then strip_assume_tac CL_Model_keyLeaf >>
  qabbrev_tac `psi = CL_Level_substFn phi cv.levelParams us` >>
  qabbrev_tac `k = dep - b` >>
  `b + k = dep` by (simp [Abbr`k`] >> decide_tac) >>
  qabbrev_tac `down = (CL_Model_dropV k : (num -> 'V) -> (num -> 'V))` >>
  qabbrev_tac `fr = \rho. CL_Model_keyFrame L dsa b (down rho)` >>
  `!rho. CL_Model_keyFrame L dsa b (down rho) = fr rho` by simp [Abbr`fr`] >>
  qabbrev_tac `ix = \rho. CL_Semantics_tupW L (D.u mm psi) (MAP (CL_Semantics_interp L rho) isa)` >>
  qabbrev_tac `RR = CL_Model_fitRel L (CL_Semantics_FrameRel_drop R k) D psi dsa b` >>
  `!rho rho'. R rho rho' ==> ix rho = ix rho'` by
    (rw [Abbr`ix`] >> AP_TERM_TAC >> irule MAP_CONG >>
     fs [CL_Semantics_ConstOn_def] >> metis_tac []) >>
  `!rho rho'. R rho rho' ==> CL_Semantics_Sat L Deltaa rho /\ CL_Semantics_Sat L Deltaa rho'` by
    fs [CL_Model_HoleRelA_def] >>
  `!rho. CL_Semantics_Sat L Deltaa rho ==>
         CL_Model_KeyFit L D psi dsa b (down rho) /\
         L.Mem (ix rho) (CL_Model_LfpDatum_idx L D psi (fr rho) mm) /\
         CL_Semantics_interp L rho wa = CL_SetTheory_app L (CL_Model_LfpDatum_carrier L D psi (fr rho) mm) (ix rho)` by
    (rpt strip_tac >>
     `CL_Model_WellDenotedTy L rho wa` by fs [CL_Model_Rules_GradedTy_def, Abbr`down`] >>
     qpat_x_assum `!r. CL_Model_WellDenotedTy L r wa ==> _` (qspec_then `rho` mp_tac) >>
     simp [Abbr`down`, Abbr`fr`, Abbr`ix`, CL_Model_KeyFit_def, CL_Model_LfpDatum_FrFit_def,
       CL_Model_LfpDatum_idx_def] >> metis_tac [CL_Semantics_tupW_mem]) >>
  `!rho rho'. R rho rho' ==> RR (down rho) (down rho')` by
    (rw [Abbr`RR`, CL_Model_fitRel_def]
     >- (rw [CL_Semantics_FrameRel_drop_def, Abbr`down`, CL_Model_dropV_def] >>
         qexistsl_tac [`rho`,`rho'`] >> simp [FUN_EQ_THM, CL_Model_dropV_def])
     >> metis_tac []) >>
  qpat_x_assum `CL_Model_FrameAccOut _ _ _ _ _ _ _ _ _ _` mp_tac >>
  simp [CL_Model_FrameAccOut_def] >> strip_tac >>
  simp [CL_Model_AccConcl_def, CL_Model_outMent_self] >> conj_tac
  >- (rw [CL_Semantics_PtOn_def] >>
      `CL_Semantics_Sat L Deltaa rho /\ RR (down rho) (down rho')` by metis_tac [] >>
      `D.w psi <> 0` by metis_tac [] >>
      `mm < D.N` by (fs [CL_Model_LfpClause_def] >> decide_tac) >>
      `CL_Semantics_Sat L (REVERSE (D.params psi)) (fr rho) /\
       L.Mem (ix rho) (CL_Model_LfpDatum_idx L D psi (fr rho) mm) /\
       L.Mem (CL_SetTheory_pt L) (CL_SetTheory_app L (CL_Model_LfpDatum_carrier L D psi (fr rho) mm) (ix rho))` by
        (qpat_x_assum `!r. CL_Semantics_Sat L Deltaa r ==> _` (qspec_then `rho` mp_tac) >>
         simp [CL_Model_KeyFit_def, CL_Model_LfpDatum_FrFit_def, Abbr`fr`] >> metis_tac []) >>
      drule_all_then strip_assume_tac CL_Model_LfpClause_carrier_case >>
      fs [CL_Model_LfpClause_def] >> metis_tac []) >>
  qexists_tac `\rho. A (down rho)` >> simp [CL_Semantics_SizeOn_def, CL_Semantics_SmallAt_def] >> conj_tac
  >- (rw [CL_Semantics_AccOn_def] >>
      `CL_Semantics_Sat L Deltaa rho /\ RR (down rho) (down rho0)` by metis_tac [] >>
      `L.Mem (ix rho) (CL_Model_LfpDatum_idx L D psi (fr rho) mm) /\
       L.Mem x (CL_SetTheory_app L (CL_Model_LfpDatum_carrier L D psi (fr rho) mm) (ix rho))` by metis_tac [] >>
      qpat_x_assum `!c. G c ==> _` (qspec_then `mm` mp_tac) >> simp [] >>
      disch_then (qspecl_then [`down rho`,`down rho0`] mp_tac) >> simp [] >>
      disch_then (qspec_then `ix rho` mp_tac) >> simp [] >>
      disch_then (qspec_then `x` mp_tac) >> simp [] >> strip_tac >>
      `!r v. CL_Semantics_Holds L (down r) (g v) <=> CL_Semantics_Holds L r (FST (g v) + k, SND (g v))` by
        simp [CL_Semantics_Holds_def, Abbr`down`, CL_Model_dropV_def] >>
      qexistsl_tac [`B`,`\v. (FST (g v) + k,SND (g v))`] >> simp [] >> conj_tac
      >- (rw [CL_Semantics_Adm_def] >>
          qpat_x_assum `!v. L.Mem v B ==> CL_Semantics_Adm _ _ /\ _` (qspec_then `b'` mp_tac) >>
          simp [CL_Semantics_Adm_def] >> strip_tac >>
          qspecl_then [`ctx`,`prog`,`b`,`k`,`FST (g b')`,`LENGTH (FST (SND (g b')))`]
            mp_tac CL_Model_holeQ_shift >> simp [ADD_COMM]) >>
      rpt strip_tac >>
      `CL_Semantics_Sat L Deltaa rho' /\ RR (down rho) (down rho') /\ ix rho = ix rho'` by metis_tac [] >>
      qpat_x_assum `!r. RR (down rho) r ==> _` (qspec_then `down rho'` mp_tac) >> simp [] >>
      simp [] >>
      metis_tac []) >>
  rw [CL_Semantics_InvOn_def] >>
  qpat_x_assum `CL_Semantics_InvOn _ A` (irule o REWRITE_RULE [CL_Semantics_InvOn_def]) >>
  rw [CL_Model_ParamPos_def, Abbr`down`, CL_Model_dropV_def] >>
  qpat_x_assum `!i. CL_Model_MentP _ _ _ _ i ==> _` irule >>
  simp [CL_Model_MentP_def] >> disj2_tac >> decide_tac
QED

(* Lean: ConLeche.Model.FrameAccOut.progNil  Model_Inductives_ContAcc.lean:210 *)
Theorem CL_Model_FrameAccOut_progNil:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (ctx:CL_NestCtx) (prog:CL_NestHole list) (hi:num) (R0:(num -> 'V) -> (num -> 'V) -> bool) (D:'V CL_Model_LfpDatum) (psi:CL_Name -> num) (dsa:CL_Term_Term list) (G:num -> bool).
       CL_Model_FrameAccOut L w ctx [] hi R0 D psi dsa G ==>
       CL_Model_FrameAccOut L w ctx prog hi R0 D psi dsa G)
Proof
  rw [CL_Model_FrameAccOut_def] >> qexists_tac `A` >> asm_simp_tac std_ss [] >>
  rpt strip_tac >> first_x_assum (drule_all_then strip_assume_tac) >>
  qexistsl_tac [`B`,`g`] >> fs [] >>
  rw [CL_Semantics_Adm_def] >> metis_tac [CL_Model_holeQ_nil, CL_Semantics_Adm_def]
QED

(* Lean: ConLeche.Model.KeyAcc  Model_Inductives_ContAcc.lean:222 *)
Definition CL_Model_KeyAcc_def:
  CL_Model_KeyAcc (L:'V CL_SetTheory_ops) (env:CL_Env)
    (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)
    (phi:CL_Name -> num) (w:num) (ctx:CL_NestCtx) (key:CL_NestKey) <=>
    ?(D:'V CL_Model_LfpDatum).
      MEM D (SND mp) /\
      (?(mm:num).
         mm < D.k /\ CL_Model_LfpDatum_member D mm = key.cname /\
         (!(cv:CL_ConstantVal) (caps:CL_IndCaps).
            CL_Env_findQ env key.cname = SOME (CL_ConstantInfo_indInfo cv caps) ==>
            LENGTH key.lvls = LENGTH cv.levelParams ==>
            ALL_DISTINCT cv.levelParams /\
            LENGTH (D.params (CL_Level_substFn phi cv.levelParams key.lvls)) = LENGTH key.ds /\
            (!(Delta0:CL_Term_Term list) (R00:(num -> 'V) -> (num -> 'V) -> bool).
               CL_Model_HoleRelA L env (FST mp) phi w ctx [] (CL_NestCtx_hiAt ctx 0) Delta0 R00 ==>
               LENGTH Delta0 = CL_NestCtx_hiAt ctx 0 ==>
               (!(x:CL_Expr). MEM x key.ds ==> CL_Model_CtxOkP L env (FST mp) phi (CL_NestCtx_hiAt ctx 0) Delta0 x) ==>
               (!(dsa:CL_Term_Term list).
                  CL_Verify_DenoteSpine (FST mp) env phi (CL_NestCtx_hiAt ctx 0) key.ds dsa ==>
                  (!(rho:num -> 'V) (rho':num -> 'V).
                     CL_Model_fitRel L R00 D (CL_Level_substFn phi cv.levelParams key.lvls) dsa
                       (CL_NestCtx_hiAt ctx 0) rho rho' ==>
                     D.w (CL_Level_substFn phi cv.levelParams key.lvls) = w) /\
                  CL_Model_FrameAccOut L w ctx [] (CL_NestCtx_hiAt ctx 0)
                    (CL_Model_fitRel L R00 D (CL_Level_substFn phi cv.levelParams key.lvls) dsa
                       (CL_NestCtx_hiAt ctx 0))
                    D (CL_Level_substFn phi cv.levelParams key.lvls) dsa (\(c:num). c = mm)))))
End

(* Lean: ConLeche.Model.contHit_acc  Model_Inductives_ContAcc.lean:246 *)
Theorem CL_Model_contHit_acc:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(w:num) (FF:num) (ctx:CL_NestCtx).
          CL_Model_ContCover L env (SND mp) ctx ==>
          (!(prog:CL_NestHole list) (dep:num).
             CL_NestCtx_hiAt ctx (LENGTH prog) <= dep ==>
             (!(n:CL_Name) (us:CL_Level list) (ds:CL_Expr list) (is:CL_Expr list) (wa:CL_Term_Term).
                CL_Verify_denote (FST mp) env phi dep (CL_Expr_mkAppN (CL_Expr_const n us) (ds ++ is)) = SOME wa ==>
                (!(Deltaa:CL_Term_Term list) (R:(num -> 'V) -> (num -> 'V) -> bool).
                   CL_Model_CtxOkP L env (FST mp) phi dep Deltaa (CL_Expr_mkAppN (CL_Expr_const n us) (ds ++ is)) ==>
                   CL_Model_Rules_GradedTy L Deltaa wa ==>
                   CL_Model_HoleRelA L env (FST mp) phi w ctx prog dep Deltaa R ==>
                   (!(isa:CL_Term_Term list).
                      CL_Verify_DenoteSpine (FST mp) env phi dep is isa ==>
                      (!(v:CL_Term_Term). MEM v isa ==> CL_Semantics_ConstOn L R v)) ==>
                   (!(x:CL_Expr).
                      MEM x ds ==>
                      CL_Expr_WScoped (CL_NestCtx_hiAt ctx (LENGTH prog)) x /\ CL_Expr_looseBVarsBounded 0 x) ==>
                   (!(x:CL_Expr). MEM x ds ==> CL_Expr_fvarB x <= CL_NestCtx_hiAt ctx 0) ==>
                   (!(nI:num) (cty:CL_Expr).
                      CL_nestInstType_CheckM ctx (CL_fueledOps CL_CheckMode_verified FF) env
                        (CL_NestCtx_hiAt ctx (LENGTH prog))
                        (<| cname := n ; lvls := us ; ds := ds |> : CL_NestKey) = CL_Except_ok (nI, cty) ==>
                      LENGTH is = nI ==>
                      CL_Model_KeyAcc L env mp phi w ctx (<| cname := n ; lvls := us ; ds := ds |> : CL_NestKey) ==>
                      CL_Model_AccConcl L w ctx prog dep
                        (CL_Expr_mkAppN (CL_Expr_const n us) (ds ++ is))
                        (CL_Expr_mkAppN (CL_Expr_const n us) (ds ++ is)) R wa))))))
Proof
  rpt strip_tac >>
  `CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp)` by simp [] >>
  qpat_x_assum `CL_Model_KeyAcc _ _ _ _ _ _ _` mp_tac >> simp [CL_Model_KeyAcc_def] >> strip_tac >>
  gvs [] >>
  `CL_Model_LfpStored L env D` by fs [CL_Model_EnvModelM_def] >>
  `?cv caps. CL_Env_findQ env (CL_Model_LfpDatum_member D mm) = SOME (CL_ConstantInfo_indInfo cv caps)` by
    fs [CL_Model_LfpStored_def] >>
  qabbrev_tac `hi = CL_NestCtx_hiAt ctx 0` >>
  qabbrev_tac `h = CL_NestCtx_hiAt ctx (LENGTH prog)` >>
  `hi <= dep` by (fs [Abbr`hi`, Abbr`h`, CL_NestCtx_hiAt_def] >> decide_tac) >>
  `!x. MEM x ds ==> CL_Expr_WScoped hi x` by
    metis_tac [CL_WScoped_of_fvarsBelow, CL_Expr_fvarB_le] >>
  drule_then strip_assume_tac CL_Verify_denote_mkAppN_inv >>
  `LENGTH us = LENGTH cv.levelParams` by
    (drule_all CL_Model_Rules_denote_const_arityK >> simp [CL_ConstantInfo_toConstantVal_def]) >>
  drule_all_then strip_assume_tac CL_Model_DenoteSpine_split >>
  `?dsa0. CL_Verify_DenoteSpine (FST mp) env phi hi ds dsa0` by
    metis_tac [CL_Model_DenoteSpine_unlift] >>
  `?dsa. CL_Verify_DenoteSpine (FST mp) env phi h ds dsa` by
    metis_tac [CL_Model_DenoteSpine_unlift] >>
  qabbrev_tac `psi = CL_Level_substFn phi cv.levelParams us` >>
  qpat_x_assum `!cv caps. CL_Env_findQ _ _ = _ ==> _` (qspecl_then [`cv`,`caps`] mp_tac) >>
  simp [] >> strip_tac >>
  `LENGTH (D.ids mm psi) = LENGTH is` by
    (fs [Abbr`psi`] >>
     qspec_then `L` mp_tac CL_Model_ContCover_idsLen >> simp [] >>
     disch_then (qspecl_then [`env`,`phi`,`mp`] mp_tac) >> simp [] >>
     disch_then (qspec_then `ctx` mp_tac) >> simp [] >>
     disch_then (qspecl_then [`FF`,`D`] mp_tac) >> simp [] >>
     disch_then (qspec_then `mm` mp_tac) >> simp [] >>
     disch_then (qspecl_then [`h`,`us`,`ds`,`LENGTH is`,`cty`] mp_tac) >> simp [] >>
     disch_then (qspec_then `dsa` mp_tac) >> simp []) >>
  qabbrev_tac `Delta0 = DROP (dep - hi) Deltaa` >>
  qabbrev_tac `R00 = CL_Semantics_FrameRel_drop R (dep - hi)` >>
  `CL_Model_HoleRelA L env (FST mp) phi w ctx [] hi Delta0 R00` by
    (simp [Abbr`Delta0`, Abbr`R00`, Abbr`hi`] >> metis_tac [CL_Model_HoleRelA_dropBase]) >>
  `LENGTH Delta0 = hi` by (fs [CL_Model_CtxOkP_def, Abbr`Delta0`, LENGTH_DROP] >> decide_tac) >>
  `!x. MEM x ds ==> CL_Model_CtxOkP L env (FST mp) phi hi Delta0 x` by
    (rw [Abbr`Delta0`] >>
     `!l. MEM l (CL_Expr_fvarLeaves x) ==>
          MEM l (CL_Expr_fvarLeaves (CL_Expr_mkAppN (CL_Expr_const (CL_Model_LfpDatum_member D mm) us) (ds ++ is))) /\ FST l < hi` by
       metis_tac [CL_Model_leaves_mkAppN_arg, MEM_APPEND, CL_Expr_fvarLeaves_lt_of_wscoped] >>
     metis_tac [CL_Model_CtxOkP_drop]) >>
  qpat_x_assum `!d r. CL_Model_HoleRelA _ _ _ _ _ _ [] _ d r ==> _` (qspecl_then [`Delta0`,`R00`] mp_tac) >>
  simp [] >> disch_then (qspec_then `dsa0` mp_tac) >> simp [] >> strip_tac >>
  `CL_Model_FrameAccOut L w ctx prog hi (CL_Model_fitRel L R00 D psi dsa0 hi) D psi dsa0 (\c. c = mm)` by
    metis_tac [CL_Model_FrameAccOut_progNil] >>
  irule CL_Model_accConcl_of_frameAccOut >>
  simp [] >> qexistsl_tac [`Deltaa`,`\c:num. c = mm`,`hi`,`caps`,`cv`,`dsa0`,`env`,`mp`,`phi`] >>
  fs [Abbr`psi`, Abbr`R00`] >> metis_tac []
QED
