Theory CL3_Model_Inductives_ContCtor_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Semantics_Interp CLT_SetTheory_Core CLT_Kernel_Expr CLT_Kernel_Name CL_Verify_Denote_1
  CLT3_Kernel_Inductives_Positivity CLT_Kernel_ExprOps CLT_Term_Subst CL_Verify_InferLemmas_1 CLT_Kernel_Env
  CLT_Model_Env_EnvModel CL_Verify_Denote_Lemmas_1 CLT_Verify_Shift CLT_Verify_Denote_Lemmas CLT_Verify_Denote
  CLT_SetModel_TupleTower CLT_Semantics_Tower_TowerKit CLT_Semantics_Sat CL3_Semantics_SubstAV_1
  CL3_Semantics_SubstAV_2 CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
  CL3_Model_Inductives_NestPosMono_1 CL3_Model_Inductives_NestPosMono_2 CL3_Model_Inductives_NestPosMono_3
  CL3_Kernel_Inductives_Positivity_1 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3
  CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7
  CL3_Model_Env_BlockLfp_8 CL3_Semantics_Inductives_HoleMono_1 CL3_Semantics_Inductives_HoleMono_2
  CL3_Semantics_Inductives_FieldsEqOn_1 CL3_Model_Inductives_ContN2_1 CL3_Model_Inductives_ContN2_2
  CL3_Model_Inductives_ContN2_3 CL3_Model_Inductives_ContN2_4 CL3_Model_Inductives_ContN2_5
  CL3_Model_Inductives_ContN2_6 CL3_Model_Inductives_ContN2_7 CL3_Model_Inductives_ContN2_8
  CL3_Model_Inductives_ContN2_9 CL3_Model_Inductives_ContN2_10
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.substE_consList  Model_Inductives_ContCtor.lean:43 *)
Theorem CL_Model_substE_consList:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(tau:num -> CL_Term_Term) (fs:'V list) (k:num) (sigma:num -> 'V).
       CL_Semantics_substE L tau (k + LENGTH fs) (CL_Semantics_consList fs sigma) =
         CL_Semantics_consList fs (CL_Semantics_substE L tau k sigma))
Proof
  rpt strip_tac >>
  `k + LENGTH fs = LENGTH fs + k` by simp [ADD_COMM] >>
  asm_rewrite_tac [] >> metis_tac [CL_Semantics_substE_consList]
QED

(* Lean: ConLeche.Model.resIdx_constOn  Model_Inductives_ContCtor.lean:53 *)
Theorem CL_Model_resIdx_constOn:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(phi:CL_Name -> num) (D:'V CL_Model_LfpDatum) (psi:CL_Name -> num) (c:num) (j:num) (nF:num) (ctx:CL_NestCtx) (hi':num) (cur:CL_Expr) (tau:num -> CL_Term_Term) (p:num).
          CL_Term_Term_liftN nF (tau (D.k - 1 - c)) 0 = CL_Term_Term_bvar p ==>
          (!(Rx:(num -> 'V) -> (num -> 'V) -> bool).
             CL_Model_ResultAt L env m phi ctx.nP hi' (hi' + nF) cur Rx
               (CL_Term_Term_substAV tau
                  (CL_Term_Term_mkAppN (CL_Term_Term_bvar (nF + (D.k - 1 - c))) (D.resIdx psi c j))
                  nF) ==>
             CL_nestResHead cur ==>
             EVERY (\(x:CL_Expr). ~CL_Expr_nestOcc ctx.names ctx.nP hi' x) (CL_Expr_getAppArgs cur) ==>
             (!(e:CL_Term_Term).
                MEM e (D.resIdx psi c j) ==> CL_Semantics_ConstOn L Rx (CL_Term_Term_substAV tau e nF)))))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  PURE_REWRITE_TAC [CL_Model_ResultAt_def] >> rpt strip_tac >>
  `?i ty. CL_Expr_getAppFn cur = CL_Expr_fvar i ty` by
    (fs [CL_nestResHead_def] >> Cases_on `CL_Expr_getAppFn cur` >> fs []) >>
  `CL_Term_Term_substAV tau
      (CL_Term_Term_mkAppN (CL_Term_Term_bvar (nF + (D.k - 1 - c))) (D.resIdx psi c j)) nF =
    CL_Term_Term_mkAppN (CL_Term_Term_bvar p)
      (MAP (\x. CL_Term_Term_substAV tau x nF) (D.resIdx psi c j))` by
    fs [CL_Term_Term_substAV_mkAppN, CL_Term_Term_substAV_bvar_ge,
        ADD_SUB2, LESS_EQ_ADD] >>
  `CL_Expr_mkAppN (CL_Expr_fvar i ty) (CL_Expr_getAppArgs cur) = cur` by
    (qspec_then `cur` mp_tac CL_Expr_mkAppN_getApp >> asm_rewrite_tac []) >>
  `CL_Expr_WScoped (hi' + nF) (CL_Expr_mkAppN (CL_Expr_fvar i ty) (CL_Expr_getAppArgs cur))` by
    asm_rewrite_tac [] >>
  `!a. MEM a (CL_Expr_getAppArgs cur) ==> CL_Expr_WScoped (hi' + nF) a` by
    (qpat_x_assum `CL_Expr_WScoped _ (CL_Expr_mkAppN _ _)`
       (assume_tac o CONJUNCT2 o MATCH_MP CL_Model_wScoped_mkAppN) >> asm_rewrite_tac []) >>
  `CL_Verify_denote m env phi (hi' + nF)
      (CL_Expr_mkAppN (CL_Expr_fvar i ty) (CL_Expr_getAppArgs cur)) =
      SOME (CL_Term_Term_mkAppN (CL_Term_Term_bvar p)
        (MAP (\x. CL_Term_Term_substAV tau x nF) (D.resIdx psi c j)))` by
    (qpat_assum `CL_Term_Term_substAV _ _ _ = _` (fn hs =>
       qpat_assum `CL_Verify_denote _ _ _ _ cur = SOME _` (fn hrd =>
         mp_tac (SUBS [hs] hrd))) >> asm_rewrite_tac []) >>
  qpat_x_assum `CL_Verify_denote _ _ _ _ (CL_Expr_mkAppN _ _) = SOME _`
    (strip_assume_tac o MATCH_MP CL_Verify_denote_mkAppN_inv) >>
  fs [CL_Verify_denote_fvar] >>
  qpat_x_assum `CL_Term_Term_bvar _ = fa` (SUBST_ALL_TAC o SYM) >>
  drule CL_Model_mkAppN_bvar_inj >> strip_tac >>
  qpat_assum `CL_SetTheory L` (fn hL =>
    qpat_assum `CL_Model_EnvModel L env m` (fn hm =>
      qpat_x_assum `CL_Verify_DenoteSpine _ _ _ _ _ _` (fn hsp =>
        let
          val th0 = MP (Q.SPEC `L` CL_Model_constOn_spine) hL
          val th1 = MP (Q.SPECL [`env`, `m`] th0) hm
          val th2 = Q.SPECL [`phi`, `(ctx:CL_NestCtx).names`, `(ctx:CL_NestCtx).nP`,
            `hi'`, `hi' + nF`, `Rx`] th1
          val (hag, rest) = dest_imp (concl th2)
          val (hle, _) = dest_imp rest
          val th3 = UNDISCH (UNDISCH th2)
          val (_, args) = strip_comb (concl hsp)
          val th4 = MP (SPECL (List.drop (args, 4)) th3) hsp
        in
          mp_tac (DISCH hag (DISCH hle th4))
        end))) >>
  qpat_x_assum `MAP _ _ = vs` (SUBST_ALL_TAC o SYM) >>
  fs [EVERY_MEM, MEM_MAP, LESS_EQ_ADD] >> metis_tac []
QED

(* Lean: ConLeche.Model.ctor_transfer  Model_Inductives_ContCtor.lean:88 *)
Theorem CL_Model_ctor_transfer:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(phi:CL_Name -> num) (D:'V CL_Model_LfpDatum) (psi:CL_Name -> num) (c:num) (j:num) (nF:num) (ctx:CL_NestCtx) (hi':num) (cur:CL_Expr) (ab:CL_Term_Term list) (Delta:CL_Term_Term list).
          CL_Semantics_FieldsEqOn L Delta ab (D.fields psi c j) ==>
          LENGTH ab = nF ==>
          (!(tau:num -> CL_Term_Term) (p:num).
             CL_Term_Term_liftN nF (tau (D.k - 1 - c)) 0 = CL_Term_Term_bvar p ==>
             (!(R':(num -> 'V) -> (num -> 'V) -> bool).
                CL_Model_PiPosThen L (CL_Model_ResultAt L env m phi ctx.nP hi' (hi' + nF) cur) nF R'
                  (CL_Semantics_mkPisAV (CL_Term_Term_substTele tau 0 ab)
                     (CL_Term_Term_substAV tau
                        (CL_Term_Term_mkAppN (CL_Term_Term_bvar (nF + (D.k - 1 - c))) (D.resIdx psi c j))
                        (LENGTH ab))) ==>
                CL_nestResHead cur ==>
                EVERY (\(x:CL_Expr). ~CL_Expr_nestOcc ctx.names ctx.nP hi' x) (CL_Expr_getAppArgs cur) ==>
                (!(sigmaS:num -> 'V) (sigmaL:num -> 'V) (rhopS:num -> 'V) (rhopL:num -> 'V) (XS:num -> 'V) (XL:num -> 'V).
                   R' sigmaS sigmaL ==>
                   CL_Semantics_substE L tau 0 sigmaS = CL_Model_LfpDatum_frame L D psi rhopS XS ==>
                   CL_Semantics_substE L tau 0 sigmaL = CL_Model_LfpDatum_frame L D psi rhopL XL ==>
                   CL_Semantics_Sat L Delta (CL_Model_LfpDatum_frame L D psi rhopS XS) ==>
                   CL_Semantics_Sat L Delta (CL_Model_LfpDatum_frame L D psi rhopL XL) ==>
                   (!(t:'V) (fs:'V list).
                      CL_Model_LfpDatum_HFits L D psi rhopS XS t c j fs ==>
                      CL_Model_LfpDatum_HFits L D psi rhopL XL t c j fs))))))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  rpt strip_tac >>
  qpat_x_assum `CL_Model_LfpDatum_HFits _ _ _ _ _ _ _ _ _` mp_tac >>
  PURE_REWRITE_TAC [CL_Model_LfpDatum_HFits_def] >> strip_tac >>
  `LENGTH (CL_Term_Term_substTele tau 0 ab) = nF` by
    fs [CL_Model_substTele_length] >>
  `CL_Semantics_TeleMonoOn L R' (CL_Term_Term_substTele tau 0 ab) /\
   CL_Model_ResultAt L env m phi ctx.nP hi' (hi' + nF) cur
     (CL_Semantics_FrameRel_underTele L R' (CL_Term_Term_substTele tau 0 ab))
     (CL_Term_Term_substAV tau
       (CL_Term_Term_mkAppN (CL_Term_Term_bvar (nF + (D.k - 1 - c))) (D.resIdx psi c j)) nF)` by
    (qpat_assum `CL_SetTheory L` (fn hL =>
       qpat_assum `CL_Model_PiPosThen _ _ _ _ _` (fn hw =>
         let
           val (_, args) = strip_comb (concl hw)
           val [_, pred, _, r, pis] = args
           val (tele, body) = (rand (rator pis), rand pis)
         in
           mp_tac (SPECL [pred, tele, r, body]
             (MATCH_MP CL_Model_piPosThen_mkPisAV hL))
         end)) >>
     fs [CL_Model_substTele_length]) >>
  `CL_Semantics_SpineFit L sigmaS (CL_Term_Term_substTele tau 0 ab) fs` by
    (fs [CL_Semantics_spineFit_substTele] >>
     metis_tac [CL_Semantics_FieldsEqOn_spineFit_iff]) >>
  `CL_Semantics_SpineFit L sigmaL (CL_Term_Term_substTele tau 0 ab) fs` by
    metis_tac [CL_Semantics_spineFit_mono] >>
  `CL_Semantics_SpineFit L (CL_Model_LfpDatum_frame L D psi rhopL XL) (D.fields psi c j) fs` by
    metis_tac [CL_Semantics_FieldsEqOn_spineFit_iff, CL_Semantics_spineFit_substTele] >>
  asm_rewrite_tac [] >> rpt strip_tac >>
  qpat_x_assum `!l. l < _ ==> ?e. _` (qspec_then `l` mp_tac) >>
  asm_rewrite_tac [] >> strip_tac >>
  qexists_tac `e` >> asm_rewrite_tac [] >>
  `MEM e (D.resIdx psi c j)` by fs [oEL_EQ_EL, EL_MEM] >>
  `CL_Semantics_FrameRel_underTele L R' (CL_Term_Term_substTele tau 0 ab)
      (CL_Semantics_consList fs sigmaS) (CL_Semantics_consList fs sigmaL)` by
    metis_tac [CL_Semantics_FrameRel_underTele_consList] >>
  `CL_Semantics_ConstOn L
     (CL_Semantics_FrameRel_underTele L R' (CL_Term_Term_substTele tau 0 ab))
     (CL_Term_Term_substAV tau e nF)` by
    metis_tac [CL_Model_resIdx_constOn] >>
  `nF = LENGTH fs` by metis_tac [CL_Semantics_SpineFit_length_eq] >>
  `!sigma. CL_Semantics_substE L tau (LENGTH fs) (CL_Semantics_consList fs sigma) =
           CL_Semantics_consList fs (CL_Semantics_substE L tau 0 sigma)` by
    (drule CL_Model_substE_consList >>
     disch_then (qspecl_then [`tau`, `fs`, `0`] mp_tac) >> simp []) >>
  qpat_x_assum `CL_Semantics_ConstOn _ _ _` mp_tac >>
  PURE_REWRITE_TAC [CL_Semantics_ConstOn_def] >>
  disch_then (qspecl_then [`CL_Semantics_consList fs sigmaS`,
    `CL_Semantics_consList fs sigmaL`] mp_tac) >>
  asm_rewrite_tac [] >>
  fs [CL_Semantics_interp_substAV]
QED
