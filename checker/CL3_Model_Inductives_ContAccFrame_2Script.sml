Theory CL3_Model_Inductives_ContAccFrame_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT3_Kernel_Inductives_Positivity CLT_Kernel_CoreDefs CLT_Kernel_Expr CLT_Kernel_Name CLT_Semantics_Interp
  CL_Verify_Denote_IndFrame_1 CL_Verify_Denote_Shift_2 CLT_Kernel_ExprOps CL_Verify_Denote_ErasedEq_1
  CLT_Semantics_Tower_TowerKit CLT_Semantics_Sat CLT_Kernel_Env CLT_SetTheory_Core CL_Kernel_ExprOps_1
  CLT_Model_Env_EnvModel CLT_SetTheory_Derive_Empty CLT_Verify_Shift CL_Verify_Subst_1 CLT_Verify_Denote
  CL3_Model_Inductives_NestPosAcc_1 CL3_Model_Inductives_NestPosAcc_2 CL3_Model_Inductives_NestPosOut_1
  CL3_Model_Inductives_NestPosMono_1 CL3_Model_Inductives_NestPosMono_2 CL3_Model_Inductives_NestPosMono_3
  CL3_Kernel_Inductives_Positivity_1 CL3_Model_Inductives_PosDerivShape_1 CL3_Semantics_Inductives_TeleAcc_1
  CL3_Semantics_Inductives_TeleAcc_2 CL3_Semantics_Inductives_TeleAcc_3 CL3_Model_Inductives_BlockAccRun_1
  CL3_Model_Inductives_BlockAccRun_2 CL3_Model_Inductives_BlockAccRun_3 CL3_Model_Inductives_DeclaredShapes_1
  CL3_Model_Inductives_DeclaredShapes_2 CL3_Model_Inductives_DeclaredShapes_3
  CL3_Model_Inductives_DeclaredShapes_4 CL3_Semantics_NoBVar_1 CL3_Semantics_Inductives_HoleMono_1
  CL3_Semantics_Inductives_HoleMono_2 CL3_Semantics_Inductives_FieldsEqOn_1 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_Verify_Inductives_NestCallSyn_1 CL3_Verify_Inductives_NestCallSyn_2
  CL3_Semantics_Inductives_HoleAcc_1 CL3_Semantics_Inductives_HoleAcc_2 CL3_Semantics_Inductives_HoleAcc_3
  CL3_Model_Inductives_ContAccFrame_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

fun only_arith pats =
  map_every (fn pat => qpat_assum pat mp_tac) pats >>
  POP_ASSUM_LIST (K ALL_TAC) >> intLib.ARITH_TAC;

(* Lean: ConLeche.Model.walkTele_acc  Model_Inductives_ContAccFrame.lean:105 *)
Theorem CL_Model_walkTele_acc:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(phi:CL_Name -> num) (w:num) (ctx:CL_NestCtx) (prog:CL_NestHole list) (b:num).
          CL_NestCtx_hiAt ctx (LENGTH prog) = b ==>
          (!(nF:num) (res:CL_Expr) (ks:CL_NestFieldKind list) (nds:CL_Expr list).
             LENGTH nds = nF ==>
             CL_Expr_looseBVarsBounded 0 res ==>
             (!(i:num).
                i < nF ==>
                CL_List_getD ks i CL_NestFieldKind_ordinary <> CL_NestFieldKind_ordinary ==>
                ~CL_structUsedLater (CL_closeTelescope nds b res) 0 i) ==>
             (!(Delta:CL_Term_Term list) (R:(num -> 'V) -> (num -> 'V) -> bool) (abD:CL_Term_Term list) (B:CL_Term_Term).
                LENGTH abD = nF ==>
                (!(rho:num -> 'V) (rho0:num -> 'V).
                   R rho rho0 ==> CL_Semantics_Sat L Delta rho /\ CL_Semantics_Sat L Delta rho0) ==>
                (!(rho:num -> 'V) (rho0:num -> 'V).
                   R rho rho0 ==> w <> 0 ==> CL_Semantics_FieldsBound L w rho abD) ==>
                CL_Model_PiAccThen L w ctx prog (CL_Model_ResultAt L env m phi ctx.nP b (b + nF) res) nF b
                  nds
                  R
                  (CL_Semantics_mkPisAV abD B) ==>
                CL_Model_OutTele L env m phi ctx prog ks nds b Delta (CL_Semantics_mkPisAV abD B) ==>
                (?(Af:num -> (num -> 'V) -> 'V) (N:CL_Term_Term list).
                   CL_Semantics_FieldsEqOn L Delta abD N /\
                   CL_Semantics_TeleAccP L w Af 0 (CL_Model_HoleQ ctx prog b) R N /\
                   (!(l:num) (tau:num -> 'V) (tau':num -> 'V).
                      CL_Semantics_TAgrM 0 (CL_Model_ParamPos b ctx.nP)
                        (\(l1:num).
                           CL_List_getD ks l1 CL_NestFieldKind_ordinary = CL_NestFieldKind_ordinary)
                        l
                        tau
                        tau' ==>
                      Af l tau = Af l tau') /\
                   (!(i:num) (G:CL_Term_Term).
                      oEL i N = SOME G ==>
                      CL_List_getD ks i CL_NestFieldKind_ordinary = CL_NestFieldKind_ordinary ==>
                      (!(tau:num -> 'V) (tau':num -> 'V).
                         CL_Semantics_TAgrM 0 (CL_Model_ParamPos b ctx.nP)
                           (\(l:num).
                              CL_List_getD ks l CL_NestFieldKind_ordinary = CL_NestFieldKind_ordinary)
                           i
                           tau
                           tau' ==>
                         CL_Semantics_interp L tau G = CL_Semantics_interp L tau' G)) /\
                   CL_Model_ResultAt L env m phi ctx.nP b (b + nF) res
                     (CL_Semantics_FrameRel_underBothTele L R N)
                     B)))))
Proof
  rpt strip_tac >>
  `?N. LENGTH N = nF /\ CL_Semantics_FieldsEqOn L Delta abD N /\
       (!i nd. oEL i nds = SOME nd ==> ?na. oEL i N = SOME na /\
           CL_Verify_denote m env phi (b + i) nd = SOME na /\
           CL_Expr_looseBVarsBounded 0 nd /\ CL_Expr_WScoped (b + i) nd /\
           (CL_List_getD ks i CL_NestFieldKind_ordinary = CL_NestFieldKind_ordinary ==>
            ~CL_Expr_nestOcc ctx.names ctx.nP (CL_NestCtx_hiAt ctx (LENGTH prog)) nd))`
    by (drule_then drule CL_Model_outTele_list >>
        disch_then (qspecl_then [`phi`,`ctx`,`prog`,`ks`,`nds`,`b`,`Delta`,`abD`,`B`] mp_tac) >> simp []) >>
  `!p. MEM p nds ==> CL_Expr_looseBVarsBounded 0 p`
    by (simp [MEM_EL, GSYM oEL_EQ_EL] >> metis_tac []) >>
  `?xs rest. CL_openPisAtFvars nF (CL_closeTelescope nds b res) b = SOME (xs,rest) /\
      (!i x. oEL i xs = SOME x ==> ?nd. oEL i nds = SOME nd /\
          CL_Expr_ErasedEq (CL_Expr_fvarTypeD x) nd)`
    by (irule CL_Model_fields_open >> simp []) >>
  `LENGTH xs = nF` by metis_tac [CL_Verify_openPisAtFvars_length] >>
  `!rho rho0. R rho rho0 ==> w <> 0 ==> CL_Semantics_FieldsBound L w rho N`
    by (rpt strip_tac >>
        drule_then (qspecl_then [`w`,`Delta`,`abD`,`N`,`rho`] mp_tac) CL_Model_FieldsBound_of_eqOn >>
        metis_tac []) >>
  `?Af. CL_Semantics_TeleAccP L w Af 0 (CL_Model_HoleQ ctx prog b) R N /\
      (!i nd. i < nF ==> oEL i nds = SOME nd ==>
          CL_Semantics_InvOn (CL_Model_MentP ctx.nP b (b+i) nd) (Af i)) /\
      CL_Model_ResultAt L env m phi ctx.nP b (b+nF) res
        (CL_Semantics_FrameRel_underBothTele L R N) B`
    by (drule CL_Model_teleAccP_of_piAccThen >>
        disch_then (qspecl_then [`w`,`ctx`,`prog`,
          `CL_Model_ResultAt L env m phi ctx.nP b (b+nF) res`,
          `abD`,`N`,`B`,`b`,`0`,`nds`,`Delta`,`R`,`CL_Model_HoleQ ctx prog b`] mp_tac) >>
        simp [] >> impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >> simp []) >>
  `CL_Expr_WScoped b (CL_closeTelescope nds b res)`
    by (irule CL_closeTelescope_wscoped >>
        fs [CL_Model_ResultAt_def] >> metis_tac []) >>
  `ctx.nP <= b` by (qpat_x_assum `CL_NestCtx_hiAt _ _ = b` mp_tac >>
                     simp [CL_NestCtx_hiAt_def]) >>
  `!l j x. j < l ==> oEL l xs = SOME x ==>
           CL_List_getD ks j CL_NestFieldKind_ordinary <> CL_NestFieldKind_ordinary ==>
           ~CL_Expr_nestOcc [] (b+j) (b+j+1) (CL_Expr_fvarTypeD x)`
    by (rpt strip_tac >>
        `l < nF` by fs [oEL_EQ_EL] >>
        `j < nF` by intLib.ARITH_TAC >>
        qspecl_then [`b`,`nF`,`j`,`l`,`CL_closeTelescope nds b res`,`rest`,`xs`,`x`]
          mp_tac CL_Model_u4_nestOccAt >> metis_tac []) >>
  qexistsl_tac [`\l tau. if l < nF then Af l tau else CL_SetTheory_empty L`,`N`] >>
  simp [] >> rpt conj_tac
  >- (drule_then (qspecl_then [`w`,`Af`,
        `\l tau. if l < nF then Af l tau else CL_SetTheory_empty L`,
        `N`,`0`,`CL_Model_HoleQ ctx prog b`,`R`] mp_tac) CL_Model_TeleAccP_congr >>
      simp [FUN_EQ_THM])
  >- (rpt gen_tac >> strip_tac >> Cases_on `l < nF` >> simp [] >>
      `?x. oEL l xs = SOME x` by simp [oEL_EQ_EL] >>
      `?nd. oEL l nds = SOME nd /\ CL_Expr_ErasedEq (CL_Expr_fvarTypeD x) nd`
        by metis_tac [] >>
      `CL_Semantics_InvOn (CL_Model_MentP ctx.nP b (b+l) nd) (Af l)` by metis_tac [] >>
      qpat_x_assum `CL_Semantics_InvOn _ _` (mp_tac o REWRITE_RULE [CL_Semantics_InvOn_def]) >>
      disch_then (qspecl_then [`tau`,`tau'`] match_mp_tac) >>
      rpt gen_tac >> strip_tac >>
      qpat_x_assum `CL_Semantics_TAgrM _ _ _ _ _ _`
        (assume_tac o REWRITE_RULE [CL_Semantics_TAgrM_def, CL_Model_ParamPos_def]) >>
      Cases_on `i < l`
      >- (Cases_on `CL_List_getD ks (l-1-i) CL_NestFieldKind_ordinary = CL_NestFieldKind_ordinary`
          >- metis_tac [] >>
          `l-1-i < l` by only_arith [`i < l`] >>
          `~CL_Expr_nestOcc [] (b+(l-1-i)) (b+(l-1-i)+1) (CL_Expr_fvarTypeD x)` by metis_tac [] >>
          `~CL_Expr_nestOcc [] (b+(l-1-i)) (b+(l-1-i)+1) nd` by metis_tac [CL_Model_erasedEq_nestOcc] >>
          `b+l-1-i = b+(l-1-i) /\ b+l-i = b+(l-1-i)+1` by only_arith [`i < l`] >>
          qsuff_tac `F` >- simp [] >>
          qpat_x_assum `CL_Model_MentP _ _ _ _ _` mp_tac >>
          qpat_assum `b+l-1-i = b+(l-1-i)` (fn h1 =>
            qpat_assum `b+l-i = b+(l-1-i)+1` (fn h2 =>
              qpat_assum `~CL_Expr_nestOcc [] _ _ nd` (fn h3 =>
                PURE_REWRITE_TAC [CL_Model_MentP_def, CL_Model_MentNH_def,h1,h2,h3,AND_CLAUSES,OR_CLAUSES]))) >>
          only_arith [`i < l`,`ctx.nP <= b`]) >>
      `l <= i` by only_arith [`~(i < l)`] >>
      `i-l < b /\ b-1-(i-l) < ctx.nP`
         by (qpat_x_assum `CL_Model_MentP _ _ _ _ _` mp_tac >>
             PURE_REWRITE_TAC [CL_Model_MentP_def, CL_Model_MentNH_def, CL_Model_holeP_def] >>
             strip_tac
             >- only_arith [`l <= i`,`i < b+l`,
                  `~(i < b+l /\ ctx.nP <= b+l-1-i /\ b+l-1-i < b)`] >>
             only_arith [`l <= i`,`i < b+l`,`b+l-1-i < ctx.nP`]) >>
      qpat_x_assum `!j. (_ ==> _ ==> tau j = tau' j) /\ _`
        (qspec_then `i` mp_tac) >> simp []) >>
  rpt gen_tac >> strip_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  `i < nF` by fs [oEL_EQ_EL] >>
  `?nd. oEL i nds = SOME nd` by simp [oEL_EQ_EL] >>
  `CL_Verify_denote m env phi (b+i) nd = SOME G /\
   CL_Expr_looseBVarsBounded 0 nd /\ CL_Expr_WScoped (b+i) nd /\
   ~CL_Expr_nestOcc ctx.names ctx.nP b nd` by metis_tac [optionTheory.SOME_11] >>
  `CL_Semantics_NoBVar (CL_Model_holeP (b+i) ctx.nP b) G`
     by (drule_then drule CL_Model_denote_noBVar_of_nestOcc >>
         disch_then (qspecl_then [`phi`,`ctx.names`,`ctx.nP`,`b`,`b+i`,`nd`,`G`] mp_tac) >> simp []) >>
  `?x. oEL i xs = SOME x` by simp [oEL_EQ_EL] >>
  `CL_Expr_ErasedEq (CL_Expr_fvarTypeD x) nd` by metis_tac [optionTheory.SOME_11] >>
  `CL_Verify_denote m env phi (b+i) (CL_Expr_fvarTypeD x) = SOME G`
     by metis_tac [CL_Verify_denote_erasedEq] >>
  `CL_Semantics_NoBVar (\q. ?j. j < i /\
      CL_List_getD ks j CL_NestFieldKind_ordinary <> CL_NestFieldKind_ordinary /\
      CL_Model_LfpDatum_fieldSlot j i q) G`
     by (qspecl_then [`G`,`\j q. j < i /\
           CL_List_getD ks j CL_NestFieldKind_ordinary <> CL_NestFieldKind_ordinary /\
           CL_Model_LfpDatum_fieldSlot j i q`]
           (match_mp_tac o BETA_RULE) CL_Model_noBVar_exists' >> gen_tac >>
         Cases_on `a < i /\ CL_List_getD ks a CL_NestFieldKind_ordinary <> CL_NestFieldKind_ordinary`
         >- (irule CL_Semantics_NoBVar_mono >> qexists_tac `CL_Model_LfpDatum_fieldSlot a i` >>
             simp [] >>
             `a < nF` by (fs [] >> intLib.ARITH_TAC) >>
             drule_then drule CL_Model_u4_fieldSlotAt >>
             disch_then (qspecl_then [`phi`,`b`,`nF`,`a`,`i`,`CL_closeTelescope nds b res`,
                 `rest`,`xs`,`x`,`G`] mp_tac) >> metis_tac []) >>
         irule CL_Semantics_NoBVar_mono >>
         qexists_tac `CL_Model_holeP (b+i) ctx.nP b` >> metis_tac []) >>
  `CL_Semantics_NoBVar (\q. b+i <= q) G`
     by (`CL_Term_Term_bvarsBelow (b+i) G`
           by (qspecl_then [`m`,`env`,`phi`] mp_tac CL_Verify_denote_bvarsBelow >>
               impl_tac
               >- (qpat_assum `CL_Model_EnvModel L env m`
                    (ACCEPT_TAC o CONJUNCT1 o CONJUNCT2 o REWRITE_RULE [CL_Model_EnvModel_def])) >>
               disch_then (qspecl_then [`b+i`,`nd`] mp_tac) >> simp []) >>
         qspecl_then [`G`,`b+i`,`\q. b+i <= q`] mp_tac CL_Semantics_NoBVar_of_bvarsBelow >> simp []) >>
  drule_then irule CL_Semantics_interp_congr_noBVar >>
  qexists_tac `\q. (CL_Model_holeP (b+i) ctx.nP b q \/
      (?j. j < i /\ CL_List_getD ks j CL_NestFieldKind_ordinary <> CL_NestFieldKind_ordinary /\
           CL_Model_LfpDatum_fieldSlot j i q)) \/ b+i <= q` >>
  simp [] >> conj_tac
  >- (
      qspecl_then [`CL_Model_holeP (b+i) ctx.nP b`,
         `\q. ?j. j < i /\ CL_List_getD ks j CL_NestFieldKind_ordinary <> CL_NestFieldKind_ordinary /\
                    CL_Model_LfpDatum_fieldSlot j i q`, `G`]
        mp_tac CL_Model_noBVar_or >>
      qspecl_then [`\q. CL_Model_holeP (b+i) ctx.nP b q \/
                (?j. j < i /\ CL_List_getD ks j CL_NestFieldKind_ordinary <> CL_NestFieldKind_ordinary /\
                     CL_Model_LfpDatum_fieldSlot j i q)`,
                 `\q. b+i <= q`,`G`] mp_tac CL_Model_noBVar_or >> simp []) >>
  simp [CL_Semantics_AgreeOff_def] >> gen_tac >> strip_tac >>
  qpat_x_assum `CL_Semantics_TAgrM _ _ _ _ _ _`
    (qspec_then `q` mp_tac o REWRITE_RULE [CL_Semantics_TAgrM_def]) >>
  simp [CL_Model_ParamPos_def] >> Cases_on `q < i` >> simp []
  >- (`i-1-q < i /\ q = i-1-(i-1-q)` by intLib.ARITH_TAC >>
      qpat_x_assum `!j. _` (qspec_then `i-1-q` mp_tac) >>
      simp [CL_Model_LfpDatum_fieldSlot_def]) >>
  `i <= q` by intLib.ARITH_TAC >>
  `q-i < b /\ b-1-(q-i) < ctx.nP` by (fs [CL_Model_holeP_def] >> intLib.ARITH_TAC) >> simp []
QED
