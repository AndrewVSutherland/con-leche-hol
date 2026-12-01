Theory CL3_Model_Inductives_ContFrame_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Kernel_Expr CLT_Kernel_Name CL_Verify_Denote_Inst_1 CLT_Term_Subst CLT_Kernel_Env CLT_SetTheory_Core
  CLT_Model_Env_EnvModel CL_Model_Env_EnvModel_1 CLT_Verify_Shift CLT_Verify_Denote_Lemmas CLT_Verify_Denote
  CL_Semantics_Interp_1 CLT_Semantics_Interp CL_Semantics_Kit_1 CL_Semantics_Sat_1 CLT_SetTheory_Derive_Graphs
  CLT3_Kernel_Inductives_Positivity CLT_Semantics_Sat CLT_SetTheory_Derive_Pt CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_Semantics_Inductives_HoleMono_1 CL3_Semantics_Inductives_HoleMono_2
  CL3_Model_Inductives_NestPosMono_1 CL3_Model_Inductives_NestPosMono_2 CL3_Model_Inductives_NestPosMono_3
  CL3_Semantics_NoBVar_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem contframe_spine_cons:
  CL_Verify_DenoteSpine m env phi d (a::ass) vs <=>
  ?v tail. vs = v::tail /\ CL_Verify_denote m env phi d a = SOME v /\
    CL_Verify_DenoteSpine m env phi d ass tail
Proof
  simp [Once CL_Verify_DenoteSpine_cases]
QED

Theorem contframe_spine_nil:
  CL_Verify_DenoteSpine m env phi d [] vs <=> vs = []
Proof
  simp [Once CL_Verify_DenoteSpine_cases]
QED

(* Lean: ConLeche.Model.DenoteSpine.lift  Model_Inductives_ContFrame.lean:43 *)
Theorem CL_Model_DenoteSpine_lift:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(phi:CL_Name -> num) (h:num) (D:num).
          h <= D ==>
          (!(ass:CL_Expr list) (vs:CL_Term_Term list).
             (!(x:CL_Expr). MEM x ass ==> CL_Expr_WScoped h x) ==>
             CL_Verify_DenoteSpine m env phi h ass vs ==>
             CL_Verify_DenoteSpine m env phi D ass
               (MAP (\(x:CL_Term_Term). CL_Term_Term_liftN (D - h) x 0) vs))))
Proof
  gen_tac >> disch_tac >> rpt gen_tac >> disch_tac >>
  rpt gen_tac >> disch_tac >>
  `!n psi k. CL_Term_Term_liftN 1 (m n psi) k = m n psi` by
    metis_tac [CL_Model_EnvModel_acval_closed] >>
  Induct_on `ass` >- simp [contframe_spine_nil] >>
  simp [DISJ_IMP_THM, FORALL_AND_THM] >> rpt strip_tac >>
  qpat_x_assum `CL_Verify_DenoteSpine _ _ _ h (_::_) _`
    (strip_assume_tac o REWRITE_RULE [contframe_spine_cons]) >>
  gvs [] >> irule CL_Verify_DenoteSpine_cons >> conj_tac
  >- (rename1 `CL_Verify_denote m env phi h a = SOME v` >>
      `CL_Verify_denote m env phi D a =
       OPTION_MAP (\x. CL_Term_Term_liftN (D - h) x 0)
         (CL_Verify_denote m env phi h a)`
        by (irule CL_Verify_denote_lift >> asm_rewrite_tac []) >> fs []) >>
  res_tac
QED

(* Lean: ConLeche.Model.DenoteSpine.unlift  Model_Inductives_ContFrame.lean:53 *)
Theorem CL_Model_DenoteSpine_unlift:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(phi:CL_Name -> num) (h:num) (D:num).
          h <= D ==>
          (!(ass:CL_Expr list) (vs':CL_Term_Term list).
             (!(x:CL_Expr). MEM x ass ==> CL_Expr_WScoped h x) ==>
             CL_Verify_DenoteSpine m env phi D ass vs' ==>
             (?(vs:CL_Term_Term list).
                CL_Verify_DenoteSpine m env phi h ass vs /\
                vs' = MAP (\(x:CL_Term_Term). CL_Term_Term_liftN (D - h) x 0) vs))))
Proof
  gen_tac >> disch_tac >> rpt gen_tac >> disch_tac >>
  rpt gen_tac >> disch_tac >>
  `!n psi k. CL_Term_Term_liftN 1 (m n psi) k = m n psi` by
    metis_tac [CL_Model_EnvModel_acval_closed] >>
  Induct_on `ass` >- simp [contframe_spine_nil] >>
  simp [DISJ_IMP_THM, FORALL_AND_THM] >> rpt strip_tac >>
  qpat_x_assum `CL_Verify_DenoteSpine _ _ _ D (_::_) _`
    (strip_assume_tac o REWRITE_RULE [contframe_spine_cons]) >>
  gvs [] >> rename1 `CL_Verify_denote m env phi D a = SOME v` >>
  `CL_Verify_denote m env phi D a =
   OPTION_MAP (\x. CL_Term_Term_liftN (D - h) x 0)
     (CL_Verify_denote m env phi h a)`
    by (irule CL_Verify_denote_lift >> asm_rewrite_tac []) >>
  Cases_on `CL_Verify_denote m env phi h a` >> gvs [] >>
  first_x_assum (drule_all_then strip_assume_tac) >>
  rename1 `CL_Verify_DenoteSpine m env phi h ass vs` >>
  rename1 `CL_Verify_denote m env phi h a = SOME w` >>
  qexists_tac `w::vs` >> simp [contframe_spine_cons]
QED

Theorem contframe_consList_tail:
  !xs rho i. CL_Semantics_consList xs rho (i + LENGTH xs) = rho i
Proof
  Induct >> simp [CL_Semantics_consList_def] >>
  rpt gen_tac >>
  `i + SUC (LENGTH xs) = SUC i + LENGTH xs` by decide_tac >>
  asm_rewrite_tac [] >> simp [CL_Semantics_cons_def]
QED

(* Lean: ConLeche.Model.interp_liftN_consList  Model_Inductives_ContFrame.lean:65 *)
Theorem CL_Model_interp_liftN_consList:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(xs:'V list) (rho:num -> 'V) (a:CL_Term_Term).
       CL_Semantics_interp L (CL_Semantics_consList xs rho) (CL_Term_Term_liftN (LENGTH xs) a 0) =
         CL_Semantics_interp L rho a)
Proof
  simp [CL_Semantics_interp_liftN, CL_Semantics_shiftE_def,
        contframe_consList_tail, ETA_AX]
QED

(* Lean: ConLeche.Model.interp_liftN_drop  Model_Inductives_ContFrame.lean:70 *)
Theorem CL_Model_interp_liftN_drop:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(n:num) (rho:num -> 'V) (a:CL_Term_Term).
       CL_Semantics_interp L rho (CL_Term_Term_liftN n a 0) =
         CL_Semantics_interp L (\(i:num). rho (i + n)) a)
Proof
  simp [CL_Semantics_interp_liftN, CL_Semantics_shiftE_def]
QED

(* Lean: ConLeche.Semantics.FrameRel.drop  Model_Inductives_ContFrame.lean:78 *)
Definition CL_Semantics_FrameRel_drop_def:
  (CL_Semantics_FrameRel_drop : ((num -> 'V) -> (num -> 'V) -> bool) -> num -> (num -> 'V) -> (num -> 'V) -> bool)
    (R:(num -> 'V) -> (num -> 'V) -> bool)
    (n:num)
    (sigma:num -> 'V)
    (sigma':num -> 'V) =
    ?(rho:num -> 'V) (rho':num -> 'V).
      R rho rho' /\ sigma = (\(i:num). rho (i + n)) /\ sigma' = (\(i:num). rho' (i + n))
End

Theorem contframe_drop_agrees:
  h <= d /\ CL_Semantics_FrameRel_AgreesOff R (CL_Model_holeP d lo hi) ==>
  CL_Semantics_FrameRel_AgreesOff (CL_Semantics_FrameRel_drop R (d - h))
    (CL_Model_holeP h lo hi)
Proof
  simp [CL_Semantics_FrameRel_AgreesOff_def, CL_Semantics_FrameRel_drop_def,
    CL_Semantics_AgreeOff_def] >> rpt strip_tac >> gvs [] >>
  `~CL_Model_holeP d lo hi (d + i - h)` by
    (fs [CL_Model_holeP_def] >> decide_tac) >>
  res_tac >> metis_tac []
QED

Theorem contframe_drop_hole:
  k < h /\ h <= d /\ CL_Semantics_HoleOn L R (d - 1 - k) n ==>
  CL_Semantics_HoleOn L (CL_Semantics_FrameRel_drop R (d - h)) (h - 1 - k) n
Proof
  simp [CL_Semantics_HoleOn_def, CL_Semantics_FrameRel_drop_def] >>
  rpt strip_tac >> gvs [] >>
  `h - 1 - k + (d - h) = d - 1 - k` by decide_tac >>
  asm_rewrite_tac [] >> res_tac
QED

(* Lean: ConLeche.Model.HoleRel.drop  Model_Inductives_ContFrame.lean:82 *)
Theorem CL_Model_HoleRel_drop:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(phi:CL_Name -> num) (ctx:CL_NestCtx) (prog:CL_NestHole list) (d:num) (Deltaa:CL_Term_Term list) (R:(num -> 'V) -> (num -> 'V) -> bool).
          CL_Model_HoleRel L env m phi ctx prog d Deltaa R ==>
          (!(h:num).
             CL_NestCtx_hiAt ctx (LENGTH prog) <= h ==>
             h <= d ==>
             CL_Model_HoleRel L env m phi ctx prog h (DROP (d - h) Deltaa)
               (CL_Semantics_FrameRel_drop R (d - h)))))
Proof
  PURE_REWRITE_TAC [CL_Model_HoleRel_def] >> rpt strip_tac
  >- (qpat_x_assum `CL_Semantics_FrameRel_drop _ _ _ _`
        (strip_assume_tac o REWRITE_RULE [CL_Semantics_FrameRel_drop_def]) >>
      rpt (first_x_assum SUBST_ALL_TAC) >>
      irule CL_Semantics_Sat_drop >> res_tac >> simp [])
  >- (qpat_x_assum `CL_Semantics_FrameRel_drop _ _ _ _`
        (strip_assume_tac o REWRITE_RULE [CL_Semantics_FrameRel_drop_def]) >>
      rpt (first_x_assum SUBST_ALL_TAC) >>
      irule CL_Semantics_Sat_drop >> res_tac >> simp [])
  >- (irule contframe_drop_agrees >> simp [])
  >- (res_tac >> irule contframe_drop_hole >> simp [] >>
      fs [CL_NestCtx_hiAt_def] >> decide_tac)
  >- (res_tac >> irule contframe_drop_hole >> simp [] >>
      fs [oEL_EQ_EL, CL_NestCtx_hiAt_def] >> decide_tac)
  >> res_tac
QED

(* Lean: ConLeche.Model.consList_getElem_pos  Model_Inductives_ContFrame.lean:116 *)
Theorem CL_Model_consList_getElem_pos:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(xs:'V list) (rho:num -> 'V) (g:num) (p:num).
       LENGTH xs = g ==> p < g ==> CL_Semantics_consList xs rho (g - 1 - p) = EL p xs)
Proof
  gen_tac >> disch_tac >> Induct_on `xs` >- simp [] >>
  rpt gen_tac >> disch_tac >>
  qpat_x_assum `LENGTH (_::_) = g` (SUBST_ALL_TAC o SYM) >>
  PURE_REWRITE_TAC [LENGTH, SUC_SUB1, CL_Semantics_consList_def] >>
  Cases_on `p`
  >| [simp [EL, CL_Semantics_cons_def,
        SIMP_RULE (srw_ss()) [] (Q.SPECL [`xs`, `rho`, `0`] contframe_consList_tail)],
      simp [EL] >> rpt strip_tac >>
      rename1 `CL_Semantics_consList xs (CL_Semantics_cons a rho) _ = EL n xs` >>
      qpat_x_assum `!rho g p. LENGTH xs = g ==> _`
        (qspecl_then [`CL_Semantics_cons a rho`, `LENGTH xs`, `n`] mp_tac) >>
      `LENGTH xs - SUC n = LENGTH xs - 1 - n` by decide_tac >>
      asm_rewrite_tac [] >> simp []]
QED
