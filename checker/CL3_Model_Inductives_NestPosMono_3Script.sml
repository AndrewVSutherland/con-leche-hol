Theory CL3_Model_Inductives_NestPosMono_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CL_Verify_Shift_1 CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_Env CLT_SetTheory_Core CLT_Model_Env_EnvModel
  CLT_Verify_Shift CLT_Verify_Denote CLT_Kernel_ExprOps CLT_Verify_Denote_Lemmas
  CLT3_Kernel_Inductives_Positivity CLT_Semantics_Sat CLT_Semantics_Interp CL_Semantics_Sat_1
  CLT_Semantics_Tower_TowerKit CL3_Kernel_Inductives_Positivity_1 CL3_Semantics_NoBVar_1
  CL3_Semantics_Inductives_HoleMono_1 CL3_Semantics_Inductives_HoleMono_2 CL3_Term_Syntax_1 CL3_Term_Syntax_2
  CL3_Model_IndPointKit_1 CL3_Model_Inductives_NestPosMono_1 CL3_Model_Inductives_NestPosMono_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.denote_noBVar_of_nestOcc  Model_Inductives_NestPosMono.lean:250 *)
Theorem CL_Model_denote_noBVar_of_nestOcc:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(phi:CL_Name -> num) (names:CL_Name list) (lo:num) (hi:num) (d:num) (e:CL_Expr) (ea:CL_Term_Term).
          CL_Expr_WScoped d e ==>
          hi <= d ==>
          ~CL_Expr_nestOcc names lo hi e ==>
          CL_Verify_denote m env phi d e = SOME ea ==>
          CL_Semantics_NoBVar (CL_Model_holeP d lo hi) ea))
Proof
  rpt strip_tac >>
  drule_then assume_tac CL_Expr_WScoped_fvarsBelow >>
  drule_then (drule_then drule_all) CL_Model_denote_noBVar_of_nestOcc' >> simp []
QED

(* Lean: ConLeche.Model.wScoped_mkAppN  Model_Inductives_NestPosMono.lean:258 *)
Theorem CL_Model_wScoped_mkAppN:
  !(d:num) (ass:CL_Expr list) (f:CL_Expr).
    CL_Expr_WScoped d (CL_Expr_mkAppN f ass) ==>
    CL_Expr_WScoped d f /\ (!(a:CL_Expr). MEM a ass ==> CL_Expr_WScoped d a)
Proof
  gen_tac >> Induct >> simp [CL_Expr_mkAppN_def] >>
  rpt gen_tac >> disch_tac >> first_x_assum drule >>
  simp [CL_Expr_WScoped_def] >> metis_tac []
QED

(* Lean: ConLeche.Model.DenoteSpine.length_eq  Model_Inductives_NestPosMono.lean:270 *)
Theorem CL_Model_DenoteSpine_length_eq:
  !(env:CL_Env) (phi:CL_Name -> num) (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (d:num) (ass:CL_Expr list) (vs:CL_Term_Term list).
    CL_Verify_DenoteSpine acval env phi d ass vs ==> LENGTH ass = LENGTH vs
Proof
  rpt gen_tac >> qid_spec_tac `vs` >> qid_spec_tac `ass` >>
  ho_match_mp_tac CL_Verify_DenoteSpine_ind >> simp []
QED

(* Lean: ConLeche.Model.DenoteSpine.split  Model_Inductives_NestPosMono.lean:276 *)
Theorem CL_Model_DenoteSpine_split:
  !(env:CL_Env) (phi:CL_Name -> num) (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (d:num) (ass:CL_Expr list) (bs:CL_Expr list) (vs:CL_Term_Term list).
    CL_Verify_DenoteSpine acval env phi d (ass ++ bs) vs ==>
    (?(vs1:CL_Term_Term list) (vs2:CL_Term_Term list).
       vs = vs1 ++ vs2 /\
       CL_Verify_DenoteSpine acval env phi d ass vs1 /\
       CL_Verify_DenoteSpine acval env phi d bs vs2)
Proof
  rpt gen_tac >> qid_spec_tac `vs` >> qid_spec_tac `bs` >> qid_spec_tac `ass` >>
  Induct >- (simp [] >> metis_tac [CL_Verify_DenoteSpine_nil, APPEND]) >>
  simp [Once CL_Verify_DenoteSpine_cases] >> rpt strip_tac >>
  first_x_assum drule >> strip_tac >> gvs [] >>
  qexistsl_tac [`v::vs1`, `vs2`] >> simp [] >>
  irule CL_Verify_DenoteSpine_cons >> simp []
QED

(* Lean: ConLeche.Model.constOn_spine  Model_Inductives_NestPosMono.lean:286 *)
Theorem CL_Model_constOn_spine:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(phi:CL_Name -> num) (names:CL_Name list) (lo:num) (hi:num) (d:num) (R:(num -> 'V) -> (num -> 'V) -> bool).
          CL_Semantics_FrameRel_AgreesOff R (CL_Model_holeP d lo hi) ==>
          hi <= d ==>
          (!(ass:CL_Expr list) (vs:CL_Term_Term list).
             CL_Verify_DenoteSpine m env phi d ass vs ==>
             (!(a:CL_Expr). MEM a ass ==> CL_Expr_WScoped d a /\ ~CL_Expr_nestOcc names lo hi a) ==>
             (!(v:CL_Term_Term). MEM v vs ==> CL_Semantics_ConstOn L R v))))
Proof
  rpt gen_tac >> ntac 4 (disch_tac >> rpt gen_tac) >>
  qid_spec_tac `vs` >> qid_spec_tac `ass` >>
  ho_match_mp_tac CL_Verify_DenoteSpine_ind >> simp [] >>
  rpt strip_tac >> gvs [] >-
    (drule_then (drule_then irule) CL_Semantics_ConstOn_of_noBVar >>
     metis_tac [CL_Model_denote_noBVar_of_nestOcc]) >>
  metis_tac []
QED

(* Lean: ConLeche.Model.HoleRel  Model_Inductives_NestPosMono.lean:301 *)
Definition CL_Model_HoleRel_def:
  CL_Model_HoleRel (L:'V CL_SetTheory_ops) (env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (phi:CL_Name -> num)
    (ctx:CL_NestCtx)
    (prog:CL_NestHole list)
    (d:num)
    (Deltaa:CL_Term_Term list)
    (R:(num -> 'V) -> (num -> 'V) -> bool) <=>
    (!(rho:num -> 'V) (rho':num -> 'V).
       R rho rho' ==> CL_Semantics_Sat L Deltaa rho /\ CL_Semantics_Sat L Deltaa rho') /\
    CL_Semantics_FrameRel_AgreesOff R (CL_Model_holeP d ctx.nP (CL_NestCtx_hiAt ctx (LENGTH prog))) /\
    (!(t:num).
       t < LENGTH ctx.names ==> CL_Semantics_HoleOn L R (d - 1 - (ctx.nP + t)) (CL_List_getD ctx.nIdxs t 0)) /\
    (!(i:num) (hk:CL_NestHole).
       oEL i (REVERSE prog) = SOME hk ==>
       (!(ni:num). ni = hk.nIdx ==> CL_Semantics_HoleOn L R (d - 1 - (CL_NestCtx_hiAt ctx 0 + i)) ni)) /\
    (!(i:num) (hk:CL_NestHole).
       oEL i (REVERSE prog) = SOME hk ==>
       (!(x:CL_Expr). MEM x hk.key.ds ==> CL_Expr_WScoped (CL_NestCtx_hiAt ctx (LENGTH prog)) x))
End

(* Lean: ConLeche.Model.HoleRel.restrict  Model_Inductives_NestPosMono.lean:323 *)
Theorem CL_Model_HoleRel_restrict:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(phi:CL_Name -> num) (ctx:CL_NestCtx) (prog:CL_NestHole list) (d:num) (Deltaa:CL_Term_Term list) (R:(num -> 'V) -> (num -> 'V) -> bool).
          CL_Model_HoleRel L env m phi ctx prog d Deltaa R ==>
          (!(P:(num -> 'V) -> bool).
             CL_Model_HoleRel L env m phi ctx prog d Deltaa
               (\(rho:num -> 'V) (rho':num -> 'V). R rho rho' /\ P rho /\ P rho'))))
Proof
  rw [CL_Model_HoleRel_def, CL_Semantics_FrameRel_AgreesOff_def,
      CL_Semantics_HoleOn_def] >> metis_tac []
QED

(* Lean: ConLeche.Model.HoleRel.under  Model_Inductives_NestPosMono.lean:334 *)
Theorem CL_Model_HoleRel_under:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(phi:CL_Name -> num) (ctx:CL_NestCtx) (prog:CL_NestHole list) (d:num) (Deltaa:CL_Term_Term list) (R:(num -> 'V) -> (num -> 'V) -> bool).
          CL_Model_HoleRel L env m phi ctx prog d Deltaa R ==>
          CL_NestCtx_hiAt ctx (LENGTH prog) <= d ==>
          (!(ta:CL_Term_Term).
             CL_Semantics_MonoOn L R ta ==>
             CL_Model_HoleRel L env m phi ctx prog (d + 1) (ta :: Deltaa)
               (CL_Semantics_FrameRel_under L R ta))))
Proof
  rpt strip_tac >>
  qpat_x_assum `CL_Model_HoleRel _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [CL_Model_HoleRel_def]) >>
  PURE_REWRITE_TAC [CL_Model_HoleRel_def] >> rpt conj_tac
  >- (rw [CL_Semantics_FrameRel_under_def] >>
      irule CL_Semantics_Sat_cons >>
      fs [CL_Semantics_MonoOn_def, CL_SetTheory_Subset_def] >> metis_tac [])
  >- (drule_then (drule_then (qspec_then `ta` mp_tac))
        CL_Semantics_FrameRel_AgreesOff_under >>
      simp [CL_Semantics_FrameRel_AgreesOff_def, CL_Semantics_AgreeOff_def] >>
      metis_tac [CL_Model_holeP_succ])
  >- (rpt strip_tac >>
      `d + 1 - 1 - (ctx.nP + t) = d - 1 - (ctx.nP + t) + 1` by
        (qpat_x_assum `t < LENGTH ctx.names` mp_tac >>
         qpat_x_assum `CL_NestCtx_hiAt ctx (LENGTH prog) <= d` mp_tac >>
         simp [CL_NestCtx_hiAt_def] >> numLib.ARITH_TAC) >>
      pop_assum (fn th => ONCE_REWRITE_TAC [th]) >>
      irule CL_Semantics_HoleOn_under >> simp [])
  >- (rpt strip_tac >>
      `i < LENGTH prog` by fs [oEL_EQ_EL] >>
      `d + 1 - 1 - (CL_NestCtx_hiAt ctx 0 + i) =
       d - 1 - (CL_NestCtx_hiAt ctx 0 + i) + 1` by
        (qpat_x_assum `i < LENGTH prog` mp_tac >>
         qpat_x_assum `CL_NestCtx_hiAt ctx (LENGTH prog) <= d` mp_tac >>
         simp [CL_NestCtx_hiAt_def] >> numLib.ARITH_TAC) >>
      pop_assum (fn th => ONCE_REWRITE_TAC [th]) >>
      irule CL_Semantics_HoleOn_under >> simp [] >> metis_tac [])
  >- metis_tac []
QED

(* Lean: ConLeche.Model.PiPosThen  Model_Inductives_NestPosMono.lean:366 *)
Definition CL_Model_PiPosThen_def:
  ((CL_Model_PiPosThen : 'V CL_SetTheory_ops -> (((num -> 'V) -> (num -> 'V) -> bool) -> CL_Term_Term -> bool) -> num -> ((num -> 'V) -> (num -> 'V) -> bool) -> CL_Term_Term -> bool)
     (L:'V CL_SetTheory_ops)
     (P:((num -> 'V) -> (num -> 'V) -> bool) -> CL_Term_Term -> bool)
     0
     (R:(num -> 'V) -> (num -> 'V) -> bool)
     (r:CL_Term_Term) <=>
     P R r) /\
  ((CL_Model_PiPosThen : 'V CL_SetTheory_ops -> (((num -> 'V) -> (num -> 'V) -> bool) -> CL_Term_Term -> bool) -> num -> ((num -> 'V) -> (num -> 'V) -> bool) -> CL_Term_Term -> bool)
     (L:'V CL_SetTheory_ops)
     (P:((num -> 'V) -> (num -> 'V) -> bool) -> CL_Term_Term -> bool)
     (SUC (n:num))
     (R:(num -> 'V) -> (num -> 'V) -> bool)
     (CL_Term_Term_pi A B) <=>
     CL_Semantics_MonoOn L R A /\ CL_Model_PiPosThen L P n (CL_Semantics_FrameRel_under L R A) B) /\
  ((CL_Model_PiPosThen : 'V CL_SetTheory_ops -> (((num -> 'V) -> (num -> 'V) -> bool) -> CL_Term_Term -> bool) -> num -> ((num -> 'V) -> (num -> 'V) -> bool) -> CL_Term_Term -> bool)
     (L:'V CL_SetTheory_ops)
     (P:((num -> 'V) -> (num -> 'V) -> bool) -> CL_Term_Term -> bool)
     (SUC _)
     _
     _ <=>
     F)
End

(* Lean: ConLeche.Model.ResultAt  Model_Inductives_NestPosMono.lean:374 *)
Definition CL_Model_ResultAt_def:
  (CL_Model_ResultAt : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> (CL_Name -> num) -> num -> num -> num -> CL_Expr -> ((num -> 'V) -> (num -> 'V) -> bool) -> CL_Term_Term -> bool)
    (L:'V CL_SetTheory_ops)
    (env:CL_Env)
    (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (phi:CL_Name -> num)
    (lo:num)
    (hi:num)
    (D:num)
    (res:CL_Expr)
    (R:(num -> 'V) -> (num -> 'V) -> bool)
    (r:CL_Term_Term) <=>
    CL_Semantics_FrameRel_AgreesOff R (CL_Model_holeP D lo hi) /\
    CL_Verify_denote m env phi D res = SOME r /\
    CL_Expr_WScoped D res
End

(* Lean: ConLeche.Model.piPosThen_mkPisAV  Model_Inductives_NestPosMono.lean:380 *)
Theorem CL_Model_piPosThen_mkPisAV:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(P:((num -> 'V) -> (num -> 'V) -> bool) -> CL_Term_Term -> bool) (ab:CL_Term_Term list) (R:(num -> 'V) -> (num -> 'V) -> bool) (b:CL_Term_Term).
       CL_Model_PiPosThen L P (LENGTH ab) R (CL_Semantics_mkPisAV ab b) ==>
       CL_Semantics_TeleMonoOn L R ab /\ P (CL_Semantics_FrameRel_underTele L R ab) b)
Proof
  gen_tac >> disch_tac >> gen_tac >> Induct >> simp [CL_Model_PiPosThen_def, CL_Semantics_mkPisAV_def,
                 CL_Semantics_TeleMonoOn_def, CL_Semantics_FrameRel_underTele_def] >>
  metis_tac []
QED

(* Lean: ConLeche.Model.spineLenAV  Model_Inductives_NestPosMono.lean:392 *)
Definition CL_Model_spineLenAV_def:
  (CL_Model_spineLenAV : CL_Term_Term -> num) (CL_Term_Term_app f _) = CL_Model_spineLenAV f + 1 /\
  (CL_Model_spineLenAV : CL_Term_Term -> num) _ = 0
End

(* Lean: ConLeche.Model.spineLenAV_mkAppN  Model_Inductives_NestPosMono.lean:397 *)
Theorem CL_Model_spineLenAV_mkAppN:
  !(ass:CL_Term_Term list) (f:CL_Term_Term).
    CL_Model_spineLenAV (CL_Term_Term_mkAppN f ass) = CL_Model_spineLenAV f + LENGTH ass
Proof
  Induct >> simp [CL_Term_Term_mkAppN_def, CL_Model_spineLenAV_def, ADD1, AC ADD_ASSOC ADD_COMM]
QED

(* Lean: ConLeche.Model.mkAppN_bvar_inj  Model_Inductives_NestPosMono.lean:404 *)
Theorem CL_Model_mkAppN_bvar_inj:
  !(i:num) (j:num) (ass:CL_Term_Term list) (bs:CL_Term_Term list).
    CL_Term_Term_mkAppN (CL_Term_Term_bvar i) ass = CL_Term_Term_mkAppN (CL_Term_Term_bvar j) bs ==>
    i = j /\ ass = bs
Proof
  rpt strip_tac >>
  `LENGTH ass = LENGTH bs` by
    (qpat_x_assum `CL_Term_Term_mkAppN _ _ = _`
       (mp_tac o AP_TERM ``CL_Model_spineLenAV``) >>
     simp [CL_Model_spineLenAV_mkAppN, CL_Model_spineLenAV_def]) >>
  drule_then drule_all CL_Term_Term_mkAppN_inj >> simp []
QED

(* Lean: ConLeche.Model.ResultIdxConst  Model_Inductives_NestPosMono.lean:415 *)
Definition CL_Model_ResultIdxConst_def:
  (CL_Model_ResultIdxConst : 'V CL_SetTheory_ops -> ((num -> 'V) -> (num -> 'V) -> bool) -> CL_Term_Term -> bool)
    (L:'V CL_SetTheory_ops)
    (R:(num -> 'V) -> (num -> 'V) -> bool)
    (r:CL_Term_Term) <=>
    ?(i:num) (vs:CL_Term_Term list).
      r = CL_Term_Term_mkAppN (CL_Term_Term_bvar i) vs /\
      (!(v:CL_Term_Term). MEM v vs ==> CL_Semantics_ConstOn L R v)
End
