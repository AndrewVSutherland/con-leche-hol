Theory CL3_Model_Inductives_NestPosAccKit_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Name CLT_Prelude
  CLT3_Kernel_Inductives_Positivity CLT_SetTheory_Core CLT_Term_Syntax CL_Semantics_Sat_1
  CLT_SetTheory_Derive_Pt CLT_SetTheory_Derive_Graphs CLT_Semantics_Sat CLT_Kernel_Env CLT_Model_Env_EnvModel
  CLT_Kernel_Expr CLT_Verify_Shift CLT_SetTheory_Derive_Empty CL_SetTheory_Derive_Empty_1
  CL3_Model_Inductives_NestPosAcc_1 CL3_Model_Inductives_NestPosAcc_2 CL3_Semantics_Inductives_HoleAcc_1
  CL3_Semantics_Inductives_HoleAcc_2 CL3_Semantics_Inductives_HoleAcc_3 CL3_Semantics_Inductives_HoleMono_1
  CL3_Semantics_Inductives_HoleMono_2 CL3_Semantics_NoBVar_1 CL3_Model_Inductives_ContFrame_1
  CL3_Model_Inductives_ContFrame_2 CL3_Model_Inductives_ContFrame_3 CL3_Model_Inductives_NestPosMono_1
  CL3_Model_Inductives_NestPosMono_2 CL3_Model_Inductives_NestPosMono_3 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_Model_Env_LfpAcc_1 CL3_Model_Env_LfpAcc_2 CL3_Model_Env_LfpAcc_3
  CL3_Model_Env_LfpAcc_4 CL3_Model_Env_LfpAcc_5 CL3_Model_Env_LfpAcc_6 CL3_Model_Env_LfpAcc_7
  CL3_Model_Env_LfpAcc_8
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.holeQ_shift  Model_Inductives_NestPosAccKit.lean:42 *)
Theorem CL_Model_holeQ_shift:
  !(ctx:CL_NestCtx) (prog:CL_NestHole list) (d:num) (k:num) (i:num) (n:num).
    CL_Model_HoleQ ctx prog d i n ==> CL_Model_HoleQ ctx prog (d + k) (i + k) n
Proof
  rw [CL_Model_HoleQ_def]
  >- (disj1_tac >> qexists_tac `t` >> simp [] >> intLib.ARITH_TAC)
  >- (disj2_tac >> qexistsl_tac [`j`, `hk`] >> simp [] >> intLib.ARITH_TAC)
QED

(* Lean: ConLeche.Model.holeQ_nil  Model_Inductives_NestPosAccKit.lean:49 *)
Theorem CL_Model_holeQ_nil:
  !(ctx:CL_NestCtx) (prog:CL_NestHole list) (d:num) (i:num) (n:num).
    CL_Model_HoleQ ctx [] d i n ==> CL_Model_HoleQ ctx prog d i n
Proof
  simp [CL_Model_HoleQ_def, oEL_THM]
QED

(* Lean: ConLeche.Model.holds_drop  Model_Inductives_NestPosAccKit.lean:56 *)
Theorem CL_Model_holds_drop:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(rho:num -> 'V) (n:num) (oo:num # ('V list # 'V)).
       CL_Semantics_Holds L (\(i:num). rho (i + n)) oo <=> CL_Semantics_Holds L rho (FST oo + n, SND oo))
Proof
  simp [CL_Semantics_Holds_def]
QED

val drop_intro = PURE_REWRITE_TAC [CL_Semantics_FrameRel_drop_def] >>
  rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> TRY BETA_TAC;

Theorem nestposacc_drop_aux[local]:
  !L env m phi w ctx prog prog0 d h Deltaa R.
    CL_SetTheory L /\ CL_Model_HoleRelA L env m phi w ctx prog d Deltaa R /\
    h <= d /\
    (!i. CL_Model_holeP d ctx.nP (CL_NestCtx_hiAt ctx (LENGTH prog)) (i + (d - h)) ==>
         CL_Model_holeP h ctx.nP (CL_NestCtx_hiAt ctx (LENGTH prog0)) i) /\
    (!i n. CL_Model_HoleQ ctx prog0 h i n ==> CL_Model_HoleQ ctx prog h i n) /\
    (!i hk. oEL i (REVERSE prog0) = SOME hk ==>
       !x. MEM x hk.key.ds ==> CL_Expr_WScoped (CL_NestCtx_hiAt ctx (LENGTH prog0)) x) ==>
    CL_Model_HoleRelA L env m phi w ctx prog0 h (DROP (d - h) Deltaa)
      (CL_Semantics_FrameRel_drop R (d - h))
Proof
  simp [CL_Model_HoleRelA_def] >> rpt gen_tac >> strip_tac >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >- (drop_intro >> metis_tac [CL_Semantics_Sat_drop])
  >- (fs [CL_Semantics_FrameRel_AgreesOff_def, CL_Semantics_AgreeOff_def] >>
      drop_intro >> metis_tac [])
  >- (fs [CL_Semantics_FrameRel_Symm_def] >> drop_intro >>
      rename1 `R r s` >> qexistsl_tac [`s`, `r`] >> simp [] >> metis_tac [])
  >- (fs [CL_Semantics_PtFreeOn_def] >> drop_intro >>
      `h + (d - h) = d` by intLib.ARITH_TAC >>
      `CL_Model_HoleQ ctx prog h i (LENGTH vs)` by metis_tac [] >>
      `CL_Model_HoleQ ctx prog d (i + (d - h)) (LENGTH vs)` by
        metis_tac [CL_Model_holeQ_shift] >>
      metis_tac [])
  >- (drop_intro >> rename1 `R r s` >>
      qexistsl_tac [`r`, `r`] >> simp [] >> metis_tac [])
QED

(* Lean: ConLeche.Model.HoleRelA.drop  Model_Inductives_NestPosAccKit.lean:62 *)
Theorem CL_Model_HoleRelA_drop:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(phi:CL_Name -> num) (w:num) (ctx:CL_NestCtx) (prog:CL_NestHole list) (d:num) (Deltaa:CL_Term_Term list) (R:(num -> 'V) -> (num -> 'V) -> bool).
          CL_Model_HoleRelA L env m phi w ctx prog d Deltaa R ==>
          (!(h:num).
             CL_NestCtx_hiAt ctx (LENGTH prog) <= h ==>
             h <= d ==>
             CL_Model_HoleRelA L env m phi w ctx prog h (DROP (d - h) Deltaa)
               (CL_Semantics_FrameRel_drop R (d - h)))))
Proof
  rpt strip_tac >>
  match_mp_tac (Q.SPECL
    [`L`, `env`, `m`, `phi`, `w`, `ctx`, `prog`, `prog`, `d`, `h`, `Deltaa`, `R`]
    nestposacc_drop_aux) >>
  simp [] >>
  fs [CL_Model_HoleRelA_def, CL_Model_holeP_def] >>
  first_assum ACCEPT_TAC ORELSE intLib.ARITH_TAC
QED

(* Lean: ConLeche.Model.HoleRelA.dropBase  Model_Inductives_NestPosAccKit.lean:91 *)
Theorem CL_Model_HoleRelA_dropBase:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(phi:CL_Name -> num) (w:num) (ctx:CL_NestCtx) (prog:CL_NestHole list) (d:num) (Deltaa:CL_Term_Term list) (R:(num -> 'V) -> (num -> 'V) -> bool).
          CL_Model_HoleRelA L env m phi w ctx prog d Deltaa R ==>
          CL_NestCtx_hiAt ctx (LENGTH prog) <= d ==>
          CL_Model_HoleRelA L env m phi w ctx [] (CL_NestCtx_hiAt ctx 0)
            (DROP (d - CL_NestCtx_hiAt ctx 0) Deltaa)
            (CL_Semantics_FrameRel_drop R (d - CL_NestCtx_hiAt ctx 0))))
Proof
  rpt strip_tac >>
  match_mp_tac (Q.SPECL
    [`L`, `env`, `m`, `phi`, `w`, `ctx`, `prog`, `[]`, `d`, `CL_NestCtx_hiAt ctx 0`, `Deltaa`, `R`]
    nestposacc_drop_aux) >>
  simp [CL_Model_holeQ_nil, oEL_THM, CL_NestCtx_hiAt_def] >>
  fs [CL_NestCtx_hiAt_def, CL_Model_holeP_def] >>
  intLib.ARITH_TAC
QED

(* Lean: ConLeche.Model.consList_replicate_lt  Model_Inductives_NestPosAccKit.lean:124 *)
Theorem CL_Model_consList_replicate_lt:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(n:num) (a:'V) (sigma:num -> 'V) (i:num). i < n ==> CL_Semantics_consList (REPLICATE n a) sigma i = a)
Proof
  rpt strip_tac >>
  qspecl_then [`REPLICATE n a`, `sigma`, `i`] mp_tac
    (MATCH_MP CL_Semantics_consList_getD_of_lt (ASSUME ``CL_SetTheory (L:'V CL_SetTheory_ops)``)) >>
  simp [CLT_PreludeTheory.CL_List_getD_def, CLT_PreludeTheory.CL_Option_getD_def, oEL_THM, EL_REPLICATE] >>
  `n - 1 - i < n` by intLib.ARITH_TAC >> simp []
QED

Theorem nestposacc_unextend_Q[local]:
  !ctx prog j n.
    CL_Model_HoleQ ctx prog (CL_NestCtx_hiAt ctx (LENGTH prog)) (j + LENGTH prog) n ==>
    CL_Model_HoleQ ctx [] (CL_NestCtx_hiAt ctx 0) j n
Proof
  rw [CL_Model_HoleQ_def, oEL_EQ_EL, CL_NestCtx_hiAt_def]
  >> qexists_tac `t` >> simp [] >> intLib.ARITH_TAC
QED

(* Lean: ConLeche.Model.HoleRelA.extendEmpty  Model_Inductives_NestPosAccKit.lean:131 *)
Theorem CL_Model_HoleRelA_extendEmpty:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(phi:CL_Name -> num) (w:num) (ctx:CL_NestCtx) (Delta0:CL_Term_Term list) (R00:(num -> 'V) -> (num -> 'V) -> bool).
          CL_Model_HoleRelA L env m phi w ctx [] (CL_NestCtx_hiAt ctx 0) Delta0 R00 ==>
          (!(prog:CL_NestHole list).
             (!(i:num) (hk:CL_NestHole).
                oEL i (REVERSE prog) = SOME hk ==>
                (!(x:CL_Expr). MEM x hk.key.ds ==> CL_Expr_WScoped (CL_NestCtx_hiAt ctx (LENGTH prog)) x)) ==>
             CL_Model_HoleRelA L env m phi w ctx prog (CL_NestCtx_hiAt ctx (LENGTH prog))
               (REPLICATE (LENGTH prog) (CL_Term_Term_sort 0) ++ Delta0)
               (\(sigma:num -> 'V) (sigma':num -> 'V).
                  ?(rho:num -> 'V) (rho':num -> 'V).
                    R00 rho rho' /\
                    sigma = CL_Semantics_consList (REPLICATE (LENGTH prog) (CL_SetTheory_empty L)) rho /\
                    sigma' = CL_Semantics_consList (REPLICATE (LENGTH prog) (CL_SetTheory_empty L)) rho'))))
Proof
  simp [CL_Model_HoleRelA_def] >>
  rpt (GEN_TAC ORELSE DISCH_THEN STRIP_ASSUME_TAC) >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >- (first_assum (fn setth =>
        let val rule = Q.SPECL [`Delta0`, `R00`, `LENGTH (prog:CL_NestHole list)`]
                        (MATCH_MP CL_Model_extendEmpty_dom setth)
        in first_assum (fn dom => ACCEPT_TAC (MP rule dom)) end))
  >- (drule_then irule CL_Model_extendEmpty_agree >> simp [])
  >- (fs [CL_Semantics_FrameRel_Symm_def] >>
      rw [] >> rename1 `R00 r s` >> qexistsl_tac [`s`, `r`] >> simp [] >> metis_tac [])
  >- (fs [CL_Semantics_PtFreeOn_def] >> rw [] >> rename1 `R00 r s` >>
      Cases_on `i < LENGTH prog`
      >- (drule_then (qspecl_then [`LENGTH prog`, `CL_SetTheory_empty L`, `r`, `i`] mp_tac)
            CL_Model_consList_replicate_lt >>
          simp [CL_Model_foldlApp_empty, CL_SetTheory_not_mem_empty]) >>
      `?j. i = j + LENGTH prog` by (qexists_tac `i - LENGTH prog` >> intLib.ARITH_TAC) >>
      gvs [] >>
      `CL_Model_HoleQ ctx [] (CL_NestCtx_hiAt ctx 0) j (LENGTH vs)` by
        metis_tac [nestposacc_unextend_Q] >>
      `CL_Semantics_consList (REPLICATE (LENGTH prog) (CL_SetTheory_empty L)) r
         (j + LENGTH prog) = r j` by
        (qspecl_then [`REPLICATE (LENGTH prog) (CL_SetTheory_empty L)`, `r`, `j`] mp_tac
           CL_Semantics_consList_apply_add >> simp []) >>
      metis_tac [])
  >- (rw [] >> rename1 `R00 r s` >> qexistsl_tac [`r`, `r`] >> simp [] >> metis_tac [])
QED
