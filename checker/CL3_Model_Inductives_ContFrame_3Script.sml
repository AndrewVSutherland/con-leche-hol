Theory CL3_Model_Inductives_ContFrame_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CL_Semantics_Sat_1 CLT_Kernel_Expr CLT_Kernel_Name CLT_SetTheory_Derive_Graphs
  CLT3_Kernel_Inductives_Positivity CLT_SetTheory_Core CLT_Semantics_Sat CLT_Kernel_Env CLT_Model_Env_EnvModel
  CLT_Verify_Shift CLT_Semantics_Interp CLT_SetTheory_Derive_Univ CL_Semantics_Interp_1
  CLT_SetTheory_Derive_Empty CLT_SetTheory_Derive_Pt CL_SetTheory_Core_1 CL3_Semantics_Inductives_HoleMono_1
  CL3_Semantics_Inductives_HoleMono_2 CL3_Model_Inductives_NestPosMono_1 CL3_Model_Inductives_NestPosMono_2
  CL3_Model_Inductives_NestPosMono_3 CL3_Semantics_NoBVar_1 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_SetTheory_Derive_Univ_1 CL3_Model_Inductives_StructFrameKit_1
  CL3_Model_Inductives_StructFrameKit_2 CL3_Model_Inductives_StructFrameKit_3
  CL3_Model_Inductives_StructFrameKit_4 CL3_Model_Inductives_StructFrameKit_5
  CL3_Model_Inductives_StructFrameKit_6 CL3_Model_Inductives_StructFrameKit_7
  CL3_Model_Inductives_StructFrameKit_8 CL3_Model_Inductives_StructFrameKit_9
  CL3_Model_Inductives_StructFrameKit_10 CL3_Model_Env_LfpAcc_1 CL3_Model_Env_LfpAcc_2 CL3_Model_Env_LfpAcc_3
  CL3_Model_Env_LfpAcc_4 CL3_Model_Env_LfpAcc_5 CL3_Model_Env_LfpAcc_6 CL3_Model_Env_LfpAcc_7
  CL3_Model_Env_LfpAcc_8 CL3_Model_Inductives_ContFrame_1 CL3_Model_Inductives_ContFrame_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.HoleRel.dropBase  Model_Inductives_ContFrame.lean:214 *)
Theorem CL_Model_HoleRel_dropBase:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(phi:CL_Name -> num) (ctx:CL_NestCtx) (prog:CL_NestHole list) (d:num) (Deltaa:CL_Term_Term list) (R:(num -> 'V) -> (num -> 'V) -> bool).
          CL_Model_HoleRel L env m phi ctx prog d Deltaa R ==>
          CL_NestCtx_hiAt ctx (LENGTH prog) <= d ==>
          CL_Model_HoleRel L env m phi ctx [] (CL_NestCtx_hiAt ctx 0)
            (DROP (d - CL_NestCtx_hiAt ctx 0) Deltaa)
            (CL_Semantics_FrameRel_drop R (d - CL_NestCtx_hiAt ctx 0))))
Proof
  simp [CL_Model_HoleRel_def, CL_Semantics_FrameRel_drop_def,
        CL_Semantics_FrameRel_AgreesOff_def, CL_Semantics_AgreeOff_def,
        CL_Semantics_HoleOn_def, oEL_THM] >>
  rpt (gen_tac ORELSE disch_then strip_assume_tac) >> rpt conj_tac
  >- (rpt strip_tac >> gvs [] >> metis_tac [CL_Semantics_Sat_drop])
  >- (rpt strip_tac >> gvs [] >>
      `~CL_Model_holeP d ctx.nP (CL_NestCtx_hiAt ctx (LENGTH prog))
          (i + (d - CL_NestCtx_hiAt ctx 0))` by
        (gvs [CL_Model_holeP_def, CL_NestCtx_hiAt_def] >> intLib.ARITH_TAC) >>
      metis_tac [])
  >- (rpt strip_tac >> gvs [] >>
      `CL_NestCtx_hiAt ctx 0 - 1 - (ctx.nP + t) + (d - CL_NestCtx_hiAt ctx 0) =
       d - 1 - (ctx.nP + t)` by
        (gvs [CL_NestCtx_hiAt_def] >> intLib.ARITH_TAC) >>
      fs [] >> metis_tac [])
QED

(* Lean: ConLeche.Model.extendEmpty_dom  Model_Inductives_ContFrame.lean:243 *)
Theorem CL_Model_extendEmpty_dom:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(Delta0:CL_Term_Term list) (R00:(num -> 'V) -> (num -> 'V) -> bool) (n:num).
       (!(rho:num -> 'V) (rho':num -> 'V).
          R00 rho rho' ==> CL_Semantics_Sat L Delta0 rho /\ CL_Semantics_Sat L Delta0 rho') ==>
       (!(sigma:num -> 'V) (sigma':num -> 'V).
          (?(rho:num -> 'V) (rho':num -> 'V).
             R00 rho rho' /\
             sigma = CL_Semantics_consList (REPLICATE n (CL_SetTheory_empty L)) rho /\
             sigma' = CL_Semantics_consList (REPLICATE n (CL_SetTheory_empty L)) rho') ==>
          CL_Semantics_Sat L (REPLICATE n (CL_Term_Term_sort 0) ++ Delta0) sigma /\
          CL_Semantics_Sat L (REPLICATE n (CL_Term_Term_sort 0) ++ Delta0) sigma'))
Proof
  rpt strip_tac >> gvs [] >>
  `!k rho. CL_Semantics_SpineFit L rho (REPLICATE k (CL_Term_Term_sort 0))
      (REPLICATE k (CL_SetTheory_empty L))` by
    (Induct >> simp [REPLICATE, CL_Semantics_SpineFit_def,
                     CL_Semantics_interp_sort, CL_SetTheory_empty_mem_univ]) >>
  `!r0. CL_Semantics_Sat L Delta0 r0 ==>
       CL_Semantics_Sat L (REPLICATE n (CL_Term_Term_sort 0) ++ Delta0)
         (CL_Semantics_consList (REPLICATE n (CL_SetTheory_empty L)) r0)` by
    (gen_tac >> disch_tac >>
     `CL_Semantics_Sat L (REVERSE (REPLICATE n (CL_Term_Term_sort 0)) ++ Delta0)
        (CL_Semantics_consList (REPLICATE n (CL_SetTheory_empty L)) r0)` by
       (irule CL_Model_sat_of_spineFit >> simp []) >>
     fs []) >>
  metis_tac []
QED

Theorem contFrame_consList_replicate_add[local]:
  !n x rho i. CL_Semantics_consList (REPLICATE n x) rho (i + n) = rho i
Proof
  metis_tac [CL_Semantics_consList_apply_add, LENGTH_REPLICATE]
QED

Theorem contFrame_consList_replicate_lt[local]:
  !n x rho k. k < n ==> CL_Semantics_consList (REPLICATE n x) rho k = x
Proof
  Induct >> simp [REPLICATE, CL_Semantics_consList_def] >>
  rpt strip_tac >> Cases_on `k < n` >> simp [] >>
  `k = n` by intLib.ARITH_TAC >>
  gvs [] >>
  metis_tac [contFrame_consList_replicate_add, ADD_CLAUSES, CL_Semantics_cons_def]
QED

(* Lean: ConLeche.Model.extendEmpty_agree  Model_Inductives_ContFrame.lean:265 *)
Theorem CL_Model_extendEmpty_agree:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(ctx:CL_NestCtx) (R00:(num -> 'V) -> (num -> 'V) -> bool) (n:num).
       CL_Semantics_FrameRel_AgreesOff R00
         (CL_Model_holeP (CL_NestCtx_hiAt ctx 0) ctx.nP (CL_NestCtx_hiAt ctx 0)) ==>
       CL_Semantics_FrameRel_AgreesOff
         (\(sigma:num -> 'V) (sigma':num -> 'V).
            ?(rho:num -> 'V) (rho':num -> 'V).
              R00 rho rho' /\
              sigma = CL_Semantics_consList (REPLICATE n (CL_SetTheory_empty L)) rho /\
              sigma' = CL_Semantics_consList (REPLICATE n (CL_SetTheory_empty L)) rho')
         (CL_Model_holeP (CL_NestCtx_hiAt ctx n) ctx.nP (CL_NestCtx_hiAt ctx n)))
Proof
  simp [CL_Semantics_FrameRel_AgreesOff_def, CL_Semantics_AgreeOff_def] >>
  rpt strip_tac >> gvs [] >>
  `?j. i = j + n` by
    (qexists_tac `i - n` >>
     fs [CL_Model_holeP_def, CL_NestCtx_hiAt_def] >> intLib.ARITH_TAC) >>
  gvs [contFrame_consList_replicate_add] >>
  `~CL_Model_holeP (CL_NestCtx_hiAt ctx 0) ctx.nP (CL_NestCtx_hiAt ctx 0) j` by
    (fs [CL_Model_holeP_def, CL_NestCtx_hiAt_def] >> intLib.ARITH_TAC) >>
  metis_tac []
QED

(* Lean: ConLeche.Model.HoleRel.extendEmpty  Model_Inductives_ContFrame.lean:286 *)
Theorem CL_Model_HoleRel_extendEmpty:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(phi:CL_Name -> num) (ctx:CL_NestCtx) (Delta0:CL_Term_Term list) (R00:(num -> 'V) -> (num -> 'V) -> bool).
          CL_Model_HoleRel L env m phi ctx [] (CL_NestCtx_hiAt ctx 0) Delta0 R00 ==>
          (!(prog:CL_NestHole list).
             (!(i:num) (hk:CL_NestHole).
                oEL i (REVERSE prog) = SOME hk ==>
                (!(x:CL_Expr). MEM x hk.key.ds ==> CL_Expr_WScoped (CL_NestCtx_hiAt ctx (LENGTH prog)) x)) ==>
             CL_Model_HoleRel L env m phi ctx prog (CL_NestCtx_hiAt ctx (LENGTH prog))
               (REPLICATE (LENGTH prog) (CL_Term_Term_sort 0) ++ Delta0)
               (\(sigma:num -> 'V) (sigma':num -> 'V).
                  ?(rho:num -> 'V) (rho':num -> 'V).
                    R00 rho rho' /\
                    sigma = CL_Semantics_consList (REPLICATE (LENGTH prog) (CL_SetTheory_empty L)) rho /\
                    sigma' = CL_Semantics_consList (REPLICATE (LENGTH prog) (CL_SetTheory_empty L)) rho'))))
Proof
  simp [CL_Model_HoleRel_def] >>
  rpt (gen_tac ORELSE disch_then strip_assume_tac) >> rpt conj_tac
  >- (drule CL_Model_extendEmpty_dom >>
      disch_then (qspecl_then [`Delta0`, `R00`, `LENGTH prog`] assume_tac) >>
      metis_tac [])
  >- (irule CL_Model_extendEmpty_agree >> simp [])
  >- (simp [CL_Semantics_HoleOn_def] >> rpt strip_tac >> gvs [] >>
      `CL_NestCtx_hiAt ctx (LENGTH prog) - (t + (ctx.nP + 1)) =
       CL_NestCtx_hiAt ctx 0 - (t + (ctx.nP + 1)) + LENGTH prog` by
        (simp [CL_NestCtx_hiAt_def] >> intLib.ARITH_TAC) >>
      simp [contFrame_consList_replicate_add] >>
      fs [CL_Semantics_HoleOn_def] >> metis_tac [])
  >- (simp [CL_Semantics_HoleOn_def] >> rpt strip_tac >> gvs [] >>
      `i < LENGTH prog` by fs [oEL_EQ_EL] >>
      `CL_NestCtx_hiAt ctx (LENGTH prog) - 1 - (CL_NestCtx_hiAt ctx 0 + i) < LENGTH prog` by
        (simp [CL_NestCtx_hiAt_def] >> intLib.ARITH_TAC) >>
      simp [contFrame_consList_replicate_lt, CL_SetTheory_Subset_refl])
  >- metis_tac []
QED
