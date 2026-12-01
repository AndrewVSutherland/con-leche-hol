Theory CL3_Model_Inductives_SumKit_5
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Level CLT3_Kernel_Error CL_Semantics_Tower_TowerKit_1 CLT_Kernel_Env CLT_Term_Syntax
  CLT_Kernel_Level CLT_Kernel_CoreDefs CLT_Kernel_Expr CLT_Kernel_Name CLT_Semantics_Interp
  CLT_SetTheory_Derive_Univ CLT3_Kernel_Inductives_StructParts CL_Verify_Denote_IndFrame_1 CL_Verify_Level_1
  CLT3_Kernel_Env CL_SetTheory_Derive_TypeU_1 CLT_Semantics_WellDenoted CLT_Kernel_ExprOps
  CLT_Semantics_Tower_TowerKit CL_Model_OpenedCtx_1 CLT_Semantics_Sat CLT_SetTheory_Core CL_Kernel_ExprOps_1
  CLT_Model_Env_EnvModel CL_SetTheory_Derive_Univ_1 CLT_Model_Currency CLT_Verify_Shift CLT_Verify_Denote
  CLT_SetTheory_Derive_TypeU CLT_Verify_InferLeaves CL3_Semantics_Tower_SumTower_1
  CL3_Semantics_Tower_SumTower_2 CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4
  CL3_Semantics_Tower_SumTower_5 CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7
  CL3_Semantics_Tower_SumTower_8 CL3_Semantics_Tower_SumTower_9 CL3_Semantics_Tower_SumTower_10
  CL3_Semantics_Tower_SumTower_11 CL3_Semantics_Tower_SumTower_12 CL3_Semantics_Tower_SumTower_13
  CL3_Semantics_Tower_SumTower_14 CL3_Semantics_Tower_SumTower_15 CL3_Semantics_Tower_SumTower_16
  CL3_Semantics_Tower_SumTower_17 CL3_Semantics_Tower_SumTower_18 CL3_Semantics_Tower_SumTower_19
  CL3_Semantics_Tower_SumTower_20 CL3_Semantics_Tower_SumTower_21 CL3_Semantics_Tower_SumTower_22
  CL3_Semantics_Tower_SumTower_23 CL3_Semantics_Tower_SumTower_24 CL3_Verify_Inductives_DirectInv_1
  CL3_Verify_Inductives_DirectInv_2 CL3_Verify_Inductives_DirectInv_3 CL3_Model_Inductives_StructFrameKit_1
  CL3_Model_Inductives_StructFrameKit_2 CL3_Model_Inductives_StructFrameKit_3
  CL3_Model_Inductives_StructFrameKit_4 CL3_Model_Inductives_StructFrameKit_5
  CL3_Model_Inductives_StructFrameKit_6 CL3_Model_Inductives_StructFrameKit_7
  CL3_Model_Inductives_StructFrameKit_8 CL3_Model_Inductives_StructFrameKit_9
  CL3_Model_Inductives_StructFrameKit_10 CL3_Model_Inductives_StructRecKit_1
  CL3_Model_Inductives_StructRecKit_2 CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
  CL3_Kernel_TypeChecker_1 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3
  CL3_Model_Env_EnvModelM_4 CL3_Model_IndTele_1 CL3_Verify_Extend_Inversions_1 CL3_Kernel_CheckerBase_1
  CL3_Kernel_Inductives_StructInstall_1 CL3_Model_Inductives_SumKit_1 CL3_Model_Inductives_SumKit_2
  CL3_Model_Inductives_SumKit_3 CL3_Model_Inductives_SumKit_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem sumkit5_oEL_append_left[local]:
  !xs ys i x. oEL i xs = SOME x ==> oEL i (xs ++ ys) = SOME x
Proof
  simp [oEL_THM, EL_APPEND1] >> metis_tac []
QED

Theorem sumkit5_oEL_append_right[local]:
  !xs ys j. oEL (LENGTH xs + j) (xs ++ ys) = oEL j ys
Proof
  simp [oEL_THM, EL_APPEND2]
QED

Theorem sumkit5_oEL_map_some[local]:
  !xs f i y. oEL i (MAP f xs) = SOME y ==>
    ?x. oEL i xs = SOME x /\ f x = y
Proof
  rw [oEL_THM, EL_MAP] >> fs [EL_MAP] >> metis_tac []
QED

Theorem sumkit5_reverse_cut[local]:
  !xs p. REVERSE xs = REVERSE (DROP p xs) ++ REVERSE (TAKE p xs)
Proof
  metis_tac [TAKE_DROP, REVERSE_APPEND]
QED

Theorem sumkit5_prefix_frame[local]:
  !xs p f j. LENGTH xs = p + f /\ j <= f ==>
    DROP (p + f - (p + j)) (REVERSE xs) =
      REVERSE (TAKE j (DROP p xs)) ++ REVERSE (TAKE p xs)
Proof
  rpt strip_tac >>
  `p + f - (p + j) = f - j` by decide_tac >>
  `LENGTH (DROP p xs) = f` by simp [] >>
  CONV_TAC (LAND_CONV (RAND_CONV (PURE_ONCE_REWRITE_CONV
    [Q.SPECL [`xs`, `p`] sumkit5_reverse_cut]))) >>
  simp [DROP_APPEND1, DROP_REVERSE, BUTLASTN_TAKE] >>
  `f - (f - j) = j` by decide_tac >> simp []
QED

Theorem sumkit5_field_entry[local]:
  !xs p f j d. LENGTH xs = p + f /\ j < f ==>
    CL_List_getD (REVERSE xs) (p + f - 1 - (p + j)) d =
    CL_List_getD (DROP p xs) j d
Proof
  rpt strip_tac >>
  `p + f - 1 - (p + j) = f - 1 - j` by decide_tac >>
  `LENGTH (DROP p xs) = f` by simp [] >>
  `f - 1 - j < f /\ f - 1 - (f - 1 - j) = j` by decide_tac >>
  CONV_TAC (LAND_CONV (RATOR_CONV (RATOR_CONV (RAND_CONV
    (PURE_ONCE_REWRITE_CONV [Q.SPECL [`xs`, `p`] sumkit5_reverse_cut]))))) >>
  simp [CL_List_getD_def, oEL_THM, EL_APPEND1, EL_REVERSE, GSYM ADD1]
QED

fun sumkit5_specs [] ttac th = ttac (DISCH_ALL th)
  | sumkit5_specs (q :: qs) ttac th =
      if boolSyntax.is_forall (concl th) then Q.SPEC_THEN q (sumkit5_specs qs ttac) th
      else sumkit5_specs (q :: qs) ttac (UNDISCH th);

(* Lean: ConLeche.Model.ctorFramesGen  Model_Inductives_SumKit.lean:585 *)
Theorem CL_Model_ctorFramesGen:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(FF:num) (TT:CL_Name) (lps:CL_Name list) (nP:num) (nF:num) (nIdx:num) (resSort:CL_Level) (isProp:bool) (large:bool) (cvC:CL_ConstantVal) (cvTa:CL_ConstantVal) (cvCa:CL_ConstantVal) (env0:CL_Env) (sorts:CL_Level list).
          CL_SumCtorRun CL_CheckMode_verified FF env0 env TT lps nP nIdx resSort isProp large cvC nF cvTa
            cvCa
            sorts ==>
          ~CL_Expr_hasFvar cvTa.type ==>
          CL_Expr_looseBVarsBounded 0 cvTa.type ==>
          (isProp ==> CL_Level_isEquiv resSort CL_Level_zero = SOME T) ==>
          (!(ppsAll:(CL_Name -> num) -> CL_Term_Term list).
             CL_Model_FormerData L env (FST mp) cvTa (nP + nIdx) resSort ppsAll ==>
             (!(idxArgs:CL_Expr list) (ds:(CL_Name -> num) -> CL_Term_Term list) (Es:(CL_Name -> num) -> CL_Term_Term list) (srcs:num option list).
                CL_Model_CtorDataI L env (FST mp) TT lps cvCa nP nF nIdx resSort isProp large idxArgs ds Es
                  srcs ==>
                (!(psi:CL_Name -> num).
                   ?(B:CL_Term_Term). FST mp TT psi = CL_Semantics_mkLamsAV (ppsAll psi) B) ==>
                (!(psi:CL_Name -> num) (rho:num -> 'V).
                   CL_Semantics_Sat L (REVERSE (TAKE nP (ppsAll psi))) rho <=>
                     CL_Semantics_Sat L (REVERSE (TAKE nP (ds psi))) rho) /\
                (!(psi:CL_Name -> num) (rho:num -> 'V).
                   CL_Semantics_Sat L (REVERSE (TAKE nP (ds psi))) rho ==>
                   CL_Semantics_FieldsOkB L (CL_Level_eval psi resSort) rho (DROP nP (ds psi)) /\
                   (~isProp ==>
                    CL_Semantics_FieldsBound L (CL_Level_eval psi resSort) rho (DROP nP (ds psi))) /\
                   (!(bs:'V list).
                      CL_Semantics_SpineFit L rho (DROP nP (ds psi)) bs ==>
                      (!(E:CL_Term_Term).
                         MEM E (Es psi) ==> CL_Semantics_WellDenoted L (CL_Semantics_consList bs rho) E) /\
                      CL_Semantics_SpineFit L rho (DROP nP (ppsAll psi))
                        (CL_Semantics_idxValsAt L rho (Es psi) bs))) /\
                LENGTH sorts = nF /\
                (!(j:num).
                   j < nF ==> ~isProp ==> CL_Level_leq (CL_List_getD sorts j CL_Level_zero) resSort = SOME T) /\
                (!(psi:CL_Name -> num) (rho:num -> 'V).
                   CL_Semantics_Sat L (REVERSE (TAKE nP (ds psi))) rho ==>
                   (!(j:num).
                      j < nF ==>
                      (!(ass:'V list).
                         CL_Semantics_SpineFit L rho (TAKE j (DROP nP (ds psi))) ass ==>
                         L.Mem
                           (CL_Semantics_interp L (CL_Semantics_consList ass rho)
                              (CL_List_getD (DROP nP (ds psi)) j CL_Term_instInhabitedTerm))
                           (CL_SetTheory_univ L (CL_Level_eval psi (CL_List_getD sorts j CL_Level_zero))))))))))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  rpt gen_tac >> disch_tac >> rpt disch_tac >>
  gen_tac >> disch_tac >> rpt gen_tac >> rpt disch_tac >>
  qpat_x_assum `CL_SumCtorRun CL_CheckMode_verified FF env0 env TT lps nP nIdx resSort isProp large cvC nF cvTa cvCa sorts` mp_tac >>
  simp [CL_SumCtorRun_def, CL_FieldSorts_def] >> strip_tac >>
  qpat_x_assum `cvCa = cvC` (SUBST_ALL_TAC o SYM) >>
  `CL_Expr_looseBVarsBounded 0 cvCa.type /\ ~CL_Expr_hasFvar cvCa.type` by
    (drule_then strip_assume_tac CL_checkConstantVal_inv >> simp []) >>
  pop_assum strip_assume_tac >>
  drule_then assume_tac CL_Verify_openPisAtFvars_length >>
  `LENGTH fvsP = nP` by metis_tac [CL_Verify_openPisAtFvars_length] >>
  `CL_openPisAtFvars (nP + nF) cvCa.type 0 =
     SOME (fvsP ++ xFvs, CL_Expr_mkAppN (CL_Expr_const TT (MAP CL_Level_param lps)) (fvsP ++ idxArgs'))` by
    (irule CL_Model_openPisAtFvars_add >> simp [] >> first_assum ACCEPT_TAC) >>
  `!j. j < nF ==> ~isProp ==>
       CL_Level_leq (CL_List_getD sorts j CL_Level_zero) resSort = SOME T` by
    (rpt gen_tac >> strip_tac >>
     qpat_x_assum `!i. i < nF ==> ?fv ty u. _` (qspec_then `j` mp_tac) >>
     simp [] >> strip_tac >> simp [CL_List_getD_def, CL_Option_getD_def]) >>
  `!i. i < nP ==> ?a b.
       oEL i (fvsP ++ xFvs) = SOME a /\ oEL i tfvs = SOME b /\
       CL_isDefEqCore CL_CheckMode_verified F env FF i
         (CL_Expr_fvarTypeD a) (CL_Expr_fvarTypeD b) = CL_Except_ok T` by
    (rpt strip_tac >> drule CL_checkStructDomsAt_inv >>
     disch_then (qspec_then `i` mp_tac) >> simp [] >> strip_tac >>
     drule_all sumkit5_oEL_map_some >> strip_tac >>
     metis_tac [sumkit5_oEL_append_left]) >>
  (* Work at a fixed universe valuation. *)
  qpat_x_assum `CL_Model_FormerData _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [CL_Model_FormerData_def]) >>
  qpat_x_assum `CL_Model_CtorDataI _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [CL_Model_CtorDataI_def]) >>
  `!psi.
     (!rho. CL_Semantics_Sat L (REVERSE (TAKE nP (ppsAll psi))) rho <=>
            CL_Semantics_Sat L (REVERSE (TAKE nP (ds psi))) rho) /\
     (!rho. CL_Semantics_Sat L (REVERSE (TAKE nP (ds psi))) rho ==>
       CL_Semantics_FieldsOkB L (CL_Level_eval psi resSort) rho (DROP nP (ds psi)) /\
       (~isProp ==> CL_Semantics_FieldsBound L (CL_Level_eval psi resSort) rho (DROP nP (ds psi))) /\
       (!bs. CL_Semantics_SpineFit L rho (DROP nP (ds psi)) bs ==>
          (!E. MEM E (Es psi) ==> CL_Semantics_WellDenoted L (CL_Semantics_consList bs rho) E) /\
          CL_Semantics_SpineFit L rho (DROP nP (ppsAll psi)) (CL_Semantics_idxValsAt L rho (Es psi) bs))) /\
     (!rho. CL_Semantics_Sat L (REVERSE (TAKE nP (ds psi))) rho ==>
        !j. j < nF ==> !ass. CL_Semantics_SpineFit L rho (TAKE j (DROP nP (ds psi))) ass ==>
          L.Mem (CL_Semantics_interp L (CL_Semantics_consList ass rho)
                    (CL_List_getD (DROP nP (ds psi)) j CL_Term_instInhabitedTerm))
                (CL_SetTheory_univ L (CL_Level_eval psi (CL_List_getD sorts j CL_Level_zero))) )` suffices_by
    (strip_tac >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
     gen_tac >> first_x_assum (qspec_then `psi` strip_assume_tac) >> simp []) >>
  gen_tac >>
  `CL_Model_ClaimsAt L env (FST mp) psi FF` by
    (irule CL_Model_claimsAt_of >> simp []) >>
  `?Gamma Rt.
     CL_Model_PiTeleAV nP (CL_Semantics_mkPisAV (ppsAll psi) (CL_Term_Term_sort (CL_Level_eval psi resSort))) Gamma Rt /\
     CL_Model_Opened L env (FST mp) psi nP cvTa.type tfvs trest Gamma Rt` by
    (irule CL_Model_opened_of >> simp []) >>
  drule_then strip_assume_tac CL_Model_stripPisAV_of_piTeleAV >>
  `nP <= LENGTH (ppsAll psi)` by simp [] >>
  drule_then (qspec_then `CL_Term_Term_sort (CL_Level_eval psi resSort)` assume_tac)
    CL_Model_stripPisAV_mkPisAV_take >>
  `pps = TAKE nP (ppsAll psi)` by metis_tac [optionTheory.SOME_11,pairTheory.PAIR_EQ] >>
  `CL_Model_Opened L env (FST mp) psi (nP + nF) cvCa.type (fvsP ++ xFvs)
     (CL_Expr_mkAppN (CL_Expr_const TT (MAP CL_Level_param lps)) (fvsP ++ idxArgs'))
     (REVERSE (ds psi)) (CL_Model_ctorBodyAVI L env (FST mp) TT nP nF psi (Es psi))` by
    (irule CL_Model_opened_of_peel >> simp [] >>
     fs [CL_Model_WellDenotedTy_def]) >>
  `!rho. CL_Semantics_Sat L (REVERSE (TAKE nP (ppsAll psi))) rho <=>
         CL_Semantics_Sat L (REVERSE (TAKE nP (ds psi))) rho` by
    (qpat_x_assum `pps = TAKE nP (ppsAll psi)` SUBST_ALL_TAC >>
     qpat_x_assum `REVERSE (TAKE nP (ppsAll psi)) = Gamma` (SUBST_ALL_TAC o SYM) >>
     sumkit5_specs [`L`, `env`, `psi`, `FST mp`, `FF`, `nP`, `nF`, `cvTa.type`, `cvCa.type`,
      `tfvs`, `fvsP ++ xFvs`, `trest`,
      `CL_Expr_mkAppN (CL_Expr_const TT (MAP CL_Level_param lps)) (fvsP ++ idxArgs')`,
      `REVERSE (TAKE nP (ppsAll psi))`, `REVERSE (ds psi)`, `Rt`,
      `CL_Model_ctorBodyAVI L env (FST mp) TT nP nF psi (Es psi)`, `nP`] mp_tac CL_Model_paramFrames >>
     `DROP (nP + nF - nP) (REVERSE (ds psi)) = REVERSE (TAKE nP (ds psi))` by
       (qspecl_then [`ds psi`, `nP`, `nF`, `0`] mp_tac sumkit5_prefix_frame >> simp []) >>
     simp [EQ_SYM_EQ] >> metis_tac []) >>
  `LENGTH (ds psi) = nP + nF` by simp [] >>
  `LENGTH (DROP nP (ds psi)) = nF` by simp [] >>
  `!j. j < nF ==> ?u. oEL j sorts = SOME u /\
      (~isProp ==> CL_Level_leq u resSort = SOME T) /\
      !rho. CL_Semantics_Sat L (DROP (nP + nF - (nP + j)) (REVERSE (ds psi))) rho ==>
      L.Mem (CL_Semantics_interp L rho
        (CL_List_getD (REVERSE (ds psi)) (nP + nF - 1 - (nP + j)) CL_Term_instInhabitedTerm))
        (CL_SetTheory_univ L (CL_Level_eval psi u))` by
    (rpt strip_tac >>
     qpat_x_assum `!i. i < nF ==> ?fv ty u. _` (qspec_then `j` mp_tac) >>
     simp [] >> strip_tac >> qexists_tac `u` >> simp [] >>
     `oEL (nP + j) (fvsP ++ xFvs) = SOME fv` by
       (qspec_then `fvsP` (mp_tac o Q.SPECL [`xFvs`, `j`]) sumkit5_oEL_append_right >> simp []) >>
     qpat_x_assum `CL_Model_Opened _ _ _ _ (_ + _) _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [CL_Model_Opened_def]) >>
     qpat_x_assum `!i x. oEL i (fvsP ++ xFvs) = SOME x ==> (?ty. _) /\ _`
       (qspecl_then [`nP + j`, `fv`] mp_tac) >>
     qpat_x_assum `!i x. oEL i (fvsP ++ xFvs) = SOME x ==> CL_Verify_denote _ _ _ _ _ = SOME _`
       (qspecl_then [`nP + j`, `fv`] mp_tac) >> simp [] >> rpt strip_tac >>
     qpat_x_assum `fv = CL_Expr_fvar _ _` (K ALL_TAC) >>
     `CL_Model_CtxOk L env (FST mp) psi (nP + j)
       (DROP (nP + nF - (nP + j)) (REVERSE (ds psi))) (CL_Expr_fvarTypeD fv)` by
       (qpat_x_assum `!i. i <= nP + nF ==> !x. _` (qspecl_then [`nP + j`] mp_tac) >>
        simp [] >> disch_then (qspec_then `CL_Expr_fvarTypeD fv` mp_tac) >> simp []) >>
     sumkit5_specs [`L`, `env`, `psi`, `FST mp`, `FF`, `nP + j`, `CL_Expr_fvarTypeD fv`, `ty`, `u`,
       `DROP (nP + nF - (nP + j)) (REVERSE (ds psi))`,
       `CL_List_getD (REVERSE (ds psi)) (nP + nF - 1 - (nP + j)) CL_Term_instInhabitedTerm`]
       mp_tac CL_Model_ClaimsAt_sortRow >> simp [] >>
     disch_then (qspec_then `rho` mp_tac) >> simp []) >>
  `!j rho. j < nF ==>
      CL_Semantics_Sat L (DROP (nP + nF - (nP + j)) (REVERSE (ds psi))) rho ==>
      CL_Level_eval psi resSort <> 0 ==>
      L.Mem (CL_Semantics_interp L rho
        (CL_List_getD (REVERSE (ds psi)) (nP + nF - 1 - (nP + j)) CL_Term_instInhabitedTerm))
        (CL_SetTheory_univ L (CL_Level_eval psi resSort))` by
    (rpt strip_tac >>
     `~isProp` by (strip_tac >> res_tac >>
       drule_then (qspec_then `psi` mp_tac) CL_Level_isEquiv_sound >> fs [CL_Level_eval_def]) >>
     qpat_x_assum `!j. j < nF ==> ?u. _` (qspec_then `j` mp_tac) >> simp [] >> strip_tac >>
     `CL_Level_eval psi u <= CL_Level_eval psi resSort` by
       metis_tac [CL_Level_leq_sound] >>
     `CL_SetTheory_Subset L (CL_SetTheory_univ L (CL_Level_eval psi u))
        (CL_SetTheory_univ L (CL_Level_eval psi resSort))` by
       (irule CL_SetTheory_univ_mono >> simp []) >>
     fs [CL_SetTheory_Subset_def]) >>
  rpt conj_tac >- first_assum ACCEPT_TAC
  >- (rpt gen_tac >> disch_tac >>
      `CL_Semantics_Sat L (DROP (nP + nF - (nP + 0)) (REVERSE (ds psi))) rho` by
        simp [sumkit5_prefix_frame] >>
      `CL_Model_fieldsFrom (REVERSE (ds psi)) (nP + nF) nP nF 0 = DROP nP (ds psi)` by
        simp [CL_Model_fieldsFrom_eq_drop] >>
      rpt conj_tac
      >- (sumkit5_specs [`L`, `CL_Level_eval psi resSort`, `REVERSE (ds psi)`, `nP+nF`, `nP`, `nF`, `0`, `rho`]
            mp_tac CL_Model_fieldsOkB_of_frame >>
          fs [CL_Model_Opened_def])
      >- (disch_tac >>
          sumkit5_specs [`L`, `REVERSE (ds psi)`, `nP+nF`, `nP`, `nF`, `CL_Level_eval psi resSort`, `0`, `rho`]
            mp_tac CL_Model_fieldsBound_of_frame >>
          simp [] >> impl_tac
          >- (rpt strip_tac >>
              qpat_x_assum `!j. j < nF ==> ?u. _` (qspec_then `j` mp_tac) >> simp [] >> strip_tac >>
              `CL_Level_eval psi u <= CL_Level_eval psi resSort` by metis_tac [CL_Level_leq_sound] >>
              `CL_SetTheory_Subset L (CL_SetTheory_univ L (CL_Level_eval psi u))
                 (CL_SetTheory_univ L (CL_Level_eval psi resSort))` by
                (irule CL_SetTheory_univ_mono >> simp []) >>
              fs [CL_SetTheory_Subset_def]) >>
          simp [])
      >- (qx_gen_tac `vs` >> disch_tac >>
          `LENGTH vs = nF` by
            (sumkit5_specs [`L`, `DROP nP (ds psi)`, `rho`, `vs`]
              mp_tac CL_Semantics_SpineFit_length_eq >> simp []) >>
          `CL_Semantics_Sat L (REVERSE (ds psi)) (CL_Semantics_consList vs rho)` by
            (CONV_TAC (LAND_CONV
              (PURE_ONCE_REWRITE_CONV [Q.SPECL [`ds psi`, `nP`] sumkit5_reverse_cut])) >>
             irule CL_Model_sat_of_spineFit >> simp []) >>
          qabbrev_tac `sigma = CL_Semantics_consList vs rho` >>
          qabbrev_tac `args = CL_Model_paramBvars nP nF ++ Es psi` >>
          `CL_Semantics_WellDenoted L sigma (CL_Term_Term_mkAppN (FST mp TT psi) args)` by
            (fs [CL_Model_Opened_def, CL_Model_ctorBodyAVI_def, Abbr`args`]) >>
          `CL_SetTheory_IsTy L (CL_Semantics_interp L sigma (CL_Term_Term_mkAppN (FST mp TT psi) args))` by
            (qpat_x_assum `!psi rho. CL_Model_WellDenotedTy _ _ _` (qspec_then `psi` assume_tac) >>
             drule_all CL_Model_IsTy_body_of_sat >> simp [CL_Model_ctorBodyAVI_def, Abbr`args`]) >>
          conj_tac
          >- (drule_all CL_Model_WellDenoted_mkAppN_inv >>
              simp [Abbr`args`, MEM_APPEND] >> metis_tac []) >>
          qpat_x_assum `!psi. ?B. FST mp TT psi = _` (qspec_then `psi` strip_assume_tac) >>
          `LENGTH args = LENGTH (ppsAll psi)` by simp [Abbr`args`, CL_Model_paramBvars_def, LENGTH_COUNT_LIST] >>
          `CL_Semantics_SpineFit L sigma (ppsAll psi) (MAP (CL_Semantics_interp L sigma) args)` by
            (sumkit5_specs [`L`, `B`, `args`, `ppsAll psi`, `sigma`, `sigma`, `FST mp TT psi`]
              mp_tac CL_Model_spineFit_of_wellDenoted_lams >>
             simp [TAKE_LENGTH_ID_rwt] >>
             metis_tac [CL_SetTheory_IsTy_ne_pt]) >>
          `?as1 as2. MAP (CL_Semantics_interp L sigma) args = as1 ++ as2 /\
             CL_Semantics_SpineFit L sigma (TAKE nP (ppsAll psi)) as1 /\
             CL_Semantics_SpineFit L (CL_Semantics_consList as1 sigma) (DROP nP (ppsAll psi)) as2` by
            (irule CL_Semantics_spineFit_append_inv >> simp []) >>
          `LENGTH as1 = nP` by
            (sumkit5_specs [`L`, `TAKE nP (ppsAll psi)`, `sigma`, `as1`]
              mp_tac CL_Semantics_SpineFit_length_eq >> simp [LENGTH_TAKE, MIN_DEF]) >>
          `as1 = MAP (CL_Semantics_interp L sigma) (CL_Model_paramBvars nP nF) /\
           as2 = MAP (CL_Semantics_interp L sigma) (Es psi)` by
            (qpat_x_assum `MAP _ args = as1 ++ as2` mp_tac >>
             simp [Abbr`args`, MAP_APPEND, APPEND_11_LENGTH, CL_Model_paramBvars_def, LENGTH_COUNT_LIST]) >>
          `MAP (CL_Semantics_interp L sigma) (CL_Model_paramBvars nP nF) =
             MAP rho (REVERSE (COUNT_LIST nP))` by
            (`!j. sigma (j + nF) = rho j` by
               (qpat_x_assum `LENGTH vs = nF` (SUBST1_TAC o SYM) >>
                simp [Abbr`sigma`, CL_Semantics_consList_apply_add]) >>
             sumkit5_specs [`L`, `nP`, `nF`, `rho`, `sigma`]
               mp_tac CL_Model_map_paramBvarsAt_interp >>
             simp [CL_Model_paramBvars_eq_paramBvarsAt]) >>
          `CL_Semantics_SpineFit L
             (CL_Semantics_consList (MAP rho (REVERSE (COUNT_LIST nP))) sigma)
             (DROP nP (ppsAll psi)) (MAP (CL_Semantics_interp L sigma) (Es psi))` by fs [] >>
          `CL_Semantics_DomsBelow nP (DROP nP (ppsAll psi))` by
            (qspecl_then [`0`, `ppsAll psi`, `nP`] mp_tac CL_Model_DomsBelow_drop >> simp []) >>
          sumkit5_specs [`L`, `DROP nP (ppsAll psi)`, `nP`,
            `CL_Semantics_consList (MAP rho (REVERSE (COUNT_LIST nP))) sigma`, `rho`,
            `MAP (CL_Semantics_interp L sigma) (Es psi)`] mp_tac CL_Model_spineFit_congr_below >>
          simp [CL_Model_consList_params_apply, CL_Semantics_idxValsAt_def, Abbr`sigma`]))
  >- (rpt strip_tac >>
      qpat_x_assum `!j. j < nF ==> ?u. _` (qspec_then `j` mp_tac) >> simp [] >>
      strip_tac >>
      `CL_Semantics_Sat L
         (REVERSE (TAKE j (DROP nP (ds psi))) ++ REVERSE (TAKE nP (ds psi)))
         (CL_Semantics_consList ass rho)` by (irule CL_Model_sat_of_spineFit >> simp []) >>
      qspecl_then [`ds psi`, `nP`, `nF`, `j`, `CL_Term_instInhabitedTerm`]
        mp_tac sumkit5_field_entry >> simp [] >> strip_tac >>
      qspecl_then [`ds psi`, `nP`, `nF`, `j`] mp_tac sumkit5_prefix_frame >>
      simp [] >> strip_tac >>
      qpat_x_assum `!r. CL_Semantics_Sat L (DROP _ (REVERSE (ds psi))) r ==> _`
        (qspec_then `CL_Semantics_consList ass rho` mp_tac) >>
      simp [] >> simp [CL_List_getD_def, CL_Option_getD_def])
QED
