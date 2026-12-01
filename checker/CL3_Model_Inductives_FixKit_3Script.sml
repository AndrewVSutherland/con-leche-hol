Theory CL3_Model_Inductives_FixKit_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT3_Kernel_ExprOps CLT_Kernel_Name CLT_Kernel_Env CLT_Kernel_CoreDefs CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_SetTheory_Core
  CL_Kernel_ExprOps_1 CLT_Model_Env_EnvModel CLT_Verify_Denote CL3_Kernel_Inductives_FieldTele_1
  CL3_Kernel_Inductives_FieldTele_2 CL3_Kernel_Inductives_FieldTele_3 CL3_Verify_Denote_ConstsBound_1
  CL3_Verify_Denote_ConstsBound_2 CL3_Model_Inductives_StructFrameKit_1 CL3_Model_Inductives_StructFrameKit_2
  CL3_Model_Inductives_StructFrameKit_3 CL3_Model_Inductives_StructFrameKit_4
  CL3_Model_Inductives_StructFrameKit_5 CL3_Model_Inductives_StructFrameKit_6
  CL3_Model_Inductives_StructFrameKit_7 CL3_Model_Inductives_StructFrameKit_8
  CL3_Model_Inductives_StructFrameKit_9 CL3_Model_Inductives_StructFrameKit_10 CL3_Model_Inductives_SumKit_1
  CL3_Model_Inductives_SumKit_2 CL3_Model_Inductives_SumKit_3 CL3_Model_Inductives_SumKit_4
  CL3_Model_Inductives_SumKit_5 CL3_Model_Inductives_SumKit_6 CL3_Model_Inductives_SumKit_7
  CL3_Model_Inductives_SumKit_8 CL3_Model_Inductives_SumKit_9 CL3_Model_Install_1 CL3_Model_Install_2
  CL3_Model_Install_3 CL3_Model_Install_4 CL3_Model_Install_5 CL3_Model_Install_6
  CL3_Model_Inductives_BlockData_1 CL3_Model_Inductives_BlockData_2 CL3_Verify_Denote_Install_1
  CL3_Verify_Denote_Install_2 CL3_Model_Inductives_FixKit_1 CL3_Model_Inductives_FixKit_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.fixCtorDataList  Model_Inductives_FixKit.lean:141 *)
Definition CL_Model_fixCtorDataList_def:
  (CL_Model_fixCtorDataList : (num -> (CL_Name -> num) -> CL_Term_Term list) -> (num -> (CL_Name -> num) -> CL_Term_Term list) -> (num -> CL_RecFieldKind list) -> (num -> (CL_Name -> num) -> CL_Term_Term list list) -> (num -> (CL_Name -> num) -> CL_Term_Term list list) -> (CL_Name -> num) -> (CL_ConstantVal # num) list -> num -> (CL_Name # (num # (CL_Term_Term list # (CL_Term_Term list # (num list # (CL_Term_Term list list # CL_Term_Term list list)))))) list)
    (dsF:num -> (CL_Name -> num) -> CL_Term_Term list)
    (esF:num -> (CL_Name -> num) -> CL_Term_Term list)
    (ksF:num -> CL_RecFieldKind list)
    (eissF:num -> (CL_Name -> num) -> CL_Term_Term list list)
    (tssF:num -> (CL_Name -> num) -> CL_Term_Term list list)
    (psi:CL_Name -> num)
    []
    _ =
    [] /\
  (CL_Model_fixCtorDataList : (num -> (CL_Name -> num) -> CL_Term_Term list) -> (num -> (CL_Name -> num) -> CL_Term_Term list) -> (num -> CL_RecFieldKind list) -> (num -> (CL_Name -> num) -> CL_Term_Term list list) -> (num -> (CL_Name -> num) -> CL_Term_Term list list) -> (CL_Name -> num) -> (CL_ConstantVal # num) list -> num -> (CL_Name # (num # (CL_Term_Term list # (CL_Term_Term list # (num list # (CL_Term_Term list list # CL_Term_Term list list)))))) list)
    (dsF:num -> (CL_Name -> num) -> CL_Term_Term list)
    (esF:num -> (CL_Name -> num) -> CL_Term_Term list)
    (ksF:num -> CL_RecFieldKind list)
    (eissF:num -> (CL_Name -> num) -> CL_Term_Term list list)
    (tssF:num -> (CL_Name -> num) -> CL_Term_Term list list)
    (psi:CL_Name -> num)
    ((c:CL_ConstantVal # num) :: (cs:(CL_ConstantVal # num) list))
    (j:num) =
    ((FST c).name, (SND c, (dsF j psi, (esF j psi, (CL_recIdxOf (ksF j), (eissF j psi, tssF j psi)))))) ::
      CL_Model_fixCtorDataList dsF esF ksF eissF tssF psi cs (j + 1)
End

(* Lean: ConLeche.Model.fixCtorDataList_length  Model_Inductives_FixKit.lean:154 *)
Theorem CL_Model_fixCtorDataList_length:
  !(dsF:num -> (CL_Name -> num) -> CL_Term_Term list) (esF:num -> (CL_Name -> num) -> CL_Term_Term list) (ksF:num -> CL_RecFieldKind list) (eissF:num -> (CL_Name -> num) -> CL_Term_Term list list) (tssF:num -> (CL_Name -> num) -> CL_Term_Term list list) (psi:CL_Name -> num) (cs:(CL_ConstantVal # num) list) (j:num).
    LENGTH (CL_Model_fixCtorDataList dsF esF ksF eissF tssF psi cs j) = LENGTH cs
Proof
  rpt gen_tac >> qid_spec_tac `j` >> Induct_on `cs` >>
  simp [CL_Model_fixCtorDataList_def]
QED

(* Lean: ConLeche.Model.fixCtorDataList_getElem?  Model_Inductives_FixKit.lean:165 *)
Theorem CL_Model_fixCtorDataList_getElemQ:
  !(dsF:num -> (CL_Name -> num) -> CL_Term_Term list) (esF:num -> (CL_Name -> num) -> CL_Term_Term list) (ksF:num -> CL_RecFieldKind list) (eissF:num -> (CL_Name -> num) -> CL_Term_Term list list) (tssF:num -> (CL_Name -> num) -> CL_Term_Term list list) (psi:CL_Name -> num) (cs:(CL_ConstantVal # num) list) (j:num) (i:num).
    oEL i (CL_Model_fixCtorDataList dsF esF ksF eissF tssF psi cs j) =
      OPTION_MAP
        (\(c:CL_ConstantVal # num).
           ((FST c).name,
            (SND c,
             (dsF (j + i) psi,
              (esF (j + i) psi, (CL_recIdxOf (ksF (j + i)), (eissF (j + i) psi, tssF (j + i) psi)))))))
        (oEL i cs)
Proof
  rpt gen_tac >> qid_spec_tac `i` >> qid_spec_tac `j` >> Induct_on `cs`
  >- simp [CL_Model_fixCtorDataList_def, oEL_def] >>
  rpt gen_tac >> Cases_on `i` >>
  simp [CL_Model_fixCtorDataList_def, oEL_def, numLib.DECIDE ``!j i:num. j + 1 + i = j + SUC i``]
QED

(* Lean: ConLeche.Model.openPisAtFvars_constsBound  Model_Inductives_FixKit.lean:194 *)
Theorem CL_Model_openPisAtFvars_constsBound:
  !(env0:CL_Env) (n:num) (e:CL_Expr) (d:num) (fvs:CL_Expr list) (oo:CL_Expr).
    CL_Verify_ConstsBound env0 e ==>
    CL_openPisAtFvars n e d = SOME (fvs, oo) ==>
    (!(x:CL_Expr). MEM x fvs ==> CL_Verify_ConstsBound env0 x) /\ CL_Verify_ConstsBound env0 oo
Proof
  gen_tac >> Induct_on `n`
  >- simp [CL_openPisAtFvars_def] >>
  rpt gen_tac >> Cases_on `e` >>
  simp [CL_openPisAtFvars_def, CL_Verify_constsBound_forallE] >>
  rpt strip_tac >> gvs [AllCaseEqs()] >>
  `CL_Verify_ConstsBound env0 (CL_Expr_fvar d C)` by
    simp [CL_Verify_constsBound_fvar] >>
  `CL_Verify_ConstsBound env0 (CL_Expr_instantiate1 C0 (CL_Expr_fvar d C) 0)` by
    metis_tac [CL_Verify_ConstsBound_instantiate1] >>
  metis_tac []
QED

(* Lean: ConLeche.Model.BlockCtorDataI.cross  Model_Inductives_FixKit.lean:235 *)
Theorem CL_Model_BlockCtorDataI_cross:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(TT:CL_Name) (lps:CL_Name list) (cvC:CL_ConstantVal) (nP:num) (nF:num) (nIdx:num) (resSort:CL_Level) (isProp:bool) (large:bool) (idxArgs:CL_Expr list) (ds:(CL_Name -> num) -> CL_Term_Term list) (Es:(CL_Name -> num) -> CL_Term_Term list) (srcs:num option list) (fvsP:CL_Expr list) (xFvs:CL_Expr list) (xrest:CL_Expr).
          CL_Model_BlockCtorDataI L env m TT lps cvC nP nF nIdx resSort isProp large idxArgs ds Es srcs fvsP
            xFvs
            xrest ==>
          (!(c0:CL_ConstantInfo) (A:(CL_Name -> num) -> CL_Term_Term).
             CL_Env_findQ env (CL_ConstantInfo_name c0) = NONE ==>
             TT <> CL_ConstantInfo_name c0 ==>
             CL_Verify_ConstsBound env cvC.type ==>
             (!(e:CL_Expr). MEM e idxArgs ==> CL_Verify_ConstsBound env e) ==>
             (!(m2:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
                CL_Model_EnvModel L <| consts := (c0 :: env.consts) ; tables := env.tables |> m2 ==>
                m2 = CL_Verify_acvalWith m (CL_ConstantInfo_name c0) A ==>
                CL_Model_BlockCtorDataI L <| consts := (c0 :: env.consts) ; tables := env.tables |> m2 TT
                  lps
                  cvC
                  nP
                  nF
                  nIdx
                  resSort
                  isProp
                  large
                  idxArgs
                  ds
                  Es
                  srcs
                  fvsP
                  xFvs
                  xrest))))
Proof
  rpt strip_tac >>
  qpat_x_assum `CL_Model_BlockCtorDataI L env m TT lps cvC nP nF nIdx resSort isProp large idxArgs ds Es srcs fvsP xFvs xrest`
    (strip_assume_tac o REWRITE_RULE [CL_Model_BlockCtorDataI_def]) >>
  qpat_x_assum `idxArgs = _` (fn idxEq =>
  qpat_x_assum `xrest = _` (fn resShape =>
  `CL_openPisAtFvars (nP + nF) cvC.type 0 = SOME (fvsP ++ xFvs, xrest)` by
    (qspecl_then [`nP`, `nF`, `cvC.type`, `0`, `fvsP`, `xFvs`, `crest`, `xrest`]
       mp_tac CL_Model_openPisAtFvars_add >> simp []) >>
  `!x. MEM x (fvsP ++ xFvs) ==> CL_Verify_ConstsBound env x` by
    (qspecl_then [`env`, `nP + nF`, `cvC.type`, `0`, `fvsP ++ xFvs`, `xrest`] mp_tac
       CL_Model_openPisAtFvars_constsBound >> simp [] >> strip_tac >> first_assum ACCEPT_TAC) >>
  PURE_REWRITE_TAC [CL_Model_BlockCtorDataI_def] >> rpt conj_tac >>
  TRY (FIRST [ACCEPT_TAC idxEq, ACCEPT_TAC resShape, first_assum ACCEPT_TAC])
  >- (qspecl_then [`L`] mp_tac CL_Model_CtorDataI_cross >>
      impl_tac >- first_assum ACCEPT_TAC >>
      disch_then (qspecl_then [`env`, `m`] mp_tac) >>
      impl_tac >- first_assum ACCEPT_TAC >>
      disch_then (qspecl_then
        [`TT`, `lps`, `cvC`, `nP`, `nF`, `nIdx`, `resSort`, `isProp`, `large`,
         `idxArgs`, `ds`, `Es`, `srcs`] mp_tac) >>
      impl_tac >- first_assum ACCEPT_TAC >>
      disch_then (qspecl_then [`c0`, `A`] mp_tac) >>
      rpt (impl_tac >- first_assum ACCEPT_TAC) >>
      disch_then (qspec_then `m2` mp_tac) >> simp [])
  >- (qexists_tac `crest` >> simp []) >>
  rpt strip_tac >>
  `CL_Verify_ConstsBound env (CL_Expr_fvarTypeD x)` by
    (`MEM x (fvsP ++ xFvs)` by
       (simp [MEM_APPEND] >> disj2_tac >>
        qpat_x_assum `oEL i xFvs = SOME x` mp_tac >>
        simp [oEL_EQ_EL] >> rw [] >> irule EL_MEM >> simp []) >>
     `CL_Verify_ConstsBound env x` by
       (qpat_x_assum `!x. MEM x (fvsP ++ xFvs) ==> CL_Verify_ConstsBound env x`
          (qspec_then `x` mp_tac) >> simp []) >>
     qpat_x_assum `!k x. oEL k xFvs = SOME x ==> ?ty. x = CL_Expr_fvar (nP + k) ty`
       (qspecl_then [`i`, `x`] (fn th =>
          qpat_assum `oEL i xFvs = SOME x` (STRIP_ASSUME_TAC o MP th))) >>
     qpat_x_assum `x = CL_Expr_fvar _ _` SUBST_ALL_TAC >>
     RULE_ASSUM_TAC (PURE_REWRITE_RULE [CL_Verify_constsBound_fvar]) >>
     PURE_REWRITE_TAC [CL_Kernel_ExprOps_1Theory.CL_Expr_fvarTypeD_def,
                       CLT3_Kernel_ExprOpsTheory.CL_Expr_fvarTypeD_def] >>
     first_assum ACCEPT_TAC) >>
  qspecl_then [`env`, `m`, `c0`, `A`] mp_tac CL_Model_denote_cons_mono >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`CL_Expr_fvarTypeD x`, `psi`, `nP + i`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspec_then `CL_List_getD (ds psi) (nP + i) CL_Term_instInhabitedTerm` mp_tac) >>
  (impl_tac >-
     (qpat_x_assum `!psi i x. oEL i xFvs = SOME x ==> _`
        (qspecl_then [`psi`, `i`, `x`] mp_tac) >> simp [])) >>
  asm_rewrite_tac []))
QED
