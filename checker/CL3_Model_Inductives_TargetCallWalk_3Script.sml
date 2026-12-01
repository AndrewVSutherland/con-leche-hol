Theory CL3_Model_Inductives_TargetCallWalk_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CL_Kernel_ExprOps_1 CLT_Kernel_Expr CLT_Kernel_Name CLT_Semantics_Interp CLT_SetTheory_Derive_Graphs
  CLT3_Kernel_Inductives_Positivity CLT_Kernel_ExprOps CL_Verify_Denote_ErasedEq_1 CLT_Semantics_Tower_TowerKit
  CL_Verify_InferLemmas_1 CLT_Kernel_Env CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_Verify_Shift
  CL_Verify_Denote_Lemmas_1 CL_Verify_Subst_1 CLT_Verify_Denote_Lemmas CLT_Verify_Denote
  CL3_Model_Inductives_TargetCallRead_1 CL3_Model_Inductives_TargetNodeRead_1 CL3_Verify_SubstFvars_1
  CL3_Verify_SubstFvars_2 CL3_Verify_SubstFvars_3 CL3_Model_IndPointKit_1 CL3_Model_Inductives_StructEntryKit_1
  CL3_Model_Inductives_StructEntryKit_2 CL3_Model_Inductives_StructEntryKit_3
  CL3_Model_Inductives_StructEntryKit_4 CL3_Model_Inductives_StructEntryKit_5
  CL3_Model_Inductives_StructEntryKit_6 CL3_Model_Inductives_StructEntryKit_7
  CL3_Model_Inductives_StructEntryKit_8 CL3_Model_Inductives_StructEntryKit_9 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Kernel_Inductives_Positivity_1 CL3_Model_Reading_SubstFvars_1 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_Semantics_NoBVar_1 CL3_Model_Inductives_TargetRecRead_1
  CL3_Model_Inductives_TargetRecRead_2 CL3_Model_Inductives_TargetRecRead_3 CL3_Semantics_SubstAV_1
  CL3_Semantics_SubstAV_2 CL3_Model_Inductives_TargetCallTie_1 CL3_Model_Inductives_NestPosMono_1
  CL3_Model_Inductives_NestPosMono_2 CL3_Model_Inductives_NestPosMono_3 CL3_Kernel_Inductives_FieldTele_1
  CL3_Kernel_Inductives_FieldTele_2 CL3_Kernel_Inductives_FieldTele_3 CL3_Model_Inductives_TargetCallWalk_1
  CL3_Model_Inductives_TargetCallWalk_2 CL3_Semantics_Interp_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.callWalkSem  Model_Inductives_TargetCallWalk.lean:482 *)
Theorem CL_Model_callWalkSem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(psi:CL_Name -> num) (ctx:CL_NestCtx) (prog:CL_NestHole list) (i:num) (rP:num) (fvsF:CL_Expr list) (teleW:CL_Expr list) (tele:CL_Expr list) (leafC:CL_Expr) (w:CL_Expr).
          LENGTH tele = LENGTH teleW ==>
          (!(l:num) (p:CL_Expr) (p':CL_Expr).
             oEL l tele = SOME p ==>
             oEL l teleW = SOME p' ==>
             CL_Expr_ErasedEq p
               (CL_Expr_substFvars (CL_NestCtx_hiAt ctx (LENGTH prog) + i) (rP + LENGTH fvsF)
                  (CL_Model_callSubst ctx prog fvsF)
                  p')) ==>
          (!(p:CL_Expr).
             MEM p teleW ==>
             ~CL_Expr_nestOcc ctx.names ctx.nP (CL_NestCtx_hiAt ctx (LENGTH prog)) p /\
             CL_Expr_fvarsBelow (CL_NestCtx_hiAt ctx (LENGTH prog) + i) p) ==>
          (!(os:CL_Expr list).
             CL_Model_LocList (CL_NestCtx_hiAt ctx (LENGTH prog) + i) (LENGTH teleW) os ==>
             CL_Expr_ErasedEq (CL_Expr_instantiateList leafC os 0) w) ==>
          CL_Expr_fvarsBelow (CL_NestCtx_hiAt ctx (LENGTH prog) + i + LENGTH teleW) w ==>
          (!(off:num) (idxR:CL_Expr list).
             (!(l:num) (xR:CL_Expr) (xW:CL_Expr).
                oEL l idxR = SOME xR ==>
                oEL (off + l) (CL_Expr_getAppArgs w) = SOME xW ==>
                CL_Expr_ErasedEq xR
                  (CL_Expr_substFvars (CL_NestCtx_hiAt ctx (LENGTH prog) + i) (rP + LENGTH fvsF)
                     (CL_Model_callSubst ctx prog fvsF)
                     xW)) ==>
             (!(x:num -> CL_Term_Term).
                (!(v:num).
                   v < CL_NestCtx_hiAt ctx (LENGTH prog) + i ==>
                   CL_Expr_WScoped (rP + LENGTH fvsF) (CL_Model_callSubst ctx prog fvsF v) /\
                   CL_Expr_looseBVarsBounded 0 (CL_Model_callSubst ctx prog fvsF v) /\
                   CL_Verify_denote m env psi (rP + LENGTH fvsF) (CL_Model_callSubst ctx prog fvsF v) =
                     SOME (x v)) ==>
                (!(nda:CL_Term_Term).
                   CL_Verify_denote m env psi (CL_NestCtx_hiAt ctx (LENGTH prog) + i)
                     (CL_Expr_mkPisOf teleW leafC) =
                     SOME nda ==>
                   (!(sigmaR:num -> 'V) (sigmaW:num -> 'V) (f:'V).
                      L.Mem f (CL_Semantics_interp L sigmaW nda) ==>
                      CL_Semantics_AgreeOff
                        (CL_Model_holeP (CL_NestCtx_hiAt ctx (LENGTH prog) + i) ctx.nP
                           (CL_NestCtx_hiAt ctx (LENGTH prog)))
                        (CL_Semantics_substE L
                           (CL_Model_substTau (CL_NestCtx_hiAt ctx (LENGTH prog) + i) (rP + LENGTH fvsF) x)
                           0
                           sigmaR)
                        sigmaW ==>
                      (!(bs:'V list).
                         CL_Semantics_SpineFit L sigmaR
                           (CL_Option_getD (CL_Model_teleDoms m env psi (rP + LENGTH fvsF) [] tele) [])
                           bs ==>
                         LENGTH bs = LENGTH tele /\
                         (?(ha:CL_Term_Term) (argsA:CL_Term_Term list).
                            CL_Verify_denote m env psi (CL_NestCtx_hiAt ctx (LENGTH prog) + i + LENGTH bs)
                              (CL_Expr_getAppFn w) =
                              SOME ha /\
                            CL_Verify_DenoteSpine m env psi
                              (CL_NestCtx_hiAt ctx (LENGTH prog) + i + LENGTH bs)
                              (CL_Expr_getAppArgs w)
                              argsA /\
                            L.Mem (FOLDL (CL_SetTheory_app L) f bs)
                              (FOLDL (CL_SetTheory_app L)
                                 (CL_Semantics_interp L (CL_Semantics_consList bs sigmaW) ha)
                                 (MAP (CL_Semantics_interp L (CL_Semantics_consList bs sigmaW)) argsA)) /\
                            (!(l:num) (xR:CL_Expr) (xW:CL_Expr) (xa:CL_Term_Term).
                               oEL l idxR = SOME xR ==>
                               oEL (off + l) (CL_Expr_getAppArgs w) = SOME xW ==>
                               oEL (off + l) argsA = SOME xa ==>
                               ~CL_Expr_nestOcc ctx.names ctx.nP (CL_NestCtx_hiAt ctx (LENGTH prog)) xW ==>
                               CL_Semantics_interp L (CL_Semantics_consList bs sigmaR)
                                 (CL_Option_getD
                                    (CL_Verify_denote m env psi (rP + LENGTH fvsF + LENGTH bs) xR)
                                    CL_Term_instInhabitedTerm) =
                                 CL_Semantics_interp L (CL_Semantics_consList bs sigmaW) xa)))))))))
Proof
  let
    fun useL th = MATCH_MP th (ASSUME ``CL_SetTheory (L:'V CL_SetTheory_ops)``)
    fun useM th = MATCH_MP (Q.SPECL [`env`, `psi`, `m`] (useL th))
      (ASSUME ``CL_Model_EnvModel (L:'V CL_SetTheory_ops) env m``)
  in
    rpt (gen_tac ORELSE disch_tac) >>
    qabbrev_tac `b = CL_NestCtx_hiAt ctx (LENGTH prog) + i` >>
    qabbrev_tac `B = rP + LENGTH fvsF` >>
    qabbrev_tac `ss = CL_Model_callSubst ctx prog fvsF` >>
    qabbrev_tac `tau = CL_Model_substTau b B x` >>
    `?dsW Xr os. nda = CL_Semantics_mkPisAV dsW Xr /\
        CL_Model_teleDoms m env psi b [] teleW = SOME dsW /\
        CL_Model_LocList b (LENGTH teleW) os /\
        CL_Verify_denote m env psi (b + LENGTH teleW)
          (CL_Expr_instantiateList leafC os 0) = SOME Xr`
      by (mp_tac (Q.SPECL [`m`, `env`, `psi`, `b`, `teleW`, `leafC`, `0`, `[]`, `nda`]
              CL_Model_denote_mkPisOf) >>
          simp [CL_Model_LocList_nil, CL_Expr_instantiateList_nil]) >>
    `CL_Verify_denote m env psi (b + LENGTH teleW) w = SOME Xr`
      by (qpat_x_assum `!os. CL_Model_LocList _ _ os ==> _`
            (qspec_then `os` mp_tac) >> simp [] >> strip_tac >>
          qpat_assum `CL_Expr_ErasedEq _ w` (fn h =>
            SUBST1_TAC (SYM (Q.SPEC `b + LENGTH (teleW:CL_Expr list)` (MATCH_MP
              (Q.SPECL [`m`, `env`, `psi`, `CL_Expr_instantiateList leafC os 0`, `w`]
                CL_Verify_denote_erasedEq) h)))) >> first_assum ACCEPT_TAC) >>
    `CL_Model_teleDoms m env psi B [] tele = SOME (CL_Model_substAt tau 0 dsW)`
      by (mp_tac (Q.SPECL [`b`, `B`, `ss`, `x`] (useM CL_Model_teleDoms_substFvars)) >>
          impl_tac >- first_assum ACCEPT_TAC >>
          disch_then (qspecl_then [`tele`, `teleW`, `0`, `[]`, `[]`] mp_tac) >>
          simp [CL_Model_LocList_nil] >>
          impl_tac >- metis_tac [] >> fs [Abbr `tau`]) >>
    `CL_Semantics_SpineFit L (CL_Semantics_substE L tau 0 sigmaR) dsW bs`
      by (qpat_x_assum `CL_Semantics_SpineFit L sigmaR _ bs` mp_tac >>
          simp [CL_Option_getD_def, useL CL_Model_spineFit_substAt]) >>
    `CL_Semantics_SpineFit L sigmaW dsW bs`
      by (mp_tac (Q.SPECL [`(ctx:CL_NestCtx).names`, `(ctx:CL_NestCtx).nP`, `CL_NestCtx_hiAt ctx (LENGTH (prog:CL_NestHole list))`, `b`]
              (useM CL_Model_spineFit_teleDoms_holeFree)) >>
          impl_tac >- (simp [Abbr `b`]) >>
          disch_then (qspecl_then [`teleW`, `0`, `[]`, `dsW`] mp_tac) >>
          PURE_REWRITE_TAC [CL_Model_LocList_nil, ADD_CLAUSES, IMP_CLAUSES] >>
          impl_tac >- first_assum ACCEPT_TAC >>
          impl_tac >- first_assum ACCEPT_TAC >>
          disch_then (qspecl_then [`CL_Semantics_substE (L:'V CL_SetTheory_ops) tau 0 sigmaR`, `sigmaW`] mp_tac) >>
          simp [] >> disch_then (qspec_then `bs` mp_tac) >> simp []) >>
    `LENGTH bs = LENGTH teleW`
      by (mp_tac (Q.SPECL [`dsW`, `sigmaW`, `bs`] (useL CL_Semantics_SpineFit_length_eq)) >>
          mp_tac (Q.SPECL [`m`, `env`, `psi`, `b`, `[]`, `teleW`, `dsW`] CL_Model_teleDoms_length) >> simp []) >>
    conj_tac >- metis_tac [] >>
    `?ha argsA. CL_Verify_denote m env psi (b + LENGTH bs) (CL_Expr_getAppFn w) = SOME ha /\
         CL_Verify_DenoteSpine m env psi (b + LENGTH bs) (CL_Expr_getAppArgs w) argsA /\
         Xr = CL_Term_Term_mkAppN ha argsA`
      by (irule CL_Verify_denote_mkAppN_inv >> simp [CL_Expr_mkAppN_getApp]) >>
    qexistsl_tac [`ha`, `argsA`] >>
    rpt (conj_tac)
    >- first_assum ACCEPT_TAC
    >- first_assum ACCEPT_TAC
    >- (mp_tac (Q.SPECL [`Xr`, `dsW`, `sigmaW`, `bs`, `f`] (useL CL_Model_foldl_app_mem_mkPisAV)) >>
        simp [] >>
        fs [useL CL_Semantics_interp_mkAppN_foldl]) >>
    rpt (gen_tac ORELSE disch_tac) >>
    `CL_Verify_denote m env psi (b + LENGTH bs) xW = SOME xa`
      by (mp_tac (Q.SPECL [`env`, `psi`, `m`, `b + LENGTH (bs:'V list)`, `CL_Expr_getAppArgs w`, `argsA`]
              CL_Model_denoteSpine_getElemQ') >> simp [] >>
          disch_then (qspecl_then [`off + l`, `xW`] mp_tac) >> simp []) >>
    `CL_Expr_fvarsBelow (b + LENGTH bs) xW`
      by (irule CL_Model_fvarsBelow_mkAppN_args >>
          qexistsl_tac [`CL_Expr_getAppArgs w`, `CL_Expr_getAppFn w`] >>
          simp [CL_Expr_mkAppN_getApp] >>
          qpat_x_assum `oEL (off + l) (CL_Expr_getAppArgs w) = SOME xW` mp_tac >>
          simp [oEL_THM] >> rw [] >> metis_tac [EL_MEM]) >>
    `CL_Expr_ErasedEq xR (CL_Expr_substFvars b B ss xW)` by metis_tac [] >>
    `CL_Verify_denote m env psi (B + LENGTH bs) xR =
       SOME (CL_Term_Term_substAV tau xa (LENGTH bs))`
      by (qpat_assum `CL_Expr_ErasedEq xR _` (fn h =>
            SUBST1_TAC (Q.SPEC `B + LENGTH (bs:'V list)` (MATCH_MP
              (Q.SPECL [`m`, `env`, `psi`, `xR`, `CL_Expr_substFvars b B ss xW`]
                CL_Verify_denote_erasedEq) h))) >>
          mp_tac (Q.SPECL [`b`, `B`, `ss`, `x`] (useM CL_Model_denote_substFvars)) >>
          impl_tac >- first_assum ACCEPT_TAC >>
          disch_then (qspecl_then [`xW`, `LENGTH (bs:'V list)`] mp_tac) >>
          simp [Abbr `tau`]) >>
    qpat_assum `CL_Verify_denote _ _ _ _ xR = SOME _` SUBST1_TAC >>
    SIMP_TAC (srw_ss()) [CL_Option_getD_def] >>
    CHANGED_TAC (SUBST1_TAC (Q.SPECL [`tau`, `xa`, `LENGTH (bs:'V list)`,
      `CL_Semantics_consList (bs:'V list) sigmaR`] (useL CL_Semantics_interp_substAV))) >>
    `CL_Semantics_substE L tau (LENGTH bs) (CL_Semantics_consList bs sigmaR) =
       CL_Semantics_consList bs (CL_Semantics_substE L tau 0 sigmaR)`
      by (mp_tac (Q.SPECL [`tau`, `bs`, `0`, `sigmaR`] (useL CL_Semantics_substE_consList)) >> simp []) >>
    qpat_assum `CL_Semantics_substE L tau (LENGTH bs) _ = _` SUBST1_TAC >>
    `CL_NestCtx_hiAt ctx (LENGTH prog) <= b + LENGTH bs`
      by (simp [Abbr `b`] >> decide_tac) >>
    `CL_Semantics_AgreeOff
        (CL_Model_holeP (b + LENGTH bs) ctx.nP (CL_NestCtx_hiAt ctx (LENGTH prog)))
        (CL_Semantics_consList bs (CL_Semantics_substE L tau 0 sigmaR))
        (CL_Semantics_consList bs sigmaW)`
      by (irule CL_Model_agreeOff_holeP_consList >> first_assum ACCEPT_TAC) >>
    mp_tac (Q.SPECL [`(ctx:CL_NestCtx).names`, `(ctx:CL_NestCtx).nP`,
      `CL_NestCtx_hiAt ctx (LENGTH (prog:CL_NestHole list))`, `b + LENGTH (bs:'V list)`, `xW`, `xa`]
      (useM CL_Model_interp_holeFree)) >>
    ntac 4 (impl_tac >- first_assum ACCEPT_TAC) >>
    disch_then (qspecl_then [`CL_Semantics_consList (bs:'V list) (CL_Semantics_substE L tau 0 sigmaR)`,
      `CL_Semantics_consList (bs:'V list) sigmaW`] mp_tac) >> simp []
  end
QED
