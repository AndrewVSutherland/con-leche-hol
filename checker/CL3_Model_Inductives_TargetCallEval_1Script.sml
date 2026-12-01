Theory CL3_Model_Inductives_TargetCallEval_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Prelude CLT_Kernel_Expr CLT_Kernel_Name CL_Verify_Denote_1 CLT3_Kernel_Inductives_Positivity CLT_Kernel_ExprOps
  CLT_Kernel_Env CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_Verify_Shift CLT_Verify_Denote
  CLT_SetTheory_Derive_Pt CLT_Semantics_Interp CLT_SetTheory_Derive_Graphs CL_Verify_Subst_1
  CLT_Verify_Denote_Lemmas CL_Verify_Denote_Inst_1 CLT_Term_Subst CL_Model_Env_EnvModel_1
  CL_Verify_Denote_Lemmas_1 CL_Semantics_Interp_1 CL3_Kernel_Inductives_Positivity_1
  CL3_Model_Inductives_TargetCallTie_1 CL3_Model_Inductives_TargetNodeRb_1 CL3_Model_Inductives_TargetNodeTie_1
  CL3_Model_Inductives_TargetNodeTie_2 CL3_Model_Inductives_TargetNodeRead_1 CL3_Verify_SubstFvars_1
  CL3_Verify_SubstFvars_2 CL3_Verify_SubstFvars_3 CL3_Model_Inductives_TargetCallLand_1
  CL3_Model_Inductives_TargetCallLand_2 CL3_Model_Inductives_TargetCallLand_3
  CL3_Model_Inductives_TargetCallLand_4 CL3_Model_Inductives_TargetCallLand_5 CL3_Model_Reading_SubstFvars_1
  CL3_Semantics_NoBVar_1 CL3_Model_Inductives_TargetRecRead_1 CL3_Model_Inductives_TargetRecRead_2
  CL3_Model_Inductives_TargetRecRead_3 CL3_Semantics_SubstAV_1 CL3_Semantics_SubstAV_2
  CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3
  CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6
  CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9
  CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12
  CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14 CL3_Model_Inductives_NestPosMono_1
  CL3_Model_Inductives_NestPosMono_2 CL3_Model_Inductives_NestPosMono_3 CL3_Kernel_Inductives_FieldTele_1
  CL3_Kernel_Inductives_FieldTele_2 CL3_Kernel_Inductives_FieldTele_3 CL3_Model_Inductives_TargetCallWalk_1
  CL3_Model_Inductives_TargetCallWalk_2 CL3_Model_Inductives_TargetCallWalk_3 CL3_Model_IndPointKit_1
  CL3_Model_Inductives_ContFrame_1 CL3_Model_Inductives_ContFrame_2 CL3_Model_Inductives_ContFrame_3
  CL3_Model_Inductives_TargetOutRows_1 CL3_Model_Inductives_TargetOutRows_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Triviality targetCall_oEL_MEM:
  !i (xs:'a list) x. oEL i xs = SOME x ==> MEM x xs
Proof
  rpt gen_tac >> rw [oEL_THM] >> gvs [EL_MEM]
QED

(* Lean: ConLeche.Model.callSubst_reads  Model_Inductives_TargetCallEval.lean:45 *)
Theorem CL_Model_callSubst_reads:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(psi:CL_Name -> num) (ctx:CL_NestCtx) (prog:CL_NestHole list) (rP:num) (fvsF:CL_Expr list).
          ctx.nP <= rP ==>
          (!(l:num). l < LENGTH fvsF ==> (?(ty:CL_Expr). oEL l fvsF = SOME (CL_Expr_fvar (rP + l) ty))) ==>
          (!(x:CL_Expr). MEM x fvsF ==> CL_Expr_WScoped (rP + LENGTH fvsF) x) ==>
          CL_Model_NodeHolesRead m env ctx prog ==>
          (!(i:num).
             i <= LENGTH fvsF ==>
             (!(v:num).
                v < CL_NestCtx_hiAt ctx (LENGTH prog) + i ==>
                CL_Expr_WScoped (rP + LENGTH fvsF) (CL_Model_callSubst ctx prog fvsF v) /\
                CL_Expr_looseBVarsBounded 0 (CL_Model_callSubst ctx prog fvsF v) /\
                CL_Verify_denote m env psi (rP + LENGTH fvsF) (CL_Model_callSubst ctx prog fvsF v) =
                  SOME
                    (CL_Option_getD
                       (CL_Verify_denote m env psi (rP + LENGTH fvsF) (CL_Model_callSubst ctx prog fvsF v))
                       CL_Term_instInhabitedTerm)))))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  Cases_on `v < ctx.nP`
  >- (simp [CL_Model_callSubst_def, CL_Expr_WScoped_def,
            CL_Expr_looseBVarsBounded_def, CL_Verify_denote_fvar, CL_Option_getD_def] >>
      decide_tac) >>
  Cases_on `v < CL_NestCtx_hiAt ctx (LENGTH prog)`
  >- (`ctx.nP <= rP + LENGTH fvsF` by decide_tac >>
      `CL_Expr_WScoped (rP + LENGTH fvsF) (CL_Model_nodeImg ctx prog v) /\
       CL_Expr_looseBVarsBounded 0 (CL_Model_nodeImg ctx prog v) /\
       CL_Verify_denote m env psi (rP + LENGTH fvsF) (CL_Model_nodeImg ctx prog v) =
         SOME (CL_Model_nodeImgX L env m psi ctx prog (rP + LENGTH fvsF) v)` by
        (mp_tac (Q.SPEC `L` CL_Model_NodeHolesRead_hs) >>
         simp [] >> disch_then (qspecl_then [`env`, `m`] mp_tac) >>
         simp [] >> disch_then (qspecl_then [`ctx`, `prog`] mp_tac) >>
         simp [] >> disch_then (qspecl_then [`psi`, `rP + LENGTH fvsF`] mp_tac) >>
         simp [] >> disch_then (qspec_then `v` mp_tac) >> simp []) >>
      `CL_Model_callSubst ctx prog fvsF v = CL_Model_nodeImg ctx prog v` by
        simp [CL_Model_callSubst_def, CL_Model_nodeImg_def] >>
      simp [CL_Option_getD_def]) >>
  `v - CL_NestCtx_hiAt ctx (LENGTH prog) < LENGTH fvsF` by decide_tac >>
  qpat_x_assum `!l. l < LENGTH fvsF ==> _`
    (qspec_then `v - CL_NestCtx_hiAt ctx (LENGTH prog)` mp_tac) >>
  simp [] >> strip_tac >>
  simp [CL_Model_callSubst_def, CL_Option_getD_def, CL_Expr_looseBVarsBounded_def,
        CL_Verify_denote_fvar] >>
  first_x_assum irule >> metis_tac [targetCall_oEL_MEM]
QED

(* Lean: ConLeche.Model.fieldCall_core  Model_Inductives_TargetCallEval.lean:76 *)
Theorem CL_Model_fieldCall_core:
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
             ctx.nP <= rP ==>
             (!(l:num). l < LENGTH fvsF ==> (?(ty:CL_Expr). oEL l fvsF = SOME (CL_Expr_fvar (rP + l) ty))) ==>
             (!(x:CL_Expr). MEM x fvsF ==> CL_Expr_WScoped (rP + LENGTH fvsF) x) ==>
             CL_Model_NodeHolesRead m env ctx prog ==>
             i < LENGTH fvsF ==>
             (!(nda:CL_Term_Term).
                CL_Verify_denote m env psi (CL_NestCtx_hiAt ctx (LENGTH prog) + i)
                  (CL_Expr_mkPisOf teleW leafC) =
                  SOME nda ==>
                (!(xs:'V list) (fs:'V list) (rho:num -> 'V) (sigmaN:num -> 'V).
                   LENGTH xs = rP ==>
                   LENGTH fs = LENGTH fvsF ==>
                   (!(v:num).
                      v < ctx.nP ==>
                      sigmaN (CL_NestCtx_hiAt ctx (LENGTH prog) - 1 - v) =
                        CL_List_getD xs v (CL_SetTheory_pt L)) ==>
                   (!(q:num). sigmaN (q + CL_NestCtx_hiAt ctx (LENGTH prog)) = rho q) ==>
                   L.Mem (CL_List_getD fs i (CL_SetTheory_pt L))
                     (CL_Semantics_interp L (CL_Semantics_consList (TAKE i fs) sigmaN) nda) ==>
                   (!(bs:'V list).
                      CL_Semantics_SpineFit L (CL_Semantics_consList (xs ++ fs) rho)
                        (CL_Option_getD (CL_Model_teleDoms m env psi (rP + LENGTH fvsF) [] tele) [])
                        bs ==>
                      LENGTH bs = LENGTH tele /\
                      (?(ha:CL_Term_Term) (argsA:CL_Term_Term list).
                         CL_Verify_denote m env psi (CL_NestCtx_hiAt ctx (LENGTH prog) + i + LENGTH bs)
                           (CL_Expr_getAppFn w) =
                           SOME ha /\
                         CL_Verify_DenoteSpine m env psi (CL_NestCtx_hiAt ctx (LENGTH prog) + i + LENGTH bs)
                           (CL_Expr_getAppArgs w)
                           argsA /\
                         L.Mem (FOLDL (CL_SetTheory_app L) (CL_List_getD fs i (CL_SetTheory_pt L)) bs)
                           (FOLDL (CL_SetTheory_app L)
                              (CL_Semantics_interp L
                                 (CL_Semantics_consList bs (CL_Semantics_consList (TAKE i fs) sigmaN))
                                 ha)
                              (MAP
                                 (CL_Semantics_interp L
                                    (CL_Semantics_consList bs (CL_Semantics_consList (TAKE i fs) sigmaN)))
                                 argsA)) /\
                         (!(l:num) (xR:CL_Expr) (xW:CL_Expr) (xa:CL_Term_Term).
                            oEL l idxR = SOME xR ==>
                            oEL (off + l) (CL_Expr_getAppArgs w) = SOME xW ==>
                            oEL (off + l) argsA = SOME xa ==>
                            ~CL_Expr_nestOcc ctx.names ctx.nP (CL_NestCtx_hiAt ctx (LENGTH prog)) xW ==>
                            CL_Semantics_interp L
                              (CL_Semantics_consList bs (CL_Semantics_consList (xs ++ fs) rho))
                              (CL_Option_getD (CL_Verify_denote m env psi (rP + LENGTH fvsF + LENGTH bs) xR)
                                 CL_Term_instInhabitedTerm) =
                              CL_Semantics_interp L
                                (CL_Semantics_consList bs (CL_Semantics_consList (TAKE i fs) sigmaN))
                                xa))))))))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  `i <= LENGTH fvsF` by decide_tac >>
  `ctx.nP <= CL_NestCtx_hiAt ctx (LENGTH prog)` by
    simp [CL_NestCtx_hiAt_def] >>
  qabbrev_tac `x = \v. CL_Option_getD
    (CL_Verify_denote m env psi (rP + LENGTH fvsF) (CL_Model_callSubst ctx prog fvsF v))
    CL_Term_instInhabitedTerm` >>
  `!v. v < CL_NestCtx_hiAt ctx (LENGTH prog) + i ==>
       CL_Expr_WScoped (rP + LENGTH fvsF) (CL_Model_callSubst ctx prog fvsF v) /\
       CL_Expr_looseBVarsBounded 0 (CL_Model_callSubst ctx prog fvsF v) /\
       CL_Verify_denote m env psi (rP + LENGTH fvsF) (CL_Model_callSubst ctx prog fvsF v) =
         SOME (x v)` by
    (simp [Abbr`x`] >>
     mp_tac (Q.SPEC `L` CL_Model_callSubst_reads) >>
     asm_rewrite_tac [] >> disch_then (qspecl_then [`env`, `m`] mp_tac) >>
     asm_rewrite_tac [] >> disch_then (qspecl_then [`psi`, `ctx`, `prog`, `rP`, `fvsF`] mp_tac) >>
     asm_rewrite_tac [] >> disch_then (qspec_then `i` mp_tac) >> simp []) >>
  `!v. v < ctx.nP ==> x v = CL_Term_Term_bvar (rP + LENGTH fvsF - 1 - v)` by
    (rw [Abbr`x`, CL_Model_callSubst_def, CL_Verify_denote_fvar, CL_Option_getD_def]) >>
  `!l. l < i ==> x (CL_NestCtx_hiAt ctx (LENGTH prog) + l) =
                 CL_Term_Term_bvar (rP + LENGTH fvsF - 1 - (rP + l))` by
    (rpt strip_tac >>
     `~(CL_NestCtx_hiAt ctx (LENGTH prog) + l < ctx.nP)` by decide_tac >>
     `l < LENGTH fvsF` by decide_tac >>
     qpat_x_assum `!l. l < LENGTH fvsF ==> _`
       (qspec_then `l` mp_tac) >> simp [] >> strip_tac >>
     simp [Abbr`x`, CL_Model_callSubst_def, CL_Verify_denote_fvar, CL_Option_getD_def]) >>
  `CL_Semantics_AgreeOff
     (CL_Model_holeP (CL_NestCtx_hiAt ctx (LENGTH prog) + i) ctx.nP
        (CL_NestCtx_hiAt ctx (LENGTH prog)))
     (CL_Semantics_substE L
        (CL_Model_substTau (CL_NestCtx_hiAt ctx (LENGTH prog) + i) (rP + LENGTH fvsF) x) 0
        (CL_Semantics_consList (xs ++ fs) rho))
     (CL_Semantics_consList (TAKE i fs) sigmaN)` by
    (mp_tac (Q.SPEC `L` CL_Model_wStar_agree) >>
     asm_rewrite_tac [] >> disch_then (qspecl_then
       [`ctx.nP`, `CL_NestCtx_hiAt ctx (LENGTH prog)`, `i`, `rP`,
        `rP + LENGTH fvsF`, `x`, `xs`, `fs`] mp_tac) >>
     asm_rewrite_tac [] >> disch_then (qspecl_then [`rho`, `sigmaN`] mp_tac) >> simp []) >>
  mp_tac (Q.SPEC `L` CL_Model_callWalkSem) >>
  asm_rewrite_tac [] >> disch_then (qspecl_then [`env`, `m`] mp_tac) >>
  asm_rewrite_tac [] >> disch_then (qspecl_then
    [`psi`, `ctx`, `prog`, `i`, `rP`, `fvsF`, `teleW`, `tele`, `leafC`, `w`] mp_tac) >>
  asm_rewrite_tac [] >> disch_then (qspecl_then [`off`, `idxR`] mp_tac) >>
  asm_rewrite_tac [] >> disch_then (qspec_then `x` mp_tac) >>
  asm_rewrite_tac [] >> disch_then (qspec_then `nda` mp_tac) >>
  asm_rewrite_tac [] >> disch_then (qspecl_then
    [`CL_Semantics_consList (xs ++ fs) rho`, `CL_Semantics_consList (TAKE i fs) sigmaN`,
     `CL_List_getD fs i (CL_SetTheory_pt L)`] mp_tac) >>
  asm_rewrite_tac [] >> disch_then (qspec_then `bs` mp_tac) >> asm_rewrite_tac []
QED

(* Lean: ConLeche.Model.argsA_split  Model_Inductives_TargetCallEval.lean:139 *)
Theorem CL_Model_argsA_split:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(psi:CL_Name -> num) (D0:num) (D':num) (args:CL_Expr list) (argsA:CL_Term_Term list).
          CL_Verify_DenoteSpine m env psi D' args argsA ==>
          (!(n:num).
             n <= LENGTH args ==>
             (!(x:CL_Expr). MEM x (TAKE n args) ==> CL_Expr_WScoped D0 x) ==>
             (!(L1:'V list).
                D' = D0 + LENGTH L1 ==>
                (!(sigma:num -> 'V) (isR:'V list).
                   LENGTH isR = LENGTH args - n ==>
                   (!(l:num) (xa:CL_Term_Term).
                      oEL (n + l) argsA = SOME xa ==>
                      oEL l isR = SOME (CL_Semantics_interp L (CL_Semantics_consList L1 sigma) xa)) ==>
                   MAP (CL_Semantics_interp L (CL_Semantics_consList L1 sigma)) argsA =
                     MAP
                       (\(x:CL_Expr).
                          CL_Semantics_interp L sigma
                            (CL_Option_getD (CL_Verify_denote m env psi D0 x) CL_Term_instInhabitedTerm))
                       (TAKE n args) ++
                       isR)))))
Proof
  rpt strip_tac >>
  drule CL_Model_DenoteSpine_length_eq >> strip_tac >>
  `LENGTH (TAKE n args) = n` by simp [] >>
  irule LIST_EQ >> conj_tac
  >~ [`LENGTH (MAP _ _) = LENGTH (_ ++ _)`]
  >- (simp [] >> decide_tac) >>
  simp [] >> Q.X_GEN_TAC `q` >> disch_tac >>
  `q < LENGTH args` by decide_tac >>
  simp [EL_MAP, EL_APPEND] >> Cases_on `q < n` >> simp [EL_MAP, EL_TAKE]
  >- (`oEL q args = SOME (EL q args)` by simp [oEL_THM] >>
      drule CL_Model_denoteSpine_getElemQ' >>
      disch_then (qspecl_then [`q`, `EL q args`] mp_tac) >> simp [] >> strip_tac >>
      `EL q argsA = v` by fs [oEL_THM] >>
      `q < LENGTH (TAKE n args)` by simp [] >>
      `MEM (EL q args) (TAKE n args)` by metis_tac [EL_MEM, EL_TAKE] >>
      `CL_Expr_WScoped D0 (EL q args)` by metis_tac [] >>
      `!n psi k. CL_Term_Term_liftN 1 (m n psi) k = m n psi` by
        metis_tac [CL_Model_EnvModel_acval_closed] >>
      `D0 <= D'` by decide_tac >>
      mp_tac (Q.SPECL [`env`, `psi`, `m`] CL_Verify_denote_lift) >>
      asm_rewrite_tac [] >> disch_then (qspecl_then [`D0`, `EL q args`] mp_tac) >>
      asm_rewrite_tac [] >> disch_then (qspec_then `D'` mp_tac) >>
      Cases_on `CL_Verify_denote m env psi D0 (EL q args)` >>
      asm_rewrite_tac [ADD_SUB2, OPTION_MAP_DEF, SOME_11, NOT_SOME_NONE,
                       CL_Option_getD_def, option_case_def] >>
      strip_tac >> asm_simp_tac bool_ss [CL_Model_interp_liftN_consList]) >>
  `n + (q - n) = q` by decide_tac >>
  `oEL q argsA = SOME (EL q argsA)` by simp [oEL_THM] >>
  `q - n < LENGTH isR` by decide_tac >>
  qpat_x_assum `!l xa. oEL (n + l) argsA = SOME xa ==> _`
    (qspecl_then [`q - n`, `EL q argsA`] mp_tac) >>
  simp [oEL_THM]
QED

(* Lean: ConLeche.Model.headRead_fvar  Model_Inductives_TargetCallEval.lean:183 *)
Theorem CL_Model_headRead_fvar:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (psi:CL_Name -> num) (D0:num) (D':num) (v:num) (ty:CL_Expr) (ha:CL_Term_Term).
       CL_Verify_denote acval env psi D' (CL_Expr_fvar v ty) = SOME ha ==>
       v < D0 ==>
       (!(L1:'V list).
          D' = D0 + LENGTH L1 ==>
          (!(sigma:num -> 'V).
             CL_Semantics_interp L (CL_Semantics_consList L1 sigma) ha = sigma (D0 - 1 - v))))
Proof
  rpt strip_tac >> gvs [CL_Verify_denote_fvar, CL_Semantics_interp_bvar] >>
  `D0 + LENGTH L1 - (v + 1) = (D0 - (v + 1)) + LENGTH L1` by decide_tac >>
  asm_rewrite_tac [CL_Semantics_consList_apply_add]
QED
