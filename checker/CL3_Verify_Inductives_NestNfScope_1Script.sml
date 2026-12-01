Theory CL3_Verify_Inductives_NestNfScope_1
Ancestors
  CLT_Prelude list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Kernel_Name CLT3_Kernel_Inductives_Positivity CLT_Kernel_ExprOps CLT_Kernel_Expr CLT3_Kernel_Error
  CL_Verify_Shift_1 CLT_Verify_Shift CL_Verify_InstLevels_1 CLT_Kernel_Level CLT3_Kernel_CheckerBase
  CL3_Verify_Inductives_ClassGenScope_1 CL3_Verify_Inductives_ClassGenScope_2
  CL3_Verify_Inductives_ClassGenScope_3 CL3_Verify_Inductives_ClassGenScope_4 CL3_Verify_Inductives_NestScope_1
  CL3_Verify_Inductives_NestScope_2 CL3_Verify_Inductives_NestContInv_1 CL3_Verify_Inductives_NestContInv_2
  CL3_Kernel_Inductives_Positivity_1 CL3_Verify_Inductives_PosDerivInv_1 CL3_Verify_Inductives_PosDerivInv_2
  CL3_Verify_Inductives_PosDerivInv_3 CL3_Verify_Inductives_PosDerivInv_4 CL3_Verify_Inductives_PosDerivInv_5
  CL3_Verify_Inductives_PosDerivInv_6 CL3_Verify_Inductives_PosDerivInv_7 CL3_Verify_Inductives_PosDerivInv_8
  CL3_Verify_Inductives_DirectInv_1 CL3_Verify_Inductives_DirectInv_2 CL3_Verify_Inductives_DirectInv_3
  CL3_Verify_Inductives_HoleImg_1 CL3_Verify_Inductives_ReplaceApps_1 CL3_Verify_Inductives_ReplaceApps_2
  CL3_Verify_Inductives_ReplaceApps_3 CL3_Verify_Inductives_ReplaceApps_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.NestCtxB  Verify_Inductives_NestNfScope.lean:44 *)
Definition CL_NestCtxB_def:
  (CL_NestCtxB : CL_NestCtx -> bool) (ctx:CL_NestCtx) <=>
    !(n:CL_Name) (ci:CL_ConstantInfo).
      ctx.findQ n = SOME ci ==> CL_Expr_looseBVarsBounded 0 (CL_ConstantInfo_toConstantVal ci).type
End

(* Lean: ConLeche.NfStScoped  Verify_Inductives_NestNfScope.lean:49 *)
Definition CL_NfStScoped_def:
  (CL_NfStScoped : num -> CL_NestState -> bool) (nP:num) (st:CL_NestState) <=>
    !(e:CL_NestCtorNf). MEM e st.ctorNfs ==> CL_ScB nP e.ty
End

(* Lean: ConLeche.nfStScoped_empty  Verify_Inductives_NestNfScope.lean:54 *)
Theorem CL_nfStScoped_empty:
  !(nP:num). CL_NfStScoped nP <| keys := [] ; active := [] ; ctorNfs := [] |>
Proof
  simp [CL_NfStScoped_def]
QED

(* Lean: ConLeche.ProgScB  Verify_Inductives_NestNfScope.lean:57 *)
Definition CL_ProgScB_def:
  ((CL_ProgScB : CL_NestCtx -> CL_NestHole list -> bool) (ctx:CL_NestCtx) [] <=> T) /\
  ((CL_ProgScB : CL_NestCtx -> CL_NestHole list -> bool) (ctx:CL_NestCtx)
     ((h:CL_NestHole) :: (prog:CL_NestHole list)) <=>
     (!(x:CL_Expr). MEM x h.key.ds ==> CL_ScB (CL_NestCtx_hiAt ctx (LENGTH prog)) x) /\ CL_ProgScB ctx prog)
End

(* Lean: ConLeche.RecNf  Verify_Inductives_NestNfScope.lean:63 *)
Definition CL_RecNf_def:
  (CL_RecNf : CL_NestCtx -> (CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> (CL_CheckError, CL_NestFieldKind # (CL_Expr # CL_NestState)) CL_Except) -> bool)
    (ctx:CL_NestCtx)
    (rec:CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> (CL_CheckError, CL_NestFieldKind # (CL_Expr # CL_NestState)) CL_Except) <=>
    !(prog:CL_NestHole list) (dep:num) (kb:num) (e:CL_Expr) (st:CL_NestState) (k:CL_NestFieldKind) (nff:CL_Expr) (st':CL_NestState).
      rec prog dep kb e st = CL_Except_ok (k, (nff, st')) ==>
      CL_ScB dep e ==>
      CL_ProgScB ctx prog ==>
      CL_NfStScoped ctx.nP st ==>
      CL_NfStScoped ctx.nP st' /\ CL_ScB dep nff
End

(* Lean: ConLeche.ProgScB.push  Verify_Inductives_NestNfScope.lean:74 *)
Theorem CL_ProgScB_push:
  !(ctx:CL_NestCtx) (prog:CL_NestHole list).
    CL_ProgScB ctx prog ==>
    (!(ds:CL_Expr list).
       (!(x:CL_Expr). MEM x ds ==> CL_ScB (CL_NestCtx_hiAt ctx (LENGTH prog)) x) ==>
       (!(l:CL_NestHole list). (!(h:CL_NestHole). MEM h l ==> h.key.ds = ds) ==> CL_ProgScB ctx (l ++ prog)))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  Induct_on `l` >> simp [CL_ProgScB_def] >> rw [] >>
  irule CL_ScB_mono >> qexists_tac `CL_NestCtx_hiAt ctx (LENGTH prog)` >>
  simp [CL_NestCtx_hiAt_def]
QED

Theorem nestNf_WScoped_noFvar:
  !e. ~CL_Expr_hasFvar e ==> !d. CL_Expr_WScoped d e
Proof
  Induct >> simp [CL_Expr_WScoped_def, CL_Expr_hasFvar_def] >> metis_tac []
QED

(* Lean: ConLeche.ScB.of_closed  Verify_Inductives_NestNfScope.lean:87 *)
Theorem CL_ScB_of_closed:
  !(e:CL_Expr). ~CL_Expr_hasFvar e ==> CL_Expr_looseBVarsBounded 0 e ==> (!(d:num). CL_ScB d e)
Proof
  simp [CL_ScB_def, nestNf_WScoped_noFvar]
QED

Theorem nestNf_lookup_scb:
  !ctx n ci d. CL_NestCtxOk ctx /\ CL_NestCtxB ctx /\ ctx.findQ n = SOME ci ==>
    CL_ScB d (CL_ConstantInfo_toConstantVal ci).type
Proof
  rw [CL_NestCtxOk_def, CL_NestCtxB_def] >> irule CL_ScB_of_closed >> metis_tac []
QED

(* Lean: ConLeche.nestContainer_scb  Verify_Inductives_NestNfScope.lean:95 *)
Theorem CL_nestContainer_scb:
  !(ctx:CL_NestCtx).
    CL_NestCtxOk ctx ==>
    CL_NestCtxB ctx ==>
    (!(CC:CL_Name) (q:num # (CL_ConstantVal # num) list).
       CL_nestContainer ctx CC = SOME q ==>
       (!(x:CL_ConstantVal # num). MEM x (SND q) ==> CL_ScB 0 (FST x).type))
Proof
  rpt gen_tac >> strip_tac >> strip_tac >> rpt gen_tac >> PairCases_on `q` >>
  strip_tac >> gen_tac >> strip_tac >> fs [] >>
  `?n nPc TT. ctx.findQ n = SOME (CL_ConstantInfo_ctorInfo (FST x) nPc (SND x) TT)` by
    metis_tac [CL_nestContainer_mem] >>
  qspecl_then [`ctx`, `n`, `CL_ConstantInfo_ctorInfo (FST x) nPc (SND x) TT`, `0`] mp_tac nestNf_lookup_scb >>
  simp [CL_ConstantInfo_toConstantVal_def]
QED

(* Lean: ConLeche.nestInstType_scb  Verify_Inductives_NestNfScope.lean:103 *)
Theorem CL_nestInstType_scb:
  !(ctx:CL_NestCtx).
    CL_NestCtxOk ctx ==>
    CL_NestCtxB ctx ==>
    (!(ops:CL_CheckerOps_CheckM) (env:CL_Env).
       (!(d:num) (e:CL_Expr) (w:CL_Expr).
          ops.whnf env d e = CL_Except_ok w ==> CL_Expr_WScoped d e ==> CL_Expr_WScoped d w) ==>
       (!(d:num) (e:CL_Expr) (w:CL_Expr).
          ops.whnf env d e = CL_Except_ok w ==>
          CL_Expr_looseBVarsBounded 0 e ==>
          CL_Expr_looseBVarsBounded 0 w) ==>
       (!(hi:num) (d:num) (key:CL_NestKey) (nI:num) (cty:CL_Expr).
          CL_nestInstType_CheckM ctx ops env hi key = CL_Except_ok (nI, cty) ==>
          (!(x:CL_Expr). MEM x key.ds ==> CL_ScB d x) ==>
          CL_ScB d cty))
Proof
  rpt gen_tac >> strip_tac >> strip_tac >> rpt gen_tac >> strip_tac >> strip_tac >>
  rpt gen_tac >> strip_tac >> strip_tac >> drule CL_nestInstType_inv >> strip_tac >>
  fs [CL_NestInstFacts_def] >>
  `CL_ScB 0 cvC.type` by (
    qspecl_then [`ctx`, `key.cname`, `CL_ConstantInfo_indInfo cvC caps`, `0`] mp_tac nestNf_lookup_scb >>
    simp [CL_ConstantInfo_toConstantVal_def]) >>
  irule CL_ScB_of_instPisWith >>
  qexistsl_tac [`key.ds`, `CL_Expr_instantiateLevelParams cvC.levelParams key.lvls tyC`] >>
  simp [] >> irule CL_ScB_of_closed >>
  simp [CL_Expr_hasFvar_instantiateLevelParams, CL_Expr_looseBVarsBounded_instantiateLevelParams] >>
  drule_then strip_assume_tac CL_ScB_closed >>
  metis_tac [CL_familyTelescope_hasFvar, CL_familyTelescope_bounded]
QED

(* Lean: ConLeche.nestGrowGroup_scb  Verify_Inductives_NestNfScope.lean:117 *)
Theorem CL_nestGrowGroup_scb:
  !(ctx:CL_NestCtx).
    CL_NestCtxOk ctx ==>
    CL_NestCtxB ctx ==>
    (!(ops:CL_CheckerOps_CheckM) (env:CL_Env).
       (!(d:num) (e:CL_Expr) (w:CL_Expr).
          ops.whnf env d e = CL_Except_ok w ==> CL_Expr_WScoped d e ==> CL_Expr_WScoped d w) ==>
       (!(d:num) (e:CL_Expr) (w:CL_Expr).
          ops.whnf env d e = CL_Except_ok w ==>
          CL_Expr_looseBVarsBounded 0 e ==>
          CL_Expr_looseBVarsBounded 0 w) ==>
       (!(hi:num) (d:num) (us:CL_Level list) (ds:CL_Expr list) (cs:CL_Name list) (grp:(CL_Name # CL_Expr) list) (grp':(CL_Name # CL_Expr) list).
          CL_nestGrowGroup_CheckM ctx ops env hi us ds cs grp = CL_Except_ok grp' ==>
          (!(x:CL_Expr). MEM x ds ==> CL_ScB d x) ==>
          (!(x:CL_Name # CL_Expr). MEM x grp ==> CL_ScB d (SND x)) ==>
          (!(x:CL_Name # CL_Expr). MEM x grp' ==> CL_ScB d (SND x))))
Proof
  rpt gen_tac >> strip_tac >> strip_tac >> rpt gen_tac >> strip_tac >> strip_tac >>
  rpt gen_tac >> strip_tac >> strip_tac >> strip_tac >>
  drule CL_nestGrowGroup_inv' >> strip_tac >> gs [] >> rw [MEM_APPEND] >>
  res_tac >>
  irule CL_nestInstType_scb >>
  qexistsl_tac [`ctx`, `env`, `hi`, `<| cname := FST x; lvls := us; ds := ds |> : CL_NestKey`, `nI`, `ops`] >> simp [] >> rpt conj_tac >> first_assum ACCEPT_TAC
QED

(* Lean: ConLeche.nestGroupCtors_scb  Verify_Inductives_NestNfScope.lean:133 *)
Theorem CL_nestGroupCtors_scb:
  !(ctx:CL_NestCtx).
    CL_NestCtxOk ctx ==>
    CL_NestCtxB ctx ==>
    (!(nPc:num) (cs:CL_Name list) (ctors:(CL_ConstantVal # num) list).
       CL_nestGroupCtors_CheckM ctx nPc cs = CL_Except_ok ctors ==>
       (!(x:CL_ConstantVal # num). MEM x ctors ==> CL_ScB 0 (FST x).type))
Proof
  rpt gen_tac >> strip_tac >> strip_tac >> gen_tac >> Induct_on `cs`
  >- simp [CL_nestGroupCtors_CheckM_def] >>
  rpt gen_tac >>
  simp [CL_nestGroupCtors_CheckM_def] >>
  Cases_on `CL_nestContainer ctx h` >> simp [CL_unwrapOr_CheckM_def, CL_Except_bind_simps] >>
  PairCases_on `x` >> simp [] >>
  IF_CASES_TAC >> simp [CL_Except_bind_simps, CL_Except_bind_ok] >>
  rw [MEM_APPEND] >> fs [MEM_APPEND] >>
  metis_tac [CL_nestContainer_scb, SND]
QED

(* Lean: ConLeche.WScoped.replaceFVars_lower  Verify_Inductives_NestNfScope.lean:164 *)
Theorem CL_WScoped_replaceFVars_lower:
  !(g:num -> CL_Expr option) (D:num) (n:num).
    (!(i:num). i < n ==> g i = NONE) ==>
    (!(i:num). n <= i ==> i < D ==> (?(r:CL_Expr). g i = SOME r /\ CL_Expr_WScoped n r)) ==>
    (!(e:CL_Expr). CL_Expr_WScoped D e ==> CL_Expr_WScoped n (CL_Expr_replaceFVars g e))
Proof
  rpt gen_tac >> strip_tac >> strip_tac >>
  Induct >> simp [CL_Expr_WScoped_def, CL_Expr_replaceFVars_def] >>
  TRY (metis_tac []) >> rw [] >>
  Cases_on `n' < n`
  >- (`g n' = NONE` by metis_tac [] >> simp [CL_Option_getD_def, CL_Expr_WScoped_def]) >>
  `n <= n'` by decide_tac >>
  `?r. g n' = SOME r /\ CL_Expr_WScoped n r` by metis_tac [] >>
  simp [CL_Option_getD_def]
QED

(* Lean: ConLeche.nestHoleImg_isSome  Verify_Inductives_NestNfScope.lean:196 *)
Theorem CL_nestHoleImg_isSome:
  !(ctx:CL_NestCtx) (i:num).
    ctx.nP <= i ==>
    (!(prog:CL_NestHole list).
       i < CL_NestCtx_hiAt ctx (LENGTH prog) ==> (?(r:CL_Expr). CL_nestHoleImg ctx prog i = SOME r))
Proof
  rpt gen_tac >> strip_tac >> Induct_on `prog`
  >- simp [CL_nestHoleImg_def] >>
  gen_tac >> strip_tac >> Cases_on `i = CL_NestCtx_hiAt ctx (LENGTH prog)` >>
  simp [CL_nestHoleImg_def] >> first_x_assum irule >>
  fs [CL_NestCtx_hiAt_def] >> decide_tac
QED

Theorem nestHoleImg_replace_scb:
  !ctx prog.
    (!i r. CL_nestHoleImg ctx prog i = SOME r ==> CL_ScB ctx.nP r) ==>
    !t. CL_ScB (CL_NestCtx_hiAt ctx (LENGTH prog)) t ==>
      CL_ScB ctx.nP (CL_Expr_replaceFVars (CL_nestHoleImg ctx prog) t)
Proof
  rw [CL_ScB_def]
  >- (qspecl_then [`CL_nestHoleImg ctx prog`, `CL_NestCtx_hiAt ctx (LENGTH prog)`, `ctx.nP`]
        irule CL_WScoped_replaceFVars_lower >>
      simp [] >> conj_tac
      >- metis_tac [CL_nestHoleImg_lt_nP] >>
      metis_tac [CL_nestHoleImg_isSome]) >>
  irule CL_looseBVarsBounded_replaceFVars >> metis_tac []
QED

(* Lean: ConLeche.nestHoleImg_scb  Verify_Inductives_NestNfScope.lean:209 *)
Theorem CL_nestHoleImg_scb:
  !(ctx:CL_NestCtx).
    (!(x:CL_Expr). MEM x ctx.params ==> CL_ScB ctx.nP x) ==>
    (!(prog:CL_NestHole list).
       CL_ProgScB ctx prog ==>
       (!(i:num) (r:CL_Expr). CL_nestHoleImg ctx prog i = SOME r ==> CL_ScB ctx.nP r) /\
       (!(t:CL_Expr).
          CL_ScB (CL_NestCtx_hiAt ctx (LENGTH prog)) t ==>
          CL_ScB ctx.nP (CL_Expr_replaceFVars (CL_nestHoleImg ctx prog) t)))
Proof
  rpt gen_tac >> strip_tac >> Induct_on `prog`
  >- (strip_tac >>
      `!i r. CL_nestHoleImg ctx [] i = SOME r ==> CL_ScB ctx.nP r` suffices_by
        (strip_tac >> conj_tac >- first_assum ACCEPT_TAC >>
         qspecl_then [`ctx`, `[]`] (fn th => first_assum (mp_tac o MATCH_MP th))
           nestHoleImg_replace_scb >> simp []) >>
      rw [CL_nestHoleImg_def] >> gvs [AllCaseEqs()] >>
      irule CL_ScB_mkAppN >> simp [CL_ScB_const]) >>
  gen_tac >> simp [CL_ProgScB_def] >> strip_tac >> res_tac >>
  `!i r. CL_nestHoleImg ctx (h::prog) i = SOME r ==> CL_ScB ctx.nP r` suffices_by
    (strip_tac >> conj_tac >- first_assum ACCEPT_TAC >>
     qspecl_then [`ctx`, `h::prog`] (fn th => first_assum (mp_tac o MATCH_MP th))
       nestHoleImg_replace_scb >> simp []) >>
  rw [CL_nestHoleImg_def] >> gvs [AllCaseEqs()] >>
  TRY (irule CL_ScB_mkAppN >> simp [CL_ScB_const, MEM_MAP] >> metis_tac [] >> NO_TAC) >>
  metis_tac []
QED

(* Lean: ConLeche.ScB.of_nestCrest  Verify_Inductives_NestNfScope.lean:245 *)
Theorem CL_ScB_of_nestCrest:
  !(names:CL_Name list) (us:CL_Level list) (ds:CL_Expr list) (holes:CL_Expr list) (d:num) (cty:CL_Expr) (crest:CL_Expr).
    CL_ScB 0 cty ==>
    LENGTH names <= LENGTH holes ==>
    (!(x:CL_Expr). MEM x (ds ++ holes) ==> CL_ScB d x) ==>
    CL_nestCrest names us ds holes cty = SOME crest ==>
    CL_ScB d crest
Proof
  rpt gen_tac >> rpt (disch_then strip_assume_tac) >> simp [CL_ScB_def] >>
  conj_tac >- (qspecl_then [`names`, `us`, `ds`, `holes`, `d`, `cty`, `crest`] irule CL_WScoped_nestCrest >> fs [CL_ScB_def] >> metis_tac [CL_ScB_def, CL_ScB_closed]) >>
  qpat_x_assum `CL_nestCrest _ _ _ _ _ = _` mp_tac >>
  simp [CL_nestCrest_def, CL_nestCanonCrest_def] >>
  Cases_on `CL_instPisWith (CL_nestPhs (LENGTH ds)) cty` >> simp [] >>
  disch_tac >>
  irule CL_looseBVarsBounded_replaceFVars >> conj_tac
  >- (rw [CL_nestKeyMap_def] >> gvs [AllCaseEqs(), CL_ScB_def, MEM_APPEND] >> metis_tac [oEL_EQ_EL, EL_MEM]) >>
  irule CL_Expr_looseBVarsBounded_replaceApps >> conj_tac
  >- (rpt strip_tac >> drule CL_nestCanonSub_some >> strip_tac >> simp [CL_Expr_looseBVarsBounded_def]) >>
  `CL_ScB (LENGTH ds) x` suffices_by simp [CL_ScB_def] >>
  `CL_ScB (LENGTH ds) cty` by (irule CL_ScB_mono >> qexists_tac `0` >> simp []) >>
  irule CL_ScB_of_instPisWith >> qexistsl_tac [`CL_nestPhs (LENGTH ds)`, `cty`] >>
  simp [] >>
  rw [CL_nestPhs_def, MEM_MAP, MEM_COUNT_LIST] >>
  irule CL_ScB_fvar >> simp [CL_ScB_sort]
QED
