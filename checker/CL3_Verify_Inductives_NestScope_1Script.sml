Theory CL3_Verify_Inductives_NestScope_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT3_Prelude CLT_Kernel_Expr
  CLT_Kernel_Name CLT_Verify_Shift CLT_Kernel_Env CLT3_Kernel_Inductives_Positivity CLT_Kernel_ExprOps
  CL_Verify_Shift_1 CL_Verify_Shift_2 CL3_Kernel_Inductives_Positivity_1 CL3_Verify_Inductives_ReplaceApps_1
  CL3_Verify_Inductives_ReplaceApps_2 CL3_Verify_Inductives_ReplaceApps_3 CL3_Verify_Inductives_ReplaceApps_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.WScoped.of_fvarsBelow  Verify_Inductives_NestScope.lean:27 *)
Theorem CL_WScoped_of_fvarsBelow:
  !(e:CL_Expr) (d:num) (d':num). CL_Expr_WScoped d e ==> CL_Expr_fvarsBelow d' e ==> CL_Expr_WScoped d' e
Proof
  Induct >> simp [CL_Expr_WScoped_def, CL_Expr_fvarsBelow_def] >> metis_tac []
QED

(* Lean: ConLeche.NestCtxOk  Verify_Inductives_NestScope.lean:62 *)
Definition CL_NestCtxOk_def:
  (CL_NestCtxOk : CL_NestCtx -> bool) (ctx:CL_NestCtx) <=>
    (!(n:CL_Name) (ci:CL_ConstantInfo).
       ctx.findQ n = SOME ci ==> ~CL_Expr_hasFvar (CL_ConstantInfo_toConstantVal ci).type) /\
    (!(cv:CL_ConstantVal). MEM cv ctx.formers ==> ~CL_Expr_hasFvar cv.type)
End

(* Lean: ConLeche.nestCtorEntry_some  Verify_Inductives_NestScope.lean:67 *)
Theorem CL_nestCtorEntry_some:
  !(CC:CL_Name) (ci:CL_ConstantInfo) (y:CL_ConstantVal # (num # num)).
    CL_nestCtorEntry CC ci = SOME y ==>
    (?(TT:CL_Name). ci = CL_ConstantInfo_ctorInfo (FST y) (FST (SND y)) (SND (SND y)) TT)
Proof
  gen_tac >> Cases >> simp [CL_nestCtorEntry_def] >>
  rpt gen_tac >> simp [AllCaseEqs()] >> rw [] >> simp []
QED

Theorem CL_NS_filterMap_mem[local]:
  !f l y. MEM y (CL_List_filterMap f l) ==> ?x. MEM x l /\ f x = SOME y
Proof
  gen_tac >> Induct >> simp [CL_List_filterMap_def] >>
  rpt gen_tac >> BasicProvers.TOP_CASE_TAC >>
  simp [] >> metis_tac []
QED

Theorem CL_NS_container_list[local]:
  !cs f np k ys.
    (case cs of [] => SOME (np, []) | (a,b,c)::t => SOME (b, MAP f cs)) = SOME (k,ys) ==>
    ys = MAP f cs
Proof
  Cases >> simp [] >> PairCases_on `h` >> simp []
QED

(* Lean: ConLeche.nestContainer_mem  Verify_Inductives_NestScope.lean:81 *)
Theorem CL_nestContainer_mem:
  !(ctx:CL_NestCtx) (CC:CL_Name) (nP:num) (L:(CL_ConstantVal # num) list).
    CL_nestContainer ctx CC = SOME (nP, L) ==>
    (!(x:CL_ConstantVal # num).
       MEM x L ==>
       (?(n:CL_Name) (nPc:num) (TT:CL_Name).
          ctx.findQ n = SOME (CL_ConstantInfo_ctorInfo (FST x) nPc (SND x) TT)))
Proof
  rpt gen_tac >> simp [CL_nestContainer_def] >>
  Cases_on `ctx.findQ CC` >> simp [] >>
  rename1 `ctx.findQ CC = SOME ci` >> Cases_on `ci` >>
  simp [] >> strip_tac >>
  drule CL_NS_container_list >> strip_tac >> gvs [] >> rw [MEM_MAP] >>
  drule CL_NS_filterMap_mem >> strip_tac >>
  rename1 `MEM n _.ctors` >> Cases_on `ctx.findQ n` >> gvs [] >>
  drule CL_nestCtorEntry_some >> metis_tac []
QED

(* Lean: ConLeche.option_mapM_mem  Verify_Inductives_NestScope.lean:115 *)
Theorem CL_option_mapM_mem:
  !(f:'alpha -> 'beta option) (l:'alpha list) (l':'beta list).
    CL_List_mapM_opt f l = SOME l' ==> (!(y:'beta). MEM y l' ==> (?(x:'alpha). MEM x l /\ f x = SOME y))
Proof
  gen_tac >> Induct >- simp [CL_List_mapM_opt_def] >> rpt gen_tac >>
  rename1 `CL_List_mapM_opt f (a::l)` >>
  Cases_on `f a` >> Cases_on `CL_List_mapM_opt f l` >>
  gvs [CL_List_mapM_opt_def] >> rw [] >> fs [MEM] >> metis_tac []
QED

Theorem CL_NS_hole_entry[local]:
  !ctx i (f:CL_Expr -> CL_Expr) x.
    (case oEL i ctx.formers of NONE => NONE | SOME cv =>
       OPTION_MAP f (CL_instPisWith ctx.params cv.type)) = SOME x <=>
    ?cv ty. oEL i ctx.formers = SOME cv /\
            CL_instPisWith ctx.params cv.type = SOME ty /\
            x = f ty
Proof
  rpt gen_tac >> Cases_on `oEL i ctx.formers` >> simp [] >>
  rename1 `oEL i ctx.formers = SOME cv` >>
  Cases_on `CL_instPisWith ctx.params cv.type` >> simp [EQ_SYM_EQ]
QED

(* Lean: ConLeche.nestHoles_ok  Verify_Inductives_NestScope.lean:138 *)
Theorem CL_nestHoles_ok:
  !(ctx:CL_NestCtx).
    CL_NestCtxOk ctx ==>
    (!(x:CL_Expr). MEM x ctx.params ==> CL_Expr_WScoped ctx.nP x) ==>
    (!(holes:CL_Expr list).
       CL_nestHoles ctx = SOME holes ==>
       (!(x:CL_Expr).
          MEM x holes ==>
          CL_Expr_WScoped (CL_NestCtx_hiAt ctx 0) x /\ (?(i:num) (ty:CL_Expr). x = CL_Expr_fvar i ty)))
Proof
  rpt gen_tac >> strip_tac >> strip_tac >>
  simp [CL_nestHoles_def] >> rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  drule CL_option_mapM_mem >> disch_then drule >>
  simp [CL_NS_hole_entry, MEM_COUNT_LIST] >>
  rpt strip_tac >>
  rename1 `oEL i ctx.formers = SOME cv` >>
  rename1 `CL_instPisWith ctx.params cv.type = SOME ty` >>
  `MEM cv ctx.formers` by metis_tac [oEL_EQ_EL, MEM_EL] >>
  `CL_Expr_WScoped ctx.nP cv.type` by
    (irule CL_Expr_WScoped_of_not_hasFvar >> fs [CL_NestCtxOk_def]) >>
  `CL_Expr_WScoped ctx.nP ty` by
    (qspecl_then [`ctx.nP`, `ctx.params`, `cv.type`, `ty`] mp_tac
       CL_wscoped_instPisWith >> fs []) >>
  `CL_Expr_WScoped (ctx.nP + i) ty` by
    (qspecl_then [`ty`, `ctx.nP`, `ctx.nP + i`] mp_tac
       CL_Expr_WScoped_mono >> fs []) >>
  gvs [CL_Expr_WScoped_def, CL_NestCtx_hiAt_def] >> decide_tac
QED

(* Lean: ConLeche.looseBVarsBounded_instPisWith  Verify_Inductives_NestScope.lean:158 *)
Theorem CL_looseBVarsBounded_instPisWith:
  !(ass:CL_Expr list) (e:CL_Expr) (r:CL_Expr).
    (!(a:CL_Expr). MEM a ass ==> CL_Expr_looseBVarsBounded 0 a) ==>
    CL_Expr_looseBVarsBounded 0 e ==>
    CL_instPisWith ass e = SOME r ==>
    CL_Expr_looseBVarsBounded 0 r
Proof
  Induct >> simp [CL_instPisWith_def] >>
  rpt gen_tac >> rename1 `CL_instPisWith (a::ass) e` >>
  Cases_on `e` >> simp [CL_instPisWith_def, CL_Expr_looseBVarsBounded_def] >>
  rpt strip_tac >>
  rename1 `CL_instPisWith ass (CL_Expr_instantiate1 b a 0) = SOME r` >>
  `CL_Expr_looseBVarsBounded 0 a` by metis_tac [] >>
  `!x. MEM x ass ==> CL_Expr_looseBVarsBounded 0 x` by metis_tac [] >>
  `CL_Expr_looseBVarsBounded 0 (CL_Expr_instantiate1 b a 0)` by
    (qspec_then `a` mp_tac CL_Expr_looseBVarsBounded_instantiate1_gen >>
     fs [] >> disch_then (qspecl_then [`b`, `0`] mp_tac) >> fs []) >>
  first_x_assum (qspecl_then [`CL_Expr_instantiate1 b a 0`, `r`] mp_tac) >> fs []
QED

(* Lean: ConLeche.option_mapM_getElem?  Verify_Inductives_NestScope.lean:174 *)
Theorem CL_option_mapM_getElemQ:
  !(f:'alpha -> 'beta option) (l:'alpha list) (l':'beta list).
    CL_List_mapM_opt f l = SOME l' ==>
    (!(i:num) (x:'alpha). oEL i l = SOME x ==> (?(y:'beta). f x = SOME y /\ oEL i l' = SOME y))
Proof
  gen_tac >> Induct >- simp [CL_List_mapM_opt_def, oEL_def] >>
  rpt gen_tac >> rename1 `CL_List_mapM_opt f (a::l)` >>
  Cases_on `f a` >> Cases_on `CL_List_mapM_opt f l` >>
  gvs [CL_List_mapM_opt_def] >> rpt strip_tac >> gvs [] >>
  Cases_on `i` >> gvs [oEL_def] >> metis_tac []
QED

(* Lean: ConLeche.nestHoles_getElem?  Verify_Inductives_NestScope.lean:200 *)
Theorem CL_nestHoles_getElemQ:
  !(ctx:CL_NestCtx) (holes:CL_Expr list).
    CL_nestHoles ctx = SOME holes ==>
    (!(t:num).
       t < LENGTH ctx.names ==>
       (?(cv:CL_ConstantVal) (ty:CL_Expr).
          oEL t ctx.formers = SOME cv /\
          CL_instPisWith ctx.params cv.type = SOME ty /\
          oEL t holes = SOME (CL_Expr_fvar (ctx.nP + t) ty)))
Proof
  simp [CL_nestHoles_def] >> rpt gen_tac >> strip_tac >> rpt strip_tac >>
  `oEL t (COUNT_LIST (LENGTH ctx.names)) = SOME t` by
    simp [oEL_EQ_EL, LENGTH_COUNT_LIST, EL_COUNT_LIST] >>
  drule CL_option_mapM_getElemQ >> disch_then drule >>
  simp [CL_NS_hole_entry] >> metis_tac []
QED

(* Lean: ConLeche.option_mapM_length  Verify_Inductives_NestScope.lean:213 *)
Theorem CL_option_mapM_length:
  !(f:'alpha -> 'beta option) (l:'alpha list) (l':'beta list).
    CL_List_mapM_opt f l = SOME l' ==> LENGTH l' = LENGTH l
Proof
  gen_tac >> Induct >- simp [CL_List_mapM_opt_def] >>
  rpt gen_tac >> rename1 `CL_List_mapM_opt f (a::l)` >>
  Cases_on `f a` >> Cases_on `CL_List_mapM_opt f l` >>
  gvs [CL_List_mapM_opt_def] >> rw [] >> fs []
QED

(* Lean: ConLeche.nestHoles_length  Verify_Inductives_NestScope.lean:233 *)
Theorem CL_nestHoles_length:
  !(ctx:CL_NestCtx) (holes:CL_Expr list). CL_nestHoles ctx = SOME holes ==> LENGTH holes = LENGTH ctx.names
Proof
  simp [CL_nestHoles_def] >> rpt strip_tac >>
  drule CL_option_mapM_length >> simp [LENGTH_COUNT_LIST]
QED

(* Lean: ConLeche.nestHoles_mem  Verify_Inductives_NestScope.lean:238 *)
Theorem CL_nestHoles_mem:
  !(ctx:CL_NestCtx) (holes:CL_Expr list).
    CL_nestHoles ctx = SOME holes ==>
    (!(x:CL_Expr).
       MEM x holes ==>
       (?(i:num) (cv:CL_ConstantVal) (ty:CL_Expr).
          oEL i ctx.formers = SOME cv /\
          CL_instPisWith ctx.params cv.type = SOME ty /\
          x = CL_Expr_fvar (ctx.nP + i) ty))
Proof
  simp [CL_nestHoles_def] >> rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  drule CL_option_mapM_mem >> disch_then drule >>
  simp [CL_NS_hole_entry] >> metis_tac []
QED
