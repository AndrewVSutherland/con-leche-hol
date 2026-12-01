Theory CL3_Verify_Inductives_DirectGen_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Prelude CLT_Kernel_Name CLT_Kernel_ExprOps CL_Verify_Subst_1 CL_Kernel_ExprOps_1 CL_Verify_Shift_2
  CLT3_Kernel_ExprOps CLT3_Kernel_Inductives_StructParts CL3_Kernel_Inductives_StructParts_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.stripPis_instantiate1_full  Verify_Inductives_DirectGen.lean:47 *)
Theorem CL_stripPis_instantiate1_full:
  !(v:CL_Expr) (k:num) (e:CL_Expr) (bs:CL_Expr list) (body:CL_Expr) (j:num).
    CL_Expr_stripPis k e = SOME (bs, body) ==>
    (?(bs':CL_Expr list).
       CL_Expr_stripPis k (CL_Expr_instantiate1 e v j) = SOME (bs', CL_Expr_instantiate1 body v (j + k)) /\
       (!(i:num) (b:CL_Expr). oEL i bs = SOME b ==> oEL i bs' = SOME (CL_Expr_instantiate1 b v (j + i))))
Proof
  gen_tac >> Induct_on `k`
  >- simp [CL_Expr_stripPis_def, oEL_def]
  >> rpt gen_tac >> Cases_on `e` >> simp [CL_Expr_stripPis_def, EXISTS_PROD] >>
  rename1 `CL_Expr_instantiate1 (CL_Expr_forallE d bo) v j` >>
  strip_tac >> gvs [] >>
  rename1 `CL_Expr_stripPis k bo = SOME (tail, body)` >>
  first_x_assum (qspecl_then [`bo`, `tail`, `body`, `j + 1`] mp_tac) >>
  simp [] >> strip_tac >>
  rename1 `CL_Expr_stripPis k (CL_Expr_instantiate1 bo v (j + 1)) = SOME (instTail, _)` >>
  qexists_tac `CL_Expr_instantiate1 d v j :: instTail` >>
  conj_tac
  >- (simp [CL_Expr_instantiate1_def, CL_Expr_stripPis_def] >>
      simp [ADD1, AC ADD_ASSOC ADD_COMM])
  >> gen_tac >> Cases_on `i` >> simp [oEL_def] >>
  rpt strip_tac >> first_x_assum (qspecl_then [`n`, `b`] mp_tac) >>
  simp [ADD1, AC ADD_ASSOC ADD_COMM]
QED

(* Lean: ConLeche.instPisAt_head  Verify_Inductives_DirectGen.lean:90 *)
Theorem CL_instPisAt_head:
  !(args:CL_Expr list) (e:CL_Expr) (ds:CL_Expr list) (rest:CL_Expr) (mrem:num) (bs:CL_Expr list) (body:CL_Expr) (b:CL_Expr).
    CL_Expr_instPisAt args e = SOME (ds, rest) ==>
    CL_Expr_stripPis (LENGTH args + (mrem + 1)) e = SOME (bs, body) ==>
    oEL (LENGTH args) bs = SOME b ==>
    (?(bodyR:CL_Expr). rest = CL_Expr_forallE (CL_Expr_instSeq args (LENGTH args - 1) b) bodyR)
Proof
  Induct_on `args`
  >- (rpt gen_tac >> simp [CL_Expr_instPisAt_def, CL_Expr_instSeq_def, GSYM ADD1] >>
      strip_tac >> gvs [] >> rename1 `ee = CL_Expr_forallE b _` >> Cases_on `ee` >>
      simp [CL_Expr_stripPis_def, EXISTS_PROD] >> rw [oEL_def] >> gvs [oEL_def])
  >> rpt gen_tac >> Cases_on `e` >>
  simp [CL_Expr_instPisAt_def, CL_Expr_stripPis_def, EXISTS_PROD, ADD_CLAUSES, GSYM ADD1] >>
  rpt strip_tac >> gvs [oEL_def] >>
  rename1 `CL_Expr_instPisAt args (CL_Expr_instantiate1 bo a 0) = SOME (ds0, rest)` >>
  rename1 `CL_Expr_stripPis (SUC (mrem + LENGTH args)) bo = SOME (tail, body)` >>
  mp_tac (Q.SPECL [`a`, `SUC (mrem + LENGTH (args:CL_Expr list))`, `bo`, `tail`, `body`, `0`]
    CL_stripPis_instantiate1_full) >> simp [] >> strip_tac >>
  rename1 `CL_Expr_stripPis _ (CL_Expr_instantiate1 bo a 0) = SOME (instTail, _)` >>
  first_x_assum (qspecl_then
    [`CL_Expr_instantiate1 bo a 0`, `ds0`, `rest`, `mrem`, `instTail`,
     `CL_Expr_instantiate1 body a (SUC (mrem + LENGTH (args:CL_Expr list)))`,
     `CL_Expr_instantiate1 b a (LENGTH (args:CL_Expr list))`] mp_tac) >>
  gvs [ADD1, AC ADD_ASSOC ADD_COMM, CL_Expr_instSeq_def] >> metis_tac []
QED

(* Lean: ConLeche.instSeq_eq_self_of_bounded  Verify_Inductives_DirectGen.lean:149 *)
Theorem CL_instSeq_eq_self_of_bounded:
  !(args:CL_Expr list) (t:num) (e:CL_Expr) (k:num).
    CL_Expr_looseBVarsBounded k e ==> k + LENGTH args <= t + 1 ==> CL_Expr_instSeq args t e = e
Proof
  Induct_on `args` >> simp [CL_Expr_instSeq_def] >> rpt strip_tac >>
  `k <= t` by decide_tac >>
  `CL_Expr_looseBVarsBounded t e` by metis_tac [CL_Expr_looseBVarsBounded_mono] >>
  simp [CL_Expr_instantiate1_eq_self] >>
  first_x_assum irule >> qexists_tac `k` >> simp [] >> decide_tac
QED

(* Lean: ConLeche.instSeq_proj  Verify_Inductives_DirectGen.lean:165 *)
Theorem CL_instSeq_proj:
  !(args:CL_Expr list) (t:num) (s:CL_Name) (j:num) (e:CL_Expr).
    CL_Expr_instSeq args t (CL_Expr_proj s j e) = CL_Expr_proj s j (CL_Expr_instSeq args t e)
Proof
  Induct_on `args` >> simp [CL_Expr_instSeq_def, CL_Expr_instantiate1_def]
QED

(* Lean: ConLeche.stripPis_binder_bounded  Verify_Inductives_DirectGen.lean:174 *)
Theorem CL_stripPis_binder_bounded:
  !(k:num) (e:CL_Expr) (bs:CL_Expr list) (body:CL_Expr) (j:num).
    CL_Expr_stripPis k e = SOME (bs, body) ==>
    CL_Expr_looseBVarsBounded j e ==>
    (!(i:num) (b:CL_Expr). oEL i bs = SOME b ==> CL_Expr_looseBVarsBounded (j + i) b)
Proof
  Induct_on `k`
  >- simp [CL_Expr_stripPis_def, oEL_def]
  >> rpt gen_tac >> Cases_on `e` >> simp [CL_Expr_stripPis_def, EXISTS_PROD] >>
  rpt strip_tac >> gvs [CL_Expr_looseBVarsBounded_def] >>
  Cases_on `i` >> gvs [oEL_def] >>
  rename1 `CL_Expr_stripPis k bo = SOME (tail, body)` >>
  first_x_assum (qspecl_then [`bo`, `tail`, `body`, `j + 1`] mp_tac) >>
  simp [] >> disch_then (qspecl_then [`n`, `b`] mp_tac) >>
  simp [ADD1, AC ADD_ASSOC ADD_COMM]
QED

(* Lean: ConLeche.stripPis_append  Verify_Inductives_DirectGen.lean:210 *)
Theorem CL_stripPis_append:
  !(n:num) (e:CL_Expr) (r:CL_Expr) (ps:CL_Expr list).
    CL_Expr_stripPis n e = SOME (ps, r) ==>
    (!(m:num) (ds:CL_Expr list) (body:CL_Expr).
       CL_Expr_stripPis m r = SOME (ds, body) ==> CL_Expr_stripPis (n + m) e = SOME (ps ++ ds, body))
Proof
  Induct_on `n`
  >- simp [CL_Expr_stripPis_def]
  >> rpt gen_tac >> Cases_on `e` >> simp [CL_Expr_stripPis_def, EXISTS_PROD, ADD_CLAUSES] >>
  rpt strip_tac >> gvs [] >>
  rename1 `CL_Expr_stripPis n bo = SOME (tail,r)` >>
  first_x_assum (qspecl_then [`bo`, `r`, `tail`] mp_tac) >>
  simp [] >> disch_then (qspecl_then [`m`, `ds`, `body`] mp_tac) >> simp []
QED

Theorem directGen_projArgs_suc:
  REVERSE (MAP (\jj. CL_structProjArgP TT (i + jj)) (COUNT_LIST (SUC j))) ++ vs =
  REVERSE (MAP (\jj. CL_structProjArgP TT (i + (jj + 1))) (COUNT_LIST j)) ++
    CL_structProjArgP TT i :: vs
Proof
  simp [COUNT_LIST_def, MAP_MAP_o, GSYM APPEND_ASSOC] >>
  `(\jj. CL_structProjArgP TT (i + jj)) o SUC =
   (\jj. CL_structProjArgP TT (i + (jj + 1)))` by
     (simp [FUN_EQ_THM] >> gen_tac >> AP_TERM_TAC >> decide_tac) >>
  simp []
QED

(* Lean: ConLeche.structProjBodiesGo_spec  Verify_Inductives_DirectGen.lean:232 *)
Theorem CL_structProjBodiesGo_spec:
  !(TT:CL_Name) (k:num) (i:num) (vs:CL_Expr list) (r:CL_Expr) (bs:CL_Expr list).
    CL_structProjBodiesGo TT vs k i r = SOME bs ==>
    LENGTH bs = k /\
    (!(j:num).
       j < k ==>
       (?(ds:CL_Expr list) (body:CL_Expr) (b:CL_Expr).
          CL_Expr_stripPis (j + 1) r = SOME (ds, body) /\
          oEL j ds = SOME b /\
          CL_List_getD bs j CL_instInhabitedExpr =
            CL_Expr_instantiateLift b
              (REVERSE (MAP (\(jj:num). CL_structProjArgP TT (i + jj)) (COUNT_LIST j)) ++ vs)
              0))
Proof
  gen_tac >> Induct_on `k`
  >- simp [CL_structProjBodiesGo_def]
  >> rpt gen_tac >> Cases_on `r` >> simp [CL_structProjBodiesGo_def] >>
  rename1 `CL_Expr_stripPis _ (CL_Expr_forallE fdom bo)` >>
  strip_tac >> gvs [] >>
  rename1 `CL_structProjBodiesGo TT _ k (i + 1) bo = SOME tail` >>
  first_x_assum (qspecl_then [`i + 1`, `CL_structProjArgP TT i :: vs`, `bo`, `tail`] mp_tac) >>
  simp [] >> strip_tac >> simp [] >> rpt strip_tac >> Cases_on `j`
  >- (REWRITE_TAC [ADD_CLAUSES, ONE, CL_Expr_stripPis_def, OPTION_MAP_DEF] >>
      simp [oEL_def, COUNT_LIST_def, CL_List_getD_def, CL_Option_getD_def]) >>
  gvs [] >> first_x_assum (qspec_then `n` mp_tac) >> simp [] >> strip_tac >>
  rename1 `CL_Expr_stripPis _ bo = SOME (ds,body)` >>
  rename1 `oEL n ds = SOME b` >>
  qexistsl_tac [`fdom :: ds`, `body`, `b`] >>
  gvs [GSYM ADD1, CL_Expr_stripPis_def, oEL_def, CL_List_getD_def, directGen_projArgs_suc]
QED
