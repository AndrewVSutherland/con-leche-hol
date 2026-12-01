Theory CL3_Verify_Inductives_DirectGen_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Kernel_Name CLT3_Kernel_Inductives_StructParts CLT_Kernel_ExprOps CLT3_Kernel_ExprOps CL_Verify_Subst_1
  CL_Verify_InstSpine_1 CL_Kernel_ExprOps_1 CLT_Kernel_Level CLT3_Kernel_Inductives_SumInstall CLT_Kernel_Env
  CL_Verify_Shift_1 CL3_Verify_Subst_1 CL3_Verify_Subst_2 CL3_Verify_Subst_3 CL3_Verify_Subst_4
  CL3_Verify_Subst_5 CL3_Verify_Subst_6 CL3_Kernel_Inductives_StructParts_1 CL3_Verify_EnvWF_1
  CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3 CL3_Verify_InstSpine_1 CL3_Verify_Inductives_DirectGen_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.structProjBodies_spec  Verify_Inductives_DirectGen.lean:267 *)
Theorem CL_structProjBodies_spec:
  !(TT:CL_Name) (nP:num) (nF:num) (cty:CL_Expr) (bodies:CL_Expr list).
    CL_structProjBodies TT nP nF cty = SOME bodies ==>
    LENGTH bodies = nF /\
    (!(i:num).
       i < nF ==>
       (?(ds:CL_Expr list) (body:CL_Expr) (b:CL_Expr).
          CL_Expr_stripPis (nP + i + 1) cty = SOME (ds, body) /\
          oEL (nP + i) ds = SOME b /\
          CL_List_getD bodies i CL_instInhabitedExpr =
            CL_Expr_instantiateLift b
              (REVERSE (CL_structProjPs nP ++ MAP (CL_structProjArgP TT) (COUNT_LIST i)))
              0))
Proof
  rpt gen_tac >> simp [CL_structProjBodies_def] >>
  Cases_on `CL_Expr_stripPis nP cty` >> simp [] >>
  PairCases_on `x` >> simp [OPTION_MAP_EQ_SOME] >> strip_tac >>
  mp_tac (Q.SPECL [`TT`, `nF`, `0`, `REVERSE (CL_structProjPs nP)`, `x1`, `bodies`] CL_structProjBodiesGo_spec) >>
  simp [REVERSE_APPEND] >> disch_then (fn th => simp [CONJUNCT1 th] >> assume_tac (CONJUNCT2 th)) >>
  gen_tac >> disch_tac >> first_x_assum (qspec_then `i` mp_tac) >>
  simp [] >> strip_tac >>
  qexistsl_tac [`x0 ++ ds`, `body`, `b`] >>
  simp [REVERSE_APPEND] >> conj_tac
  >- (mp_tac (Q.SPECL [`nP`, `cty`, `x1`, `x0`] CL_stripPis_append) >> simp [] >> disch_then (qspecl_then [`i + 1`, `ds`, `body`] mp_tac) >> simp []) >>
  `LENGTH x0 = nP` by
    (mp_tac (Q.SPECL [`nP`, `cty`, `x0`, `x1`] CL_Expr_stripPis_length) >> simp []) >>
  gvs [oEL_EQ_EL, EL_APPEND2] >> CONV_TAC (DEPTH_CONV ETA_CONV) >> REFL_TAC
QED

(* Lean: ConLeche.fvsD  Verify_Inductives_DirectGen.lean:301 *)
Definition CL_fvsD_def:
  (CL_fvsD : num -> CL_Expr list) (nP:num) =
    MAP (\(k:num). CL_Expr_fvar k (CL_Expr_sort CL_Level_zero)) (COUNT_LIST nP)
End

(* Lean: ConLeche.tfvD  Verify_Inductives_DirectGen.lean:306 *)
Definition CL_tfvD_def:
  (CL_tfvD : num -> CL_Expr) (nP:num) = CL_Expr_fvar nP (CL_Expr_sort CL_Level_zero)
End

(* Lean: ConLeche.projArgsD  Verify_Inductives_DirectGen.lean:309 *)
Definition CL_projArgsD_def:
  (CL_projArgsD : CL_Name -> num -> num -> CL_Expr list) (TT:CL_Name) (i:num) (nP:num) =
    MAP (\(j:num). CL_Expr_proj TT j (CL_tfvD nP)) (COUNT_LIST i)
End

(* Lean: ConLeche.fvsD_length  Verify_Inductives_DirectGen.lean:313 *)
Theorem CL_fvsD_length:
  !(nP:num). LENGTH (CL_fvsD nP) = nP
Proof
  simp [CL_fvsD_def, LENGTH_COUNT_LIST]
QED

(* Lean: ConLeche.projArgsD_length  Verify_Inductives_DirectGen.lean:315 *)
Theorem CL_projArgsD_length:
  !(TT:CL_Name) (i:num) (nP:num). LENGTH (CL_projArgsD TT i nP) = i
Proof
  simp [CL_projArgsD_def, LENGTH_COUNT_LIST]
QED

(* Lean: ConLeche.fvsD_closed  Verify_Inductives_DirectGen.lean:318 *)
Theorem CL_fvsD_closed:
  !(nP:num) (a:CL_Expr). MEM a (CL_fvsD nP ++ [CL_tfvD nP]) ==> CL_Expr_looseBVarsBounded 0 a
Proof
  rw [CL_fvsD_def, CL_tfvD_def, MEM_MAP] >>
  gvs [CL_Expr_looseBVarsBounded_def]
QED

(* Lean: ConLeche.fvsD_getElem?  Verify_Inductives_DirectGen.lean:324 *)
Theorem CL_fvsD_getElemQ:
  !(nP:num) (k:num). k < nP ==> oEL k (CL_fvsD nP) = SOME (CL_Expr_fvar k (CL_Expr_sort CL_Level_zero))
Proof
  simp [CL_fvsD_def, LENGTH_COUNT_LIST, oEL_THM, EL_MAP, EL_COUNT_LIST]
QED

(* Lean: ConLeche.structProjArgs_bounded  Verify_Inductives_DirectGen.lean:328 *)
Theorem CL_structProjArgs_bounded:
  !(TT:CL_Name) (nP:num) (i:num) (a:CL_Expr).
    MEM a (CL_structProjPs nP ++ MAP (CL_structProjArgP TT) (COUNT_LIST i)) ==>
    CL_Expr_looseBVarsBounded (nP + 1) a
Proof
  rw [CL_structProjPs_def, CL_structProjArgP_def, MEM_MAP] >>
  gvs [CL_Expr_looseBVarsBounded_def] >> decide_tac
QED

(* Lean: ConLeche.structProjArgs_instSeq  Verify_Inductives_DirectGen.lean:342 *)
Theorem CL_structProjArgs_instSeq:
  !(TT:CL_Name) (nP:num) (i:num).
    MAP (CL_Expr_instSeq (CL_fvsD nP ++ [CL_tfvD nP]) nP)
      (CL_structProjPs nP ++ MAP (CL_structProjArgP TT) (COUNT_LIST i)) =
      CL_fvsD nP ++ CL_projArgsD TT i nP
Proof
  rpt gen_tac >>
  `LENGTH (CL_fvsD nP ++ [CL_tfvD nP]) = nP + 1` by simp [CL_fvsD_length] >>
  `!k. k < nP + 1 ==> oEL k (CL_fvsD nP ++ [CL_tfvD nP]) =
        SOME (CL_Expr_fvar k (CL_Expr_sort CL_Level_zero))` by
    (rpt strip_tac >> Cases_on `k < nP` >>
     simp [oEL_THM, CL_fvsD_length, EL_APPEND1, EL_APPEND2] >-
       metis_tac [CL_fvsD_getElemQ, oEL_EQ_EL] >>
     `k = nP` by decide_tac >> gvs [CL_tfvD_def]) >>
  sg `!j. j <= nP ==> CL_Expr_instSeq (CL_fvsD nP ++ [CL_tfvD nP]) nP
          (CL_Expr_bvar j) = CL_Expr_fvar (nP - j) (CL_Expr_sort CL_Level_zero)`
  >- (rpt strip_tac >> `nP - j < nP + 1` by decide_tac >>
     mp_tac (Q.SPECL [`CL_fvsD nP ++ [CL_tfvD nP]`, `nP`, `j`] CL_Expr_instSeq_bvar) >>
     impl_tac
     >- (ACCEPT_TAC (Q.SPEC `nP` CL_fvsD_closed)) >>
     first_x_assum (qspec_then `nP - j` mp_tac) >>
     asm_rewrite_tac [] >> simp []) >>
  simp [MAP_APPEND] >>
  `MAP (CL_Expr_instSeq (CL_fvsD nP ++ [CL_tfvD nP]) nP) (CL_structProjPs nP) = CL_fvsD nP` by
    (simp [CL_structProjPs_def, MAP_MAP_o] >>
     CONV_TAC (RAND_CONV (REWR_CONV CL_fvsD_def)) >>
     irule MAP_CONG >> simp [MEM_COUNT_LIST] >>
     rpt strip_tac >> `nP - k <= nP /\ nP - (nP - k) = k` by decide_tac >>
     simp []) >>
  simp [CL_projArgsD_def, MAP_MAP_o] >> irule MAP_CONG >>
  simp [o_DEF, CL_structProjArgP_def, CL_instSeq_proj] >> simp [CL_tfvD_def]
QED

(* Lean: ConLeche.structProjBody_open  Verify_Inductives_DirectGen.lean:389 *)
Theorem CL_structProjBody_open:
  !(TT:CL_Name) (nP:num) (nF:num) (cty:CL_Expr) (bodies:CL_Expr list).
    CL_structProjBodies TT nP nF cty = SOME bodies ==>
    IS_SOME (CL_Expr_stripPis (nP + nF) cty) ==>
    CL_Expr_looseBVarsBounded 0 cty ==>
    (!(i:num).
       i < nF ==>
       (?(cds:CL_Expr list) (bodyC:CL_Expr).
          CL_Expr_instPisAt (CL_fvsD nP ++ CL_projArgsD TT i nP) cty =
            SOME
              (cds,
               CL_Expr_forallE
                 (CL_Expr_instSpine (CL_fvsD nP ++ [CL_tfvD nP]) nP
                    (CL_List_getD bodies i CL_instInhabitedExpr))
                 bodyC)))
Proof
  rpt gen_tac >> disch_tac >> disch_tac >> disch_tac >> rpt strip_tac >>
  drule CL_structProjBodies_spec >> disch_then (strip_assume_tac) >>
  first_x_assum drule >> rpt strip_tac >>
  qabbrev_tac `argsF = CL_fvsD nP ++ CL_projArgsD TT i nP` >>
  qabbrev_tac `argsB = CL_structProjPs nP ++ MAP (CL_structProjArgP TT) (COUNT_LIST i)` >>
  qabbrev_tac `sp = CL_fvsD nP ++ [CL_tfvD nP]` >>
  `LENGTH argsF = nP + i` by simp [Abbr `argsF`, CL_fvsD_length, CL_projArgsD_length] >>
  `LENGTH argsB = nP + i` by simp [Abbr `argsB`, CL_structProjPs_def, LENGTH_COUNT_LIST] >>
  `LENGTH sp = nP + 1` by simp [Abbr `sp`, CL_fvsD_length] >>
  `IS_SOME (CL_Expr_instPisAt argsF cty)` by
    (irule CL_instPisAt_isSome_of_stripPis >>
     simp [] >> irule CL_stripPis_isSome_of_le >>
     qexists_tac `nP + nF` >> simp []) >>
  Cases_on `CL_Expr_instPisAt argsF cty` >> gvs [] >> PairCases_on `x` >>
  `?bodyC. x1 = CL_Expr_forallE (CL_Expr_instSeq argsF (nP + i - 1) b) bodyC` by
    (mp_tac (Q.SPECL [`argsF`, `cty`, `x0`, `x1`, `0`, `ds`, `body`, `b`] CL_instPisAt_head) >> simp []) >>
  `CL_Expr_looseBVarsBounded (nP + i) b` by
    (mp_tac (Q.SPECL [`nP + i + 1`, `cty`, `ds`, `body`, `0`] CL_stripPis_binder_bounded) >>
     simp []) >>
  `CL_Expr_instSeq sp (i + 2 * nP) b = b` by
    (irule CL_instSeq_eq_self_of_bounded >> qexists_tac `nP + i` >> simp []) >>
  `MAP (CL_Expr_instSeq sp nP) argsB = argsF` by
    simp [Abbr `sp`, Abbr `argsB`, Abbr `argsF`, CL_structProjArgs_instSeq] >>
  `!a. MEM a sp ==> CL_Expr_looseBVarsBounded 0 a` by
    (qunabbrev_tac `sp` >> ACCEPT_TAC (Q.SPEC `nP` CL_fvsD_closed)) >>
  `!a. MEM a argsB ==> CL_Expr_looseBVarsBounded (nP + 1) a` by
    (qunabbrev_tac `argsB` >> ACCEPT_TAC (Q.SPECL [`TT`, `nP`, `i`] CL_structProjArgs_bounded)) >>
  mp_tac (Q.SPECL [`sp`, `nP`] CL_Expr_instSeq_instSeqLift) >>
  asm_rewrite_tac [] >> disch_then (qspec_then `argsB` mp_tac) >>
  asm_rewrite_tac [] >>
  disch_then (qspec_then `b` (mp_tac o CONV_RULE (DEPTH_CONV ETA_CONV))) >> simp [] >>
  simp [CL_Expr_instSpine_eq_instSeq, GSYM CL_Expr_instSeqLift_eq_instantiateLift]
QED

(* Lean: ConLeche.Level.isNeverZero_sound  Verify_Inductives_DirectGen.lean:448 *)
Theorem CL_Level_isNeverZero_sound:
  !(phi:CL_Name -> num) (l:CL_Level). CL_Level_isNeverZero l ==> CL_Level_eval phi l <> 0
Proof
  gen_tac >> Induct >>
  rw [CL_Level_isNeverZero_def, CL_Level_eval_def, MAX_DEF] >> fs []
QED

(* Lean: ConLeche.sumRules_getElem?  Verify_Inductives_DirectGen.lean:469 *)
Theorem CL_sumRules_getElemQ:
  !(ctorList:(CL_ConstantVal # num) list) (rhss:CL_Expr list) (r:CL_RecRule).
    MEM r (CL_sumRules ctorList rhss) ==>
    (?(j:num) (ctor:CL_ConstantVal # num) (rhs:CL_Expr).
       oEL j ctorList = SOME ctor /\
       oEL j rhss = SOME rhs /\
       r =
         (<| ctor := (FST ctor).name ; nfields := SND ctor ; fire := CL_RecRuleFire_plain ; rhs := rhs |> : CL_RecRule))
Proof
  Induct >> simp [CL_sumRules_def] >> gen_tac >> Cases >>
  simp [CL_sumRules_def] >> rpt strip_tac
  >- (qexistsl_tac [`0`, `h`, `h'`] >> simp [oEL_def]) >>
  first_x_assum drule >> rpt strip_tac >>
  qexists_tac `SUC j` >> simp [oEL_def] >> metis_tac []
QED

(* Lean: ConLeche.Expr.shiftFromN  Verify_Inductives_DirectGen.lean:493 *)
Definition CL_Expr_shiftFromN_def:
  (CL_Expr_shiftFromN : num -> num -> CL_Expr -> CL_Expr) (p:num) 0 (e:CL_Expr) = e /\
  (CL_Expr_shiftFromN : num -> num -> CL_Expr -> CL_Expr) (p:num) (SUC (n:num)) (e:CL_Expr) =
    CL_Expr_shiftFrom p (CL_Expr_shiftFromN p n e)
End

(* Lean: ConLeche.Expr.shiftFromN_fvar  Verify_Inductives_DirectGen.lean:499 *)
Theorem CL_Expr_shiftFromN_fvar:
  !(p:num) (n:num) (idx:num) (ty:CL_Expr).
    ?(ty':CL_Expr).
      CL_Expr_shiftFromN p n (CL_Expr_fvar idx ty) = CL_Expr_fvar (if idx < p then idx else idx + n) ty'
Proof
  gen_tac >> Induct
  >- (rpt gen_tac >> qexists_tac `ty` >> simp [CL_Expr_shiftFromN_def]) >>
  rpt gen_tac >> first_x_assum (qspecl_then [`idx`, `ty`] strip_assume_tac) >>
  rewrite_tac [CL_Expr_shiftFromN_def] >> asm_rewrite_tac [] >>
  Cases_on `idx < p`
  >- (`~(p <= idx)` by decide_tac >> qexists_tac `ty'` >> simp [CL_Expr_shiftFrom_def]) >>
  `p <= idx + n` by decide_tac >>
  qexists_tac `CL_Expr_shiftFrom p ty'` >> simp [CL_Expr_shiftFrom_def, ADD1]
QED
