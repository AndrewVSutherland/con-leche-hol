Theory CL3_Verify_Inductives_ClassGenScope_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL_Verify_Shift_1 CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_ExprOps CL_Verify_Shift_2 CLT_Verify_Shift
  CLT3_Kernel_Inductives_ClassRead CLT3_Kernel_Inductives_GenRec CLT3_Kernel_Inductives_RecCheck CLT_Kernel_Env
  CLT_Kernel_CoreDefs CL3_Kernel_Inductives_RecCheck_1 CL3_Verify_Inductives_NestCallSyn_1
  CL3_Verify_Inductives_NestCallSyn_2 CL3_Kernel_Inductives_GenRec_1 CL3_Kernel_Inductives_Positivity_1
  CL3_Verify_Inductives_ClassGenScope_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.ScB.targetPiDomsWith  Verify_Inductives_ClassGenScope.lean:175 *)
Theorem CL_ScB_targetPiDomsWith:
  !(d:num) (ass:CL_Expr list) (t:CL_Expr) (ws:CL_Expr list).
    CL_targetPiDomsWith ass t = SOME ws ==>
    CL_ScB d t ==>
    (!(a:CL_Expr). MEM a ass ==> CL_ScB d a) ==>
    (!(w:CL_Expr). MEM w ws ==> CL_ScB d w)
Proof
  gen_tac >> Induct_on `ass`
  >- simp [CL_targetPiDomsWith_def] >>
  gen_tac >> Cases_on `t` >>
  simp [CL_targetPiDomsWith_def, AllCaseEqs()] >>
  rw [CL_ScB_def, CL_Expr_WScoped_def, CL_Expr_looseBVarsBounded_def] >>
  fs [CL_ScB_def] >>
  metis_tac [CL_Expr_WScoped_instantiate1_gen,
      SIMP_RULE (srw_ss()) []
        (DISCH_ALL (Q.SPECL [`e`,`0`] (UNDISCH (SPEC_ALL CL_Expr_looseBVarsBounded_instantiate1_gen))))]
QED

(* Lean: ConLeche.ScB.targetPiDomsWith_getD  Verify_Inductives_ClassGenScope.lean:203 *)
Theorem CL_ScB_targetPiDomsWith_getD:
  !(d:num) (ass:CL_Expr list) (t:CL_Expr) (ws:CL_Expr list).
    CL_targetPiDomsWith ass t = SOME ws ==>
    CL_ScB d t ==>
    (!(a:CL_Expr). MEM a ass ==> CL_ScB d a) ==>
    (!(i:num). i < LENGTH ass ==> CL_ScB d (CL_List_getD ws i CL_instInhabitedExpr))
Proof
  rpt strip_tac >>
  `LENGTH ws = LENGTH ass` by metis_tac [CL_targetPiDomsWith_length] >>
  `MEM (CL_List_getD ws i CL_instInhabitedExpr) ws` by
    (fs [CL_List_getD_def, CL_Option_getD_def, oEL_THM] >> metis_tac [MEM_EL]) >>
  metis_tac [CL_ScB_targetPiDomsWith]
QED

(* Lean: ConLeche.ClassGenScoped  Verify_Inductives_ClassGenScope.lean:216 *)
Definition CL_ClassGenScoped_def:
  CL_ClassGenScoped (g:CL_ClassGen) <=>
    LENGTH g.params = g.nP /\
    (!(i:num) (x:CL_Expr).
       oEL i g.params = SOME x ==> (?(ty:CL_Expr). x = CL_Expr_fvar i ty /\ CL_ScB i ty)) /\
    (!(c:num) (e:CL_Expr). MEM e (CL_List_getD g.cls c CL_instInhabitedTargetMajor).ds ==> CL_ScB g.nP e) /\
    (!(c:num). c < LENGTH g.cls ==> CL_ScB 0 (CL_List_getD g.formerTys c CL_instInhabitedExpr)) /\
    (!(c:num) (x:CL_ClassCtor). MEM x (CL_List_getD g.ctors c []) ==> CL_ScB g.nP x.tyN) /\
    (!(c:num) (x:CL_ClassCtor). MEM x (CL_List_getD g.ctors c []) ==> CL_ScB g.nP x.tyD) /\
    (!(s:num) (c:num) (CC:CL_Name) (ihs:(num # num) list).
       oEL s g.slots = SOME (CL_ClassSlot_minor c CC ihs) ==>
       (?(s':num).
          s' < s /\
          CL_ClassRead_motiveSlot (<| slots := g.slots ; recCls := [] |> : CL_ClassRead) c = SOME s') /\
       (!(x:CL_ClassCtor).
          MEM x (CL_List_getD g.ctors c []) ==>
          x.cv.name = CC ==>
          (!(t:num) (tele:num).
             MEM (CL_ClassField_recursive t tele) x.kinds ==>
             (?(s':num).
                s' < s /\
                CL_ClassRead_motiveSlot (<| slots := g.slots ; recCls := [] |> : CL_ClassRead) t = SOME s')))) /\
    CL_ClassGen_prefixBinders g = SOME g.pre
End

(* Lean: ConLeche.ClassRead.motiveSlot_lt  Verify_Inductives_ClassGenScope.lean:240 *)
Theorem CL_ClassRead_motiveSlot_lt:
  !(r:CL_ClassRead) (c:num) (s:num). CL_ClassRead_motiveSlot r c = SOME s ==> s < LENGTH r.slots
Proof
  rw [CL_ClassRead_motiveSlot_def] >>
  drule (prove (``!i l x. oEL i l = SOME x ==> MEM x l``,
                simp [oEL_EQ_EL, MEM_EL] >> metis_tac [])) >>
  simp [MEM_FILTER, MEM_COUNT_LIST]
QED

(* Lean: ConLeche.ClassGen.motVar_eq  Verify_Inductives_ClassGenScope.lean:247 *)
Theorem CL_ClassGen_motVar_eq:
  !(g:CL_ClassGen) (c:num) (s:num).
    CL_ClassRead_motiveSlot (<| slots := g.slots ; recCls := [] |> : CL_ClassRead) c = SOME s ==>
    CL_ClassGen_motVar g c = CL_Expr_fvar (g.nP + s) (CL_Expr_sort CL_Level_zero)
Proof
  rw [CL_ClassGen_motVar_def, CL_ClassGen_slotVar_def, CL_Option_getD_def]
QED

(* Lean: ConLeche.ClassGen.major_inv  Verify_Inductives_ClassGenScope.lean:252 *)
Theorem CL_ClassGen_major_inv:
  !(g:CL_ClassGen) (c:num) (d:num) (ifs:CL_Expr list) (maj:CL_Expr).
    CL_ClassGen_major g c d = SOME (ifs, maj) ==>
    (?(ty:CL_Expr) (body:CL_Expr).
       CL_instPisWith (CL_List_getD g.cls c CL_instInhabitedTargetMajor).ds
         (CL_List_getD g.formerTys c CL_instInhabitedExpr) =
         SOME ty /\
       CL_openPisAtFvars (CL_List_getD g.cls c CL_instInhabitedTargetMajor).nIdx ty d = SOME (ifs, body) /\
       maj =
         CL_Expr_mkAppN
           (CL_Expr_const (CL_List_getD g.cls c CL_instInhabitedTargetMajor).ind
              (CL_List_getD g.cls c CL_instInhabitedTargetMajor).lvls)
           ((CL_List_getD g.cls c CL_instInhabitedTargetMajor).ds ++ ifs))
Proof
  rpt gen_tac >> simp [CL_ClassGen_major_def] >>
  Cases_on `CL_instPisWith (CL_List_getD g.cls c CL_instInhabitedTargetMajor).ds
              (CL_List_getD g.formerTys c CL_instInhabitedExpr)` >> simp [] >>
  Cases_on `CL_openPisAtFvars (CL_List_getD g.cls c CL_instInhabitedTargetMajor).nIdx x d` >> simp [] >>
  rename1 `CL_openPisAtFvars _ _ _ = SOME p` >> PairCases_on `p` >> rw []
QED

(* Lean: ConLeche.ClassGen.major_scoped  Verify_Inductives_ClassGenScope.lean:274 *)
Theorem CL_ClassGen_major_scoped:
  !(g:CL_ClassGen).
    CL_ClassGenScoped g ==>
    (!(c:num) (d:num) (ifs:CL_Expr list) (maj:CL_Expr).
       g.nP <= d ==>
       CL_ClassGen_major g c d = SOME (ifs, maj) ==>
       (!(k:num) (x:CL_Expr).
          oEL k ifs = SOME x ==> (?(ty:CL_Expr). x = CL_Expr_fvar (d + k) ty /\ CL_ScB (d + k) ty)) /\
       CL_ScB (d + LENGTH ifs) maj)
Proof
  rpt gen_tac >> disch_tac >> rpt gen_tac >> strip_tac >> strip_tac >>
  drule CL_ClassGen_major_inv >> strip_tac >> gvs [] >>
  `!e. MEM e (CL_List_getD g.cls c CL_instInhabitedTargetMajor).ds ==> CL_ScB g.nP e`
    by (fs [CL_ClassGenScoped_def] >> metis_tac []) >>
  sg `!k x. oEL k ifs = SOME x ==> ?ty. x = CL_Expr_fvar (d + k) ty /\ CL_ScB (d + k) ty`
  >- (Cases_on `c < LENGTH g.cls`
      >- (`CL_ScB d (CL_List_getD g.formerTys c CL_instInhabitedExpr)` by
            (irule CL_ScB_mono >> qexists_tac `0` >> fs [CL_ClassGenScoped_def] >> metis_tac []) >>
          `CL_ScB d ty` by metis_tac [CL_ScB_of_instPisWith, CL_ScB_mono] >>
          drule_all CL_ScB_openPis >> simp []) >>
      `CL_List_getD g.cls c CL_instInhabitedTargetMajor = CL_instInhabitedTargetMajor` by
        simp [CL_List_getD_def, CL_Option_getD_def, oEL_THM] >>
      fs [CL_instInhabitedTargetMajor_def, CL_openPisAtFvars_def, oEL_def]) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  irule CL_ScB_mkAppN >> simp [CL_ScB_const, MEM_APPEND] >>
  gen_tac >> strip_tac
  >- (irule CL_ScB_mono >> qexists_tac `g.nP` >>
      conj_tac >- numLib.DECIDE_TAC >> metis_tac []) >>
  qpat_x_assum `MEM e ifs` (mp_tac o REWRITE_RULE [MEM_EL]) >>
  disch_then (qx_choose_then `n` strip_assume_tac) >>
  `oEL n ifs = SOME x` by simp [oEL_EQ_EL] >>
  qpat_x_assum `!k x. oEL k ifs = SOME x ==> _`
    (qspecl_then [`n`, `x`] mp_tac) >> simp [] >>
  strip_tac >> gvs [] >> irule CL_ScB_fvar >> simp []
QED

(* Lean: ConLeche.ClassGen.motiveTy_scoped  Verify_Inductives_ClassGenScope.lean:305 *)
Theorem CL_ClassGen_motiveTy_scoped:
  !(g:CL_ClassGen).
    CL_ClassGenScoped g ==>
    (!(c:num) (d:num) (TT:CL_Expr). g.nP <= d ==> CL_ClassGen_motiveTy g c d = SOME TT ==> CL_ScB d TT)
Proof
  rpt gen_tac >> disch_tac >> rpt gen_tac >> strip_tac >>
  simp [CL_ClassGen_motiveTy_def] >> Cases_on `CL_ClassGen_major g c d` >> simp [] >>
  PairCases_on `x` >> simp [] >> strip_tac >> gvs [] >>
  drule_all CL_ClassGen_major_scoped >> strip_tac >>
  irule CL_ScB_of_closeTelescope >>
  simp [CL_ScB_def, CL_Expr_WScoped_def, CL_Expr_looseBVarsBounded_def] >>
  fs [CL_ScB_def] >>
  rpt gen_tac >> simp [oEL_EQ_EL, EL_MAP] >> strip_tac >>
  qpat_x_assum `!k x. oEL k x0 = SOME x ==> _`
    (qspecl_then [`k`, `EL k x0`] mp_tac) >>
  simp [oEL_EQ_EL] >>
  metis_tac [REWRITE_RULE [CL_ScB_def] CL_ScB_classBinder]
QED

(* Lean: ConLeche.getD_mem_of_lt  Verify_Inductives_ClassGenScope.lean:331 *)
Theorem CL_getD_mem_of_lt:
  !(L:'alpha list) (n:num). n < LENGTH L ==> (!(d:'alpha). MEM (CL_List_getD L n d) L)
Proof
  rw [CL_List_getD_def, CL_Option_getD_def, oEL_THM] >> metis_tac [MEM_EL]
QED

(* Lean: ConLeche.ClassField.mem_of_getD  Verify_Inductives_ClassGenScope.lean:336 *)
Theorem CL_ClassField_mem_of_getD:
  !(ks:CL_ClassField list) (i:num) (t:num) (tele:num).
    CL_List_getD ks i CL_ClassField_ordinary = CL_ClassField_recursive t tele ==>
    MEM (CL_ClassField_recursive t tele) ks
Proof
  rw [CL_List_getD_def, CL_Option_getD_def, oEL_THM] >>
  fs [AllCaseEqs()] >> metis_tac [MEM_EL]
QED

Theorem MEM_CL_filterMap[local]:
  !ls f x. MEM x (CL_List_filterMap f ls) <=> ?y. MEM y ls /\ f y = SOME x
Proof
  Induct >> simp [CL_List_filterMap_def, RIGHT_AND_OVER_OR, EXISTS_OR_THM] >>
  rpt gen_tac >> Cases_on `f h` >> simp [EQ_SYM_EQ]
QED

(* Lean: ConLeche.ClassGen.recs_mem  Verify_Inductives_ClassGenScope.lean:347 *)
Theorem CL_ClassGen_recs_mem:
  !(x:CL_ClassCtor) (i:num) (t:num) (tele:num).
    MEM (i, (t, tele))
      (CL_List_filterMap
         (\(i1:num).
            case CL_List_getD x.kinds i1 CL_ClassField_ordinary of
              CL_ClassField_recursive t1 tele1 => SOME (i1, (t1, tele1))
            | CL_ClassField_ordinary => NONE)
         (COUNT_LIST x.nF)) ==>
    i < x.nF /\ CL_List_getD x.kinds i CL_ClassField_ordinary = CL_ClassField_recursive t tele
Proof
  simp [MEM_CL_filterMap, MEM_COUNT_LIST] >>
  rpt gen_tac >> disch_then (qx_choose_then `j` strip_assume_tac) >>
  Cases_on `CL_List_getD x.kinds j CL_ClassField_ordinary` >> gvs []
QED

(* Lean: ConLeche.ClassGen.ihParts_scoped  Verify_Inductives_ClassGenScope.lean:364 *)
Theorem CL_ClassGen_ihParts_scoped:
  !(g:CL_ClassGen) (t:num) (tele:num) (d:num) (e:num) (w:CL_Expr) (xs:CL_Expr list) (idx:CL_Expr list).
    CL_ScB d w ==>
    d <= e ==>
    CL_ClassGen_ihParts g t tele w e = SOME (xs, idx) ==>
    LENGTH xs = tele /\
    (!(k:num) (x:CL_Expr).
       oEL k xs = SOME x ==> (?(ty:CL_Expr). x = CL_Expr_fvar (e + k) ty /\ CL_ScB (e + k) ty)) /\
    (!(a:CL_Expr). MEM a idx ==> CL_ScB (e + tele) a)
Proof
  rpt gen_tac >> strip_tac >> strip_tac >>
  simp [CL_ClassGen_ihParts_def] >>
  Cases_on `CL_openPisAtFvars tele w e` >> simp [] >>
  PairCases_on `x` >> simp [] >> strip_tac >> gvs [] >>
  `CL_ScB e w` by metis_tac [CL_ScB_mono] >>
  drule_all CL_ScB_openPis >> strip_tac >>
  metis_tac [CL_ScB_getAppArgs, MEM_DROP_IMP]
QED
