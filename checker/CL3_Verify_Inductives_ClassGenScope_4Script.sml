Theory CL3_Verify_Inductives_ClassGenScope_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Inductives_ClassRead CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_Inductives_GenRec CLT_Kernel_Env
  CL_Kernel_Name_1 CL_Verify_InferLeaves_1 CLT_Kernel_CoreDefs CLT3_Kernel_Inductives_RecCheck
  CL_Verify_Denote_IndFrame_1 CLT_Kernel_ExprOps CLT_Verify_Shift CL3_Kernel_Inductives_GenRec_1
  CL3_Verify_Inductives_NestScope_1 CL3_Verify_Inductives_NestScope_2 CL3_Kernel_Inductives_Positivity_1
  CL3_Verify_Inductives_ClassGenScope_1 CL3_Verify_Inductives_ClassGenScope_2
  CL3_Verify_Inductives_ClassGenScope_3 CLT_Prelude
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem prefix_parts:
  !g pre. CL_ClassGen_prefixBinders g = SOME pre ==>
    ?bs. pre = MAP (CL_ClassGen_binder g) g.params ++ bs /\
         LENGTH bs = LENGTH g.slots /\
         (!s sl. oEL s g.slots = SOME sl ==>
            ?b. oEL s bs = SOME b /\
                (case sl of
                   CL_ClassSlot_motive _ =>
                     CL_ClassGen_motiveTy g
                       (LENGTH (FILTER (\i. case CL_List_getD g.slots i CL_instInhabitedClassSlot of
                          CL_ClassSlot_motive _ => T | _ => F) (COUNT_LIST s))) (g.nP + s)
                 | CL_ClassSlot_minor c CC _ =>
                     case FIND (\x:CL_ClassCtor. x.cv.name = CC) (CL_List_getD g.ctors c []) of
                        NONE => NONE
                      | SOME x => CL_ClassGen_minorTy g c x (g.nP + s)) = SOME b)
Proof
  simp [CL_ClassGen_prefixBinders_def, AllCaseEqs()] >> rpt strip_tac >>
  qexists_tac `slotBs` >> simp [] >> conj_tac
  >- (drule CL_option_mapM_length >> simp [LENGTH_COUNT_LIST]) >>
  rpt strip_tac >>
  `s < LENGTH g.slots` by fs [oEL_EQ_EL] >>
  `oEL s (COUNT_LIST (LENGTH g.slots)) = SOME s` by
    simp [oEL_EQ_EL,LENGTH_COUNT_LIST,EL_COUNT_LIST] >>
  qpat_x_assum `CL_List_mapM_opt _ _ = SOME _`
    (mp_tac o MATCH_MP CL_option_mapM_getElemQ) >>
  disch_then (qspecl_then [`s`,`s`] mp_tac) >>
  Cases_on `sl` >> simp [CL_List_getD_def,CL_Option_getD_def,AllCaseEqs()] >> metis_tac []
QED

Theorem prefix_oEL_map_left:
  k < LENGTH xs ==> oEL k (MAP f xs ++ ys) = OPTION_MAP f (oEL k xs)
Proof
  simp [oEL_THM,EL_APPEND1,EL_MAP]
QED

Theorem prefix_oEL_append_right:
  LENGTH xs <= k ==> oEL k (xs ++ ys) = oEL (k - LENGTH xs) ys
Proof
  simp [oEL_THM,EL_APPEND2,LESS_EQ_SUB_LESS]
QED

Theorem prefix_find_some:
  !xs f x. FIND f xs = SOME x ==> MEM x xs /\ f x
Proof
  Induct >> simp [FIND_thm] >> rpt gen_tac >> IF_CASES_TAC >> simp [] >> metis_tac []
QED

(* Lean: ConLeche.ClassGen.prefixBinders_scoped  Verify_Inductives_ClassGenScope.lean:488 *)
Theorem CL_ClassGen_prefixBinders_scoped:
  !(g:CL_ClassGen).
    CL_ClassGenScoped g ==>
    (!(pre:CL_Expr list).
       CL_ClassGen_prefixBinders g = SOME pre ==>
       LENGTH pre = g.nP + LENGTH g.slots /\ (!(k:num) (b:CL_Expr). oEL k pre = SOME b ==> CL_ScB k b))
Proof
  rpt strip_tac >> drule prefix_parts >> strip_tac >>
  `LENGTH g.params = g.nP` by fs [CL_ClassGenScoped_def] >>
  gvs [] >> Cases_on `k < g.nP` 
  >- (`k < LENGTH g.params` by simp [] >>
      qpat_x_assum `oEL k (MAP _ _ ++ _) = SOME b`
        (mp_tac o REWRITE_RULE [MATCH_MP prefix_oEL_map_left (ASSUME ``k < LENGTH (g:CL_ClassGen).params``)]) >>
      Cases_on `oEL k g.params` >> simp [] >> strip_tac >>
      `?ty. x = CL_Expr_fvar k ty /\ CL_ScB k ty` by
        (fs [CL_ClassGenScoped_def] >> metis_tac []) >>
      metis_tac [CL_ScB_binder]) >>
  `g.nP <= k` by fs [NOT_LESS] >>
  `g.nP + (k - g.nP) = k` by metis_tac [ADD_COMM,SUB_ADD] >>
  `LENGTH (MAP (CL_ClassGen_binder g) g.params) <= k` by simp [] >>
  `oEL (k - g.nP) bs = SOME b` by
    (qpat_x_assum `oEL k (MAP _ _ ++ _) = SOME b` mp_tac >> simp [prefix_oEL_append_right]) >>
  `k - g.nP < LENGTH g.slots` by fs [oEL_EQ_EL] >>
  `?sl. oEL (k - g.nP) g.slots = SOME sl` by simp [oEL_THM] >>
  first_x_assum (drule_then strip_assume_tac) >>
  Cases_on `sl` >> gvs [AllCaseEqs()]
  >- metis_tac [CL_ClassGen_motiveTy_scoped,LESS_EQ_ADD] >>
  drule prefix_find_some >> simp [] >> strip_tac >>
  metis_tac [CL_ClassGen_minorTy_scoped]
QED

Theorem prefix_mem_oEL:
  MEM x xs <=> ?k. oEL k xs = SOME x
Proof
  simp [MEM_EL,oEL_EQ_EL]
QED

(* Lean: ConLeche.classGenRecTy_spec  Verify_Inductives_ClassGenScope.lean:543 *)
Theorem CL_classGenRecTy_spec:
  !(g:CL_ClassGen).
    CL_ClassGenScoped g ==>
    (!(c:num) (ty:CL_Expr).
       CL_classGenRecTy g c = SOME ty ==>
       (?(ifs:CL_Expr list) (maj:CL_Expr).
          CL_ClassGen_major g c (LENGTH g.pre) = SOME (ifs, maj) /\
          LENGTH ifs = (CL_List_getD g.cls c CL_instInhabitedTargetMajor).nIdx /\
          ty =
            CL_closeTelescope (g.pre ++ MAP (CL_ClassGen_binder g) ifs ++ [maj]) 0
              (CL_Expr_mkAppN (CL_ClassGen_motVar g c)
                 (ifs ++ [CL_Expr_fvar (LENGTH g.pre + LENGTH ifs) maj])) /\
          (!(p:CL_Expr).
             MEM p (g.pre ++ MAP (CL_ClassGen_binder g) ifs ++ [maj]) ==> CL_Expr_looseBVarsBounded 0 p) /\
          CL_Expr_looseBVarsBounded 0
            (CL_Expr_mkAppN (CL_ClassGen_motVar g c) (ifs ++ [CL_Expr_fvar (LENGTH g.pre + LENGTH ifs) maj]))))
Proof
  rpt strip_tac >>
  `CL_ClassGen_prefixBinders g = SOME g.pre` by fs [CL_ClassGenScoped_def] >>
  `g.nP <= LENGTH g.pre /\ (!k b. oEL k g.pre = SOME b ==> CL_ScB k b)` by
    (drule_all CL_ClassGen_prefixBinders_scoped >> simp []) >>
  gvs [CL_classGenRecTy_def,AllCaseEqs(),pairTheory.EXISTS_PROD] >>
  rename1 `CL_ClassGen_major g c (LENGTH g.pre) = SOME (ifs,maj)` >>
  conj_tac
  >- (drule CL_ClassGen_major_inv >> strip_tac >> metis_tac [CL_Verify_openPisAtFvars_length]) >>
  drule_all CL_ClassGen_major_scoped >> strip_tac >>
  `!p. MEM p g.pre ==> CL_Expr_looseBVarsBounded 0 p` by
    (rewrite_tac [prefix_mem_oEL] >> metis_tac [CL_ScB_def]) >>
  `!x. MEM x ifs ==> CL_Expr_looseBVarsBounded 0 (CL_ClassGen_binder g x) /\
                    CL_Expr_looseBVarsBounded 0 x` by
    (rewrite_tac [prefix_mem_oEL] >> rpt strip_tac
     >- metis_tac [CL_ScB_binder,CL_ScB_def] >>
     `?ety. x = CL_Expr_fvar (LENGTH g.pre + k) ety` by metis_tac [] >>
     simp [CL_Expr_looseBVarsBounded_def]) >>
  conj_tac >- (simp [MEM_MAP] >> metis_tac [CL_ScB_def]) >>
  irule CL_looseBVarsBounded_mkAppN >>
  simp [CL_ClassGen_motVar_def,CL_ClassGen_slotVar_def,CL_Expr_looseBVarsBounded_def,MEM_APPEND] >>
  metis_tac [CL_Expr_looseBVarsBounded_def]
QED

(* Lean: ConLeche.ClassGen.motiveCount  Verify_Inductives_ClassGenScope.lean:582 *)
Definition CL_ClassGen_motiveCount_def:
  (CL_ClassGen_motiveCount : CL_ClassSlot list -> num -> num) (slots:CL_ClassSlot list) (s:num) =
    LENGTH
      (FILTER
         (\(s':num).
            case CL_List_getD slots s' CL_instInhabitedClassSlot of CL_ClassSlot_motive _ => T | _ => F)
         (COUNT_LIST s))
End

(* Lean: ConLeche.ClassGen.prefixBinders_motive  Verify_Inductives_ClassGenScope.lean:587 *)
Theorem CL_ClassGen_prefixBinders_motive:
  !(g:CL_ClassGen).
    CL_ClassGenScoped g ==>
    (!(s:num) (key:CL_ClassKey).
       oEL s g.slots = SOME (CL_ClassSlot_motive key) ==>
       (?(TT:CL_Expr).
          CL_ClassGen_motiveTy g (CL_ClassGen_motiveCount g.slots s) (g.nP + s) = SOME TT /\
          oEL (g.nP + s) g.pre = SOME TT))
Proof
  rpt strip_tac >>
  `CL_ClassGen_prefixBinders g = SOME g.pre /\ LENGTH g.params = g.nP` by
    fs [CL_ClassGenScoped_def] >>
  drule prefix_parts >> strip_tac >>
  `?b. oEL s bs = SOME b /\
       CL_ClassGen_motiveTy g (CL_ClassGen_motiveCount g.slots s) (g.nP + s) = SOME b` by
    (qpat_x_assum `!s sl. _` (qspecl_then [`s`,`CL_ClassSlot_motive key`] mp_tac) >>
     simp [CL_ClassGen_motiveCount_def]) >>
  qexists_tac `b` >> simp [] >>
  `LENGTH (MAP (CL_ClassGen_binder g) g.params) <= g.nP + s` by simp [] >>
  simp [prefix_oEL_append_right]
QED
