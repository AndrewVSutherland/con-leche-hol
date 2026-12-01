Theory CL3_Model_Inductives_GenRuleSyn_5
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT3_Kernel_Inductives_GenRec CLT3_Kernel_Inductives_ClassRead CLT_Kernel_Name CLT_Kernel_CoreDefs
  CLT_Kernel_Env CLT_Kernel_ExprOps CLT_Verify_Shift CL_Verify_Subst_1 CL3_Kernel_Inductives_GenRec_1
  CL3_Kernel_Inductives_RecCheck_1 CL3_Verify_Inductives_ClassGenMinorSyn_1
  CL3_Verify_Inductives_ClassGenScope_1 CL3_Verify_Inductives_ClassGenScope_2
  CL3_Verify_Inductives_ClassGenScope_3 CL3_Verify_Inductives_ClassGenScope_4 CL3_Verify_InferLemmas_1
  CL3_Verify_InferLemmas_2 CL3_Verify_InferLemmas_3 CL3_Verify_InferLemmas_4 CL3_Verify_InferLemmas_5
  CL3_Verify_InferLemmas_6 CL3_Verify_InferLemmas_7 CL3_Verify_InferLemmas_8 CL3_Verify_InferLemmas_9
  CL3_Verify_InferLemmas_10 CL3_Verify_InferLemmas_11 CL3_Verify_InferLemmas_12 CL3_Verify_InferLemmas_13
  CL3_Verify_InferLemmas_14 CL3_Verify_InferLemmas_15 CL3_Verify_InferLemmas_16 CL3_Verify_InferLemmas_17
  CL3_Verify_InferLemmas_18 CL3_Verify_InferLemmas_19 CL3_Verify_InferLemmas_20
  CL3_Model_Inductives_GenRuleSyn_1 CL3_Model_Inductives_GenRuleSyn_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.filterMapM_sel  Model_Inductives_GenRuleSyn.lean:219 *)
Theorem CL_Model_filterMapM_sel:
  !(f:'alpha -> 'beta option option) (sel:'alpha -> 'gamma option).
    (!(a:'alpha) (ob:'beta option). f a = SOME ob ==> (IS_SOME ob <=> IS_SOME (sel a))) ==>
    (!(L:'alpha list) (out:'beta list).
       CL_List_filterMapM_opt f L = SOME out ==>
       LENGTH out = LENGTH (CL_List_filterMap sel L) /\
       (!(l:num) (c:'gamma).
          oEL l (CL_List_filterMap sel L) = SOME c ==>
          (?(a:'alpha).
             MEM a L /\ sel a = SOME c /\ (?(v:'beta). oEL l out = SOME v /\ f a = SOME (SOME v)))))
Proof
  rpt gen_tac >> strip_tac >> Induct
  >- simp [CL_List_filterMapM_opt_def,CL_List_filterMap_def,oEL_def] >>
  gen_tac >> Cases_on ‘f h’ >> simp [CL_List_filterMapM_opt_def] >>
  rename1 ‘f h = SOME ob’ >>
  first_x_assum (qspecl_then [‘h’,‘ob’] mp_tac) >>
  Cases_on ‘ob’ >> Cases_on ‘sel h’ >>
  Cases_on ‘CL_List_filterMapM_opt f L’ >>
  gvs [CL_List_filterMap_def] >> rpt strip_tac >>
  TRY (Cases_on ‘l’ >> fs [oEL_def]) >> metis_tac[]
QED

(* Lean: ConLeche.Model.genPvars  Model_Inductives_GenRuleSyn.lean:276 *)
Definition CL_Model_genPvars_def:
  (CL_Model_genPvars : CL_ClassGen -> CL_Expr list) (g:CL_ClassGen) =
    MAP
      (\(i:num).
         if i < g.nP then CL_List_getD g.params i CL_instInhabitedExpr else CL_ClassGen_slotVar g (i - g.nP))
      (COUNT_LIST (LENGTH g.pre))
End

(* Lean: ConLeche.Model.genSlotOf  Model_Inductives_GenRuleSyn.lean:281 *)
Definition CL_Model_genSlotOf_def:
  (CL_Model_genSlotOf : CL_ClassGen -> num -> CL_Name -> num option) (g:CL_ClassGen) (c:num) (CC:CL_Name) =
    FIND
      (\(s:num).
         case CL_List_getD g.slots s CL_instInhabitedClassSlot of
           CL_ClassSlot_minor c' C' _ => c' = c /\ C' = CC
         | _ => F)
      (COUNT_LIST (LENGTH g.slots))
End

Theorem genRuleSyn_find_mem[local]:
  !ll (P:'a -> bool) s. FIND P ll = SOME s ==> MEM s ll
Proof
  Induct >> simp [FIND_thm] >> rw [] >> metis_tac []
QED

Theorem genRuleSyn_find_map[local]:
  !ll P f. FIND P (MAP f ll) = OPTION_MAP f (FIND (\x. P (f x)) ll)
Proof
  Induct >> simp [FIND_thm] >> rw []
QED

Theorem genRuleSyn_zip_slots[local]:
  !ll (d:'a).
    ZIP (COUNT_LIST (LENGTH ll),ll) =
    MAP (\i. (i,CL_List_getD ll i d)) (COUNT_LIST (LENGTH ll))
Proof
  simp [LIST_EQ_REWRITE,LENGTH_ZIP,LENGTH_COUNT_LIST,EL_MAP,EL_ZIP,
        EL_COUNT_LIST,CL_List_getD_def,CL_Option_getD_def,oEL_THM]
QED

Theorem genRuleSyn_find_slot[local]:
  !g c CC s sl.
    FIND (\q. case SND q of
                    CL_ClassSlot_minor c' C' _ => c' = c /\ C' = CC
                  | _ => F) (ZIP (COUNT_LIST (LENGTH g.slots),g.slots)) = SOME (s,sl) ==>
    CL_Model_genSlotOf g c CC = SOME s /\ s < LENGTH g.slots
Proof
  rpt gen_tac >>
  qspecl_then [‘(g:CL_ClassGen).slots’,‘CL_instInhabitedClassSlot’]
    (fn th => simp [th,genRuleSyn_find_map,GSYM CL_Model_genSlotOf_def])
    genRuleSyn_zip_slots >>
  Cases_on ‘CL_Model_genSlotOf g c CC’ >> simp [] >> strip_tac >>
  fs [CL_Model_genSlotOf_def] >> metis_tac [genRuleSyn_find_mem,MEM_COUNT_LIST]
QED

(* Lean: ConLeche.Model.classGenRule_spec  Model_Inductives_GenRuleSyn.lean:288 *)
Theorem CL_Model_classGenRule_spec:
  !(g:CL_ClassGen) (recOf:num -> CL_Name option) (rlvls:CL_Level list) (c:num) (x:CL_ClassCtor) (gen:CL_Expr).
    CL_classGenRule g recOf rlvls c x = SOME gen ==>
    (?(s:num) (fvs:CL_Expr list) (res:CL_Expr) (ws:CL_Expr list) (ihs:CL_Expr list).
       CL_Model_genSlotOf g c x.cv.name = SOME s /\
       s < LENGTH g.slots /\
       CL_openPisAtFvars x.nF x.tyD (LENGTH g.pre) = SOME (fvs, res) /\
       CL_targetPiDomsWith fvs x.tyN = SOME ws /\
       gen =
         CL_closeLams (g.pre ++ MAP (CL_ClassGen_binder g) fvs) 0
           (CL_Expr_mkAppN (CL_ClassGen_slotVar g s) (fvs ++ ihs)) /\
       LENGTH ihs = LENGTH (CL_ClassCtor_recs x) /\
       (!(l:num) (q:num # (num # num)).
          oEL l (CL_ClassCtor_recs x) = SOME q ==>
          (?(xs:CL_Expr list) (idx:CL_Expr list) (r:CL_Name) (ih:CL_Expr).
             oEL l ihs = SOME ih /\
             CL_ClassGen_ihParts g (FST (SND q)) (SND (SND q))
               (CL_List_getD ws (FST q) CL_instInhabitedExpr)
               (LENGTH g.pre + x.nF) =
               SOME (xs, idx) /\
             recOf (FST (SND q)) = SOME r /\
             ih =
               CL_closeLams (MAP (CL_ClassGen_binder g) xs) (LENGTH g.pre + x.nF)
                 (CL_Expr_mkAppN (CL_Expr_const r rlvls)
                    (CL_Model_genPvars g ++ idx ++
                       [CL_Expr_mkAppN (CL_List_getD fvs (FST q) CL_instInhabitedExpr) xs])))))
Proof
  rpt gen_tac >>
  ‘(\(q:num # CL_ClassSlot). let (_,sl) = q in
      case sl of CL_ClassSlot_minor c' C' _ => c' = c /\ C' = x.cv.name | _ => F) =
   (\q. case SND q of CL_ClassSlot_minor c' C' _ => c' = c /\ C' = x.cv.name | _ => F)’ by
    (simp [FUN_EQ_THM,FORALL_PROD]) >>
  simp [CL_classGenRule_def,LET_THM,GSYM CL_Model_genPvars_def] >>
  BasicProvers.TOP_CASE_TAC >> simp [] >>
  qmatch_asmsub_rename_tac ‘FIND _ _ = SOME slotPair’ >> PairCases_on ‘slotPair’ >> simp [] >>
  BasicProvers.TOP_CASE_TAC >> simp [] >>
  qmatch_asmsub_rename_tac ‘CL_openPisAtFvars _ _ _ = SOME openPair’ >> PairCases_on ‘openPair’ >> simp [] >>
  BasicProvers.TOP_CASE_TAC >> simp [] >>
  BasicProvers.TOP_CASE_TAC >> simp [] >> strip_tac >>
  qpat_x_assum ‘FIND _ _ = SOME _’ (mp_tac o MATCH_MP (SPEC_ALL genRuleSyn_find_slot)) >>
  strip_tac >>
  qpat_x_assum ‘CL_List_filterMapM_opt _ _ = SOME _’
    (fn th => mp_tac th >> qabbrev_tac ‘ihfn = ^(rand (rator (lhs (concl th))))’) >>
  strip_tac >>
  qabbrev_tac ‘sel = \i. case CL_List_getD x.kinds i CL_ClassField_ordinary of
                          CL_ClassField_ordinary => NONE
                        | CL_ClassField_recursive t tele => SOME (i,t,tele)’ >>
  ‘!i ob. ihfn i = SOME ob ==> (IS_SOME ob <=> IS_SOME (sel i))’ by
    (rpt gen_tac >> simp [Abbr ‘ihfn’, Abbr ‘sel’] >>
     Cases_on ‘CL_List_getD x.kinds i CL_ClassField_ordinary’ >>
     simp [AllCaseEqs(),PULL_EXISTS] >> rpt strip_tac >> gvs [] >>
     qmatch_asmsub_rename_tac ‘CL_ClassGen_ihParts _ _ _ _ _ = SOME ihPair’ >>
     PairCases_on ‘ihPair’ >> gvs [AllCaseEqs()]) >>
  drule_then drule CL_Model_filterMapM_sel >>
  ‘CL_List_filterMap sel (COUNT_LIST x.nF) = CL_ClassCtor_recs x’ by
    (simp [Abbr ‘sel’, CL_ClassCtor_recs_def] >> AP_THM_TAC >> AP_TERM_TAC >>
     simp [FUN_EQ_THM] >> gen_tac >> BasicProvers.TOP_CASE_TAC >> simp []) >>
  strip_tac >>
  qpat_x_assum ‘CL_Model_genSlotOf _ _ _ = SOME _’ (fn th =>
    qexists_tac ‘^(rand (rhs (concl th)))’ >> assume_tac th) >>
  qpat_x_assum ‘CL_List_filterMapM_opt _ _ = SOME _’ (fn th =>
    qexists_tac ‘^(rand (rhs (concl th)))’ >> assume_tac th) >>
  gvs [] >> rpt gen_tac >> disch_tac >>
  qpat_x_assum ‘!l q. oEL l (CL_ClassCtor_recs x) = SOME q ==> _’ drule >>
  strip_tac >> qpat_x_assum ‘sel _ = SOME _’ mp_tac >>
  qpat_x_assum ‘ihfn _ = SOME _’ mp_tac >>
  simp [Abbr ‘sel’, Abbr ‘ihfn’] >>
  BasicProvers.TOP_CASE_TAC >> simp [] >>
  BasicProvers.TOP_CASE_TAC >> simp [] >> qmatch_asmsub_rename_tac ‘CL_ClassGen_ihParts _ _ _ _ _ = SOME ihPair’ >> PairCases_on ‘ihPair’ >> simp [] >>
  BasicProvers.TOP_CASE_TAC >> simp [] >> rpt strip_tac >> gvs [] >> metis_tac []
QED

(* Lean: ConLeche.Model.erasedEq_fvar_inv  Model_Inductives_GenRuleSyn.lean:357 *)
Theorem CL_Model_erasedEq_fvar_inv:
  !(e:CL_Expr) (i:num) (TT:CL_Expr).
    CL_Expr_ErasedEq e (CL_Expr_fvar i TT) ==> (?(T':CL_Expr). e = CL_Expr_fvar i T')
Proof
  Cases >> simp [CL_Expr_ErasedEq_def]
QED

(* Lean: ConLeche.Model.erasedEq_const_inv  Model_Inductives_GenRuleSyn.lean:361 *)
Theorem CL_Model_erasedEq_const_inv:
  !(e:CL_Expr) (n:CL_Name) (us:CL_Level list).
    CL_Expr_ErasedEq e (CL_Expr_const n us) ==> e = CL_Expr_const n us
Proof
  Cases >> simp [CL_Expr_ErasedEq_def]
QED

(* Lean: ConLeche.Model.genPvars_scoped  Model_Inductives_GenRuleSyn.lean:368 *)
Theorem CL_Model_genPvars_scoped:
  !(g:CL_ClassGen).
    CL_ClassGenScoped g ==>
    (!(k:num) (a:CL_Expr).
       oEL k (CL_Model_genPvars g) = SOME a ==> (?(TT:CL_Expr). a = CL_Expr_fvar k TT /\ CL_ScB k TT))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >>
  simp [CL_Model_genPvars_def,oEL_EQ_EL,LENGTH_COUNT_LIST,EL_MAP,EL_COUNT_LIST] >>
  strip_tac >> Cases_on ‘k < g.nP’ >> gvs []
  >- (gvs [CL_ClassGenScoped_def] >>
      ‘k < LENGTH g.params’ by simp [] >>
      gvs [CL_List_getD_def,CL_Option_getD_def,oEL_THM] >> metis_tac []) >>
  simp [CL_ClassGen_slotVar_def,CL_ScB_def,CL_Expr_WScoped_def,
        CL_Expr_looseBVarsBounded_def] >> decide_tac
QED

(* Lean: ConLeche.Model.genPvars_length  Model_Inductives_GenRuleSyn.lean:391 *)
Theorem CL_Model_genPvars_length:
  !(g:CL_ClassGen). LENGTH (CL_Model_genPvars g) = LENGTH g.pre
Proof
  simp [CL_Model_genPvars_def,LENGTH_COUNT_LIST]
QED

Theorem genRuleSyn_app_spine[local]:
  !ass h. CL_Expr_getAppFn (CL_Expr_mkAppN h ass) = CL_Expr_getAppFn h /\
          CL_Expr_getAppArgs (CL_Expr_mkAppN h ass) = CL_Expr_getAppArgs h ++ ass
Proof
  Induct >> simp [CL_Expr_mkAppN_def,CL_Expr_getAppFn_def,
                  CL_Expr_getAppArgs_def,GSYM APPEND_ASSOC,Excl "APPEND_ASSOC"]
QED

(* Lean: ConLeche.Model.getApp_mkAppN_atom  Model_Inductives_GenRuleSyn.lean:396 *)
Theorem CL_Model_getApp_mkAppN_atom:
  !(h:CL_Expr).
    (?(i:num) (TT:CL_Expr). h = CL_Expr_fvar i TT) \/
    (?(n:CL_Name) (us:CL_Level list). h = CL_Expr_const n us) ==>
    (!(ass:CL_Expr list).
       CL_Expr_getAppFn (CL_Expr_mkAppN h ass) = h /\ CL_Expr_getAppArgs (CL_Expr_mkAppN h ass) = ass)
Proof
  rpt strip_tac >>
  gvs [genRuleSyn_app_spine,
       CL_Expr_getAppFn_def,CL_Expr_getAppArgs_def]
QED
