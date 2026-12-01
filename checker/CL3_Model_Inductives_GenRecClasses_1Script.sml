Theory CL3_Model_Inductives_GenRecClasses_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Inductives_ClassRead CLT_Kernel_Name CLT_Kernel_CoreDefs CLT_Kernel_Expr CLT_Kernel_Env
  CLT3_Kernel_Inductives_BlockShape CLT_Kernel_ExprOps CL3_Verify_Inductives_NestScope_1
  CL3_Verify_Inductives_NestScope_2 CL3_Kernel_Inductives_ClassRead_1 CLT3_Prelude
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.range_filter_getElem?_length  Model_Inductives_GenRecClasses.lean:42 *)
Theorem CL_range_filter_getElemQ_length:
  !(q:'alpha option -> bool) (l:'alpha list).
    LENGTH (FILTER (\(s:num). q (oEL s l)) (COUNT_LIST (LENGTH l))) =
      LENGTH (FILTER (\(a:'alpha). q (SOME a)) l)
Proof
  gen_tac >> Induct >> simp [COUNT_LIST_def, FILTER_MAP, o_DEF, oEL_def] >>
  rw []
QED

(* Lean: ConLeche.classRead_motPos_length  Model_Inductives_GenRecClasses.lean:61 *)
Theorem CL_classRead_motPos_length:
  !(slots:CL_ClassSlot list).
    LENGTH
      (FILTER (\(s:num). case oEL s slots of SOME (CL_ClassSlot_motive _) => T | _ => F)
         (COUNT_LIST (LENGTH slots))) =
      LENGTH (CL_ClassRead_classes (<| slots := slots ; recCls := [] |> : CL_ClassRead))
Proof
  simp [CL_range_filter_getElemQ_length, CL_ClassRead_classes_def] >>
  Induct >> simp [CL_List_filterMap_def] >> Cases >> simp []
QED

Theorem CL_genRecClasses_findIdx_go_bound[local]:
  !(p:'a -> bool) xs i c.
    CL_List_findIdxQ_go p xs i = SOME c ==> c < i + LENGTH xs
Proof
  gen_tac >> Induct >> simp [CL_List_findIdxQ_go_def] >>
  rw [] >> res_tac >> decide_tac
QED

Theorem CL_genRecClasses_classOfMotiveVar_bound[local]:
  !nP motPos p c.
    CL_classOfMotiveVar nP motPos p = SOME c ==> c < LENGTH motPos
Proof
  rw [CL_classOfMotiveVar_def, CL_List_findIdxQ_def] >>
  drule CL_genRecClasses_findIdx_go_bound >> simp []
QED

Theorem CL_genRecClasses_mapM_mem[local]:
  !(f:'a -> 'b option) xs ys.
    CL_List_mapM_opt f xs = SOME ys ==>
    !y. MEM y ys ==> ?x. MEM x xs /\ f x = SOME y
Proof
  gen_tac >> Induct >> simp [CL_List_mapM_opt_def, AllCaseEqs()] >>
  rw [] >> gvs [] >> metis_tac []
QED

(* Lean: ConLeche.classRead_recCls_lt  Model_Inductives_GenRecClasses.lean:77 *)
Theorem CL_classRead_recCls_lt:
  !(nP:num) (nPc:CL_Name -> num) (recs:CL_RecShape list) (rd:CL_ClassRead).
    CL_classRead nP nPc recs = SOME rd ==>
    (!(c:num). MEM c rd.recCls ==> c < LENGTH (CL_ClassRead_classes rd))
Proof
  rpt gen_tac >> simp [CL_classRead_def, AllCaseEqs(), pairTheory.UNCURRY] >>
  rpt strip_tac >> gvs [] >>
  drule CL_genRecClasses_mapM_mem >> disch_then (qspec_then `c` mp_tac) >>
  simp [] >> strip_tac >>
  qpat_x_assum `_ = SOME c` mp_tac >>
  simp [AllCaseEqs(), pairTheory.UNCURRY] >> strip_tac >>
  drule CL_genRecClasses_classOfMotiveVar_bound >>
  REWRITE_TAC [CL_classRead_motPos_length, CL_ClassRead_classes_def] >> simp []
QED
