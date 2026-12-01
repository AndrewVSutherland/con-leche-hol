Theory CL3_Verify_Inductives_GenRecScoped_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Prelude CLT_Prelude CLT3_Kernel_Error CLT3_Kernel_Inductives_ClassRead CLT3_Kernel_Name CLT_Kernel_Name CL_Kernel_Name_1
  CLT3_Kernel_Inductives_GenRec CLT3_Kernel_Inductives_BlockShape CLT_Kernel_Expr
  CLT3_Kernel_Inductives_FieldTele CL_Kernel_ExprOps_1 CL3_Kernel_Inductives_Positivity_1
  CL3_Kernel_Inductives_GenRec_1 CL3_Verify_ExceptBind_1 CL3_Verify_Inductives_GenRecScoped_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem cl_scoped_filterMap_mem[local]:
  !xs f a b. MEM a xs /\ f a = SOME b ==> MEM b (CL_List_filterMap f xs)
Proof
  Induct >- simp [] >> rpt gen_tac >> simp [MEM] >> strip_tac
  >- gvs [CL_List_filterMap_def] >>
  `MEM b (CL_List_filterMap f xs)` by metis_tac [] >>
  Cases_on `f h` >> simp [CL_List_filterMap_def]
QED

(* Lean: ConLeche.classMinorSlot_unique  Verify_Inductives_GenRecScoped.lean:294 *)
Theorem CL_classMinorSlot_unique:
  !(rd:CL_ClassRead) (c:num) (CC:CL_Name) (s':num) (ihs':(num # num) list).
    CL_classMinorSlot_CheckM rd c CC = CL_Except_ok (s', ihs') ==>
    (!(s:num) (ihs:(num # num) list).
       oEL s rd.slots = SOME (CL_ClassSlot_minor c CC ihs) ==> s = s' /\ ihs = ihs')
Proof
  rpt strip_tac >>
  `MEM (s,ihs)
     (CL_List_filterMap
       (\j. case oEL j rd.slots of
             SOME (CL_ClassSlot_minor d C0 js) =>
               if d = c /\ C0 = CC then SOME (j,js) else NONE
           | _ => NONE)
       (COUNT_LIST (LENGTH rd.slots)))` by
    (irule cl_scoped_filterMap_mem >> qexists_tac `s` >>
     simp [MEM_COUNT_LIST] >> fs [oEL_EQ_EL]) >>
  gvs [CL_classMinorSlot_CheckM_def, LET_THM, AllCaseEqs ()]
QED

(* Lean: ConLeche.classFieldsOf_rec  Verify_Inductives_GenRecScoped.lean:311 *)
Theorem CL_classFieldsOf_rec:
  !(p:CL_BlockShape) (ctor:CL_Name) (ihs:(num # num) list) (i:num) (fvs:CL_Expr list) (ks:CL_ClassField list).
    CL_classFieldsOf_CheckM p ctor ihs i fvs = CL_Except_ok ks ==>
    (!(t:num) (tele:num). MEM (CL_ClassField_recursive t tele) ks ==> (?(f:num). MEM (f, t) ihs))
Proof
  rpt gen_tac >> qid_spec_tac `ks` >> qid_spec_tac `i` >> Induct_on `fvs` >-
    simp [CL_classFieldsOf_CheckM_def] >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >>
  `!a b. FILTER (\x:num # num. FST x = i) ihs = [(a,b)] ==> MEM (a,b) ihs` by
    (rpt strip_tac >>
     `MEM (a,b) (FILTER (\x:num # num. FST x = i) ihs)` by simp [] >>
     fs [MEM_FILTER]) >>
  Cases_on `CL_Expr_nestOcc (CL_BlockShape_memberNames p) 0 0 (CL_Expr_fvarTypeD h)` >>
  Cases_on `FILTER (\x:num # num. FST x = i) ihs` >>
  TRY (rename1 `FILTER _ _ = x::xs` >> Cases_on `xs` >> TRY (PairCases_on `x`)) >>
  qpat_x_assum `CL_classFieldsOf_CheckM _ _ _ _ (_::_) = _` mp_tac >>
  simp [Once CL_classFieldsOf_CheckM_def, LET_THM, CL_Except_bind_ok] >>
  rw [] >> gvs [MEM] >> metis_tac []
QED
