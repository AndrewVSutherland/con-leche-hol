Theory CL3_Model_Inductives_GenNodeList_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Prelude CLT3_Kernel_Inductives_ClassRead CLT_Kernel_Name CLT_Kernel_Expr CLT3_Kernel_Inductives_Positivity
  CLT3_Kernel_Inductives_RecCheck CLT3_Kernel_Error CLT_Kernel_Level CLT3_Kernel_Inductives_BlockShape
  CLT3_Kernel_Env CLT_Kernel_Basis_Names CLT_Kernel_ExprOps CLT3_Kernel_FEnv CLT3_Kernel_ExprOps CLT_Kernel_Env
  CL3_Kernel_Inductives_Positivity_1 CL3_Kernel_Inductives_GenRec_1 CL3_Kernel_Inductives_RecCheck_1
  CL3_Verify_Inductives_GenRecRun_1 CL3_Verify_Inductives_GenRecRun_2 CL3_Verify_Inductives_GenRecRun_3
  CL3_Verify_Inductives_GenRecRun_4 CL3_Verify_Inductives_GenRecRun_5 CL3_Verify_Inductives_GenRecRun_6
  CL3_Verify_Inductives_GenRecRun_7 CL3_Verify_Inductives_GenRecRun_8 CL3_Kernel_CheckerBase_1
  CL3_Verify_Inductives_RecCheckRun_1 CL3_Verify_Inductives_RecCheckRun_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem gennodelist_filterMap_append[local]:
  !xs ys f. CL_List_filterMap f (xs ++ ys) =
            CL_List_filterMap f xs ++ CL_List_filterMap f ys
Proof
  Induct >> simp [CL_List_filterMap_def] >> rpt gen_tac >>
  Cases_on `f h` >> simp []
QED

Theorem gennodelist_filter_congr[local]:
  !xs P Q. (!i. MEM i xs ==> (P i = Q i)) ==> FILTER P xs = FILTER Q xs
Proof
  Induct >> simp [] >> metis_tac []
QED

Theorem gennodelist_motive_count[local]:
  !slots.
    LENGTH (FILTER (\s. case oEL s slots of SOME (CL_ClassSlot_motive _) => T | _ => F)
                   (COUNT_LIST (LENGTH slots))) =
    LENGTH (CL_List_filterMap (\x. case x of CL_ClassSlot_motive k => SOME k | _ => NONE) slots)
Proof
  ho_match_mp_tac SNOC_INDUCT >>
  conj_tac >- simp [COUNT_LIST_def, CL_List_filterMap_def] >>
  rpt strip_tac >>
  simp [LENGTH_SNOC, COUNT_LIST_SNOC, SNOC_APPEND, FILTER_APPEND,
        gennodelist_filterMap_append] >>
  rename1 `slots ++ [a]` >>
  `FILTER (\s. case oEL s (slots ++ [a]) of SOME (CL_ClassSlot_motive _) => T | _ => F)
          (COUNT_LIST (LENGTH slots)) =
   FILTER (\s. case oEL s slots of SOME (CL_ClassSlot_motive _) => T | _ => F)
          (COUNT_LIST (LENGTH slots))` by
    (irule gennodelist_filter_congr >> simp [MEM_COUNT_LIST, oEL_THM, EL_APPEND_EQN]) >>
  Cases_on `a` >>
  fs [oEL_THM, EL_APPEND_EQN, CL_List_filterMap_def]
QED

(* Lean: ConLeche.Model.motiveSlot_lt_classes  Model_Inductives_GenNodeList.lean:51 *)
Theorem CL_Model_motiveSlot_lt_classes:
  !(slots:CL_ClassSlot list) (c:num) (s:num).
    CL_ClassRead_motiveSlot (<| slots := slots ; recCls := [] |> : CL_ClassRead) c = SOME s ==>
    c < LENGTH (CL_ClassRead_classes (<| slots := slots ; recCls := [] |> : CL_ClassRead))
Proof
  simp [CL_ClassRead_motiveSlot_def, CL_ClassRead_classes_def, oEL_EQ_EL,
        gennodelist_motive_count]
QED

Theorem gennodelist_filterMap_mem[local]:
  !xs f s. MEM s (CL_List_filterMap f xs) <=> ?x. MEM x xs /\ f x = SOME s
Proof
  Induct >- simp [CL_List_filterMap_def] >>
  rpt gen_tac >> Cases_on `f h` >>
  simp [CL_List_filterMap_def, RIGHT_AND_OVER_OR, EXISTS_OR_THM] >>
  CONV_TAC (LAND_CONV (LAND_CONV (REWR_CONV EQ_SYM_EQ))) >> REFL_TAC
QED

(* Lean: ConLeche.Model.mem_classSeeds'  Model_Inductives_GenNodeList.lean:87 *)
Theorem CL_Model_mem_classSeeds':
  !(ctx:CL_NestCtx) (holes:CL_Expr list) (Ms:CL_TargetMajor list) (s:CL_NestKey # num).
    MEM s (CL_classSeeds ctx holes Ms) ==>
    (?(M:CL_TargetMajor).
       MEM M Ms /\ M.member = NONE /\ s = CL_nestSeedOf ctx holes M.ind M.lvls M.ds M.nPc)
Proof
  simp [CL_classSeeds_def, gennodelist_filterMap_mem] >>
  rpt gen_tac >> disch_then (qx_choose_then `m` strip_assume_tac) >>
  qexists_tac `m` >> Cases_on `m.member` >> gvs []
QED

(* Lean: ConLeche.Model.classSeeds_mem'  Model_Inductives_GenNodeList.lean:97 *)
Theorem CL_Model_classSeeds_mem':
  !(ctx:CL_NestCtx) (holes:CL_Expr list) (Ms:CL_TargetMajor list) (M:CL_TargetMajor).
    MEM M Ms ==>
    M.member = NONE ==>
    MEM (CL_nestSeedOf ctx holes M.ind M.lvls M.ds M.nPc) (CL_classSeeds ctx holes Ms)
Proof
  simp [CL_classSeeds_def, gennodelist_filterMap_mem] >>
  rpt strip_tac >> qexists_tac `M` >> simp []
QED

(* Lean: ConLeche.ClassMajorRun.outside_of  Model_Inductives_GenNodeList.lean:103 *)
Theorem CL_ClassMajorRun_outside_of:
  !(mode:CL_CheckMode) (FF:num) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(p:CL_BlockShape) (pfvs:CL_Expr list) (key:CL_ClassKey) (M:CL_TargetMajor) CC.
       CL_ClassMajorRun mode FF fe p pfvs key M CC ==>
       M.member = NONE ==>
       (?(sI:CL_Level).
          CL_List_findIdxQ (\(x:CL_Name). x = M.ind) (CL_BlockShape_memberNames p) = NONE /\
          M.ind <> CL_quotName /\
          CL_targetCtorsOf fe M.ind = SOME (M.nPc, M.ctors) /\
          LENGTH M.ds = M.nPc /\
          (!(x:CL_Expr). MEM x M.ds ==> CL_Expr_bvarB x = 0 /\ CL_Expr_fvarB x <= p.nP) /\
          CL_targetOutsideInst_CheckM (CL_fueledOps mode FF) fe M.ind M.lvls M.ds =
            CL_Except_ok (M.nIdx, sI) /\
          M.pfvs = pfvs))
Proof
  rw [CL_ClassMajorRun_def] >>
  drule CL_targetMajorOf_run >> strip_tac >>
  drule_all CL_TargetMajorRun_outside_facts >>
  disch_then (qx_choose_then `sI` strip_assume_tac) >>
  qexists_tac `sI` >> simp []
QED

(* Lean: ConLeche.ClassMajorRun.pfvs_eq  Model_Inductives_GenNodeList.lean:119 *)
Theorem CL_ClassMajorRun_pfvs_eq:
  !(mode:CL_CheckMode) (FF:num) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(p:CL_BlockShape) (pfvs:CL_Expr list) (key:CL_ClassKey) (M:CL_TargetMajor) CC.
       CL_ClassMajorRun mode FF fe p pfvs key M CC ==> M.pfvs = pfvs)
Proof
  rw [CL_ClassMajorRun_def] >> drule CL_targetMajorOf_run >> simp []
QED
