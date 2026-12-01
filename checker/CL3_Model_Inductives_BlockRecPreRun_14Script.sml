Theory CL3_Model_Inductives_BlockRecPreRun_14
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL_Verify_Leaves_1 CLT_Kernel_CoreDefs CLT_Kernel_Expr CL_Kernel_ExprOps_1 CL_Verify_Denote_IndFrame_1
  CLT_Kernel_ExprOps CL_Verify_Shift_2 CLT_Verify_Shift CL3_Model_Inductives_BlockRecPreRun_1
  CL3_Model_Inductives_BlockRecPreRun_2 CL3_Model_Inductives_BlockRecPreRun_3
  CL3_Model_Inductives_BlockRecPreRun_4 CL3_Model_Inductives_BlockRecPreRun_5
  CL3_Model_Inductives_BlockRecPreRun_6 CL3_Model_Inductives_BlockRecPreRun_7
  CL3_Model_Inductives_BlockRecPreRun_8 CL3_Model_Inductives_BlockRecPreRun_9
  CL3_Model_Inductives_BlockRecPreRun_10 CL3_Model_Inductives_BlockRecPreRun_11
  CL3_Model_Inductives_BlockRecPreRun_12 CL3_Model_Inductives_BlockRecPreRun_13
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem blockRuleOpenerLeaf:
  !k e d fvs body x l.
    CL_openPisAtFvars k e d = SOME (fvs, body) /\
    MEM x fvs /\ MEM l (CL_Expr_fvarLeaves (CL_Expr_fvarTypeD x)) ==>
    MEM l (CL_Expr_fvarLeaves e) \/ MEM (CL_Expr_fvar (FST l) (SND l)) fvs
Proof
  rpt strip_tac >>
  drule CL_Model_openPisAtFvars_typeLeaves >> disch_tac >>
  drule CL_Verify_openPisAtFvars_leaves >>
  disch_then (qspec_then `l` mp_tac) >> metis_tac []
QED

(* Lean: ConLeche.Model.blockRuleHclF_of  Model_Inductives_BlockRecPreRun.lean:1246 *)
Theorem CL_Model_blockRuleHclF_of:
  !(rP:num) (nF:num) (nR:num) (recTy:CL_Expr) (crest:CL_Expr) (ihTele':CL_Expr) (o1:CL_Expr) (o2:CL_Expr) (o3:CL_Expr) (fvsPref:CL_Expr list) (fvsF:CL_Expr list) (fvsIh:CL_Expr list).
    CL_openPisAtFvars rP recTy 0 = SOME (fvsPref, o1) ==>
    CL_openPisAtFvars nF crest rP = SOME (fvsF, o2) ==>
    CL_openPisAtFvars nR ihTele' (rP + nF) = SOME (fvsIh, o3) ==>
    ~CL_Expr_hasFvar recTy ==>
    (!(l:num # CL_Expr). MEM l (CL_Expr_fvarLeaves crest) ==> MEM (CL_Expr_fvar (FST l) (SND l)) fvsPref) ==>
    (!(l:num # CL_Expr).
       MEM l (CL_Expr_fvarLeaves ihTele') ==> MEM (CL_Expr_fvar (FST l) (SND l)) (fvsPref ++ fvsF)) ==>
    (!(x:CL_Expr).
       MEM x (fvsPref ++ fvsF ++ fvsIh) ==>
       (!(l:num # CL_Expr).
          MEM l (CL_Expr_fvarLeaves (CL_Expr_fvarTypeD x)) ==>
          MEM (CL_Expr_fvar (FST l) (SND l)) (fvsPref ++ fvsF ++ fvsIh)))
Proof
  rpt gen_tac >> rpt disch_tac >>
  `CL_Expr_fvarLeaves recTy = []` by metis_tac [CL_Expr_fvarLeaves_eq_nil_of_not_hasFvar] >>
  rpt gen_tac >> simp [MEM_APPEND] >> strip_tac >>
  strip_tac >>
  metis_tac [blockRuleOpenerLeaf, MEM, MEM_APPEND]
QED

(* Lean: ConLeche.Model.fvarLeaves_nil_of_wscoped_zero  Model_Inductives_BlockRecPreRun.lean:1393 *)
Theorem CL_Model_fvarLeaves_nil_of_wscoped_zero:
  !(e:CL_Expr). CL_Expr_WScoped 0 e ==> CL_Expr_fvarLeaves e = []
Proof
  rpt strip_tac >>
  drule CL_Expr_fvarLeaves_lt_of_wscoped >>
  Cases_on `CL_Expr_fvarLeaves e` >> simp [] >> qexists_tac `h` >> simp []
QED
