Theory CL3_Model_Inductives_GenRecRules_15
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_Env CLT_Verify_Denote_Lemmas CLT_Verify_Denote
  CLT3_Kernel_Inductives_GenRec CLT3_Kernel_Inductives_ClassRead CLT3_Kernel_Inductives_RecCheck
  CLT_Kernel_ExprOps CL3_Model_Inductives_GenRecAssembly_1 CL3_Model_Inductives_GenRuleFree_1
  CL3_Model_Inductives_GenRuleFree_2 CL3_Model_Inductives_GenRuleFree_3 CL3_Model_Inductives_GenRuleSyn_1
  CL3_Model_Inductives_GenRuleSyn_3 CL3_Model_Inductives_GenRuleSyn_5 CL3_Model_Inductives_GenRuleSyn_6
  CL3_Verify_Inductives_ClassGenMinorSyn_1 CL3_Model_Inductives_GenRecRules_1
  CL3_Model_Inductives_GenRecRules_3 CL3_Model_Inductives_GenRecRules_5 CL3_Model_Inductives_GenRecRules_7
  CL3_Model_Inductives_GenRecRules_9 CL3_Model_Inductives_GenRecRules_11 CL3_Model_Inductives_GenRecRules_13
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.denoteSpine_some  Model_Inductives_GenRecRules.lean:851 *)
Theorem CL_Model_denoteSpine_some:
  !(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (env:CL_Env) (phi:CL_Name -> num) (d:num) (ass:CL_Expr list) (vs:CL_Term_Term list).
    CL_Verify_DenoteSpine acval env phi d ass vs ==>
    (!(a:CL_Expr). MEM a ass ==> (?(v:CL_Term_Term). CL_Verify_denote acval env phi d a = SOME v))
Proof
  rpt gen_tac >>
  Induct_on ‘CL_Verify_DenoteSpine’ >> rw [] >> gvs [] >> metis_tac []
QED

(* Lean: ConLeche.Model.GenIhFree  Model_Inductives_GenRecRules.lean:861 *)
Definition CL_Model_GenIhFree_def:
  (CL_Model_GenIhFree : CL_Env -> (CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list -> CL_ClassGen -> CL_ClassRead -> num -> num -> bool)
    (env:CL_Env)
    (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list)
    (g:CL_ClassGen)
    (rd:CL_ClassRead)
    (c:num)
    (j:num) <=>
    !(l:num).
      l < LENGTH (CL_ClassCtor_recs (CL_Model_genCtorAt g rd c j)) ==>
      (!(bl:CL_Expr list) (call:CL_Expr).
         CL_Model_openLamsM
           (SND (SND (CL_List_getD (CL_ClassCtor_recs (CL_Model_genCtorAt g rd c j)) l (0, (0, 0)))))
           (CL_List_getD (CL_Model_genRuleArgs out (LENGTH g.pre + (CL_Model_genCtorAt g rd c j).nF) c j)
              ((CL_Model_genCtorAt g rd c j).nF + l)
              CL_instInhabitedExpr)
           (LENGTH g.pre + (CL_Model_genCtorAt g rd c j).nF) =
           SOME (bl, call) ==>
         (!(b:CL_Expr). MEM b bl ==> CL_Model_CBNF env b) /\
         (!(e:CL_Expr). MEM e (DROP (LENGTH g.pre) (CL_Expr_getAppArgs call)) ==> CL_Model_CBNF env e))
End
