Theory CL3_Model_Inductives_StructEntryKit_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Kernel_Name CL_Kernel_CoreDefs_1 CLT_Kernel_ExprOps CL3_Model_Inductives_StructEntryKit_1
  CL3_Model_Inductives_StructEntryKit_2 CL3_Model_Inductives_StructEntryKit_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.fvarLeaves_instantiate1_of_not_hasLooseBVar  Model_Inductives_StructEntryKit.lean:498 *)
Theorem CL_Model_fvarLeaves_instantiate1_of_not_hasLooseBVar:
  !(e:CL_Expr) (v:CL_Expr) (k:num).
    ~CL_Expr_hasLooseBVar k e ==>
    (!(l:num # CL_Expr).
       MEM l (CL_Expr_fvarLeaves (CL_Expr_instantiate1 e v k)) ==> MEM l (CL_Expr_fvarLeaves e))
Proof
  Induct >>
  simp [CL_Expr_hasLooseBVar_def, CL_Expr_instantiate1_def,
        CL_Expr_fvarLeaves_def, MEM_APPEND] >>
  rpt strip_tac >>
  TRY (gvs [COND_RAND, COND_RATOR, CL_Expr_fvarLeaves_def] >> NO_TAC) >>
  metis_tac []
QED

(* Lean: ConLeche.Model.fvar_hasLooseBVar  Model_Inductives_StructEntryKit.lean:550 *)
Theorem CL_Model_fvar_hasLooseBVar:
  !(idx:num) (ty:CL_Expr) (i:num). ~CL_Expr_hasLooseBVar i (CL_Expr_fvar idx ty)
Proof
  simp [CL_Expr_hasLooseBVar_def]
QED
