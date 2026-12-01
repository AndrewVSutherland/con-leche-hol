Theory CL3_Verify_Cached_DiscC1_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Kernel_Name CLT_Kernel_CoreDefs CLT_Verify_Shift CLT3_Cached_StateC CLT3_Kernel_FEnv CLT_Kernel_Env
  CL_Verify_InferLemmas_2 CLT_Kernel_ExprOps CL_Verify_Shift_1 CL_Kernel_ExprOps_1 CL3_Verify_Cached_Grind_1
  CL3_Verify_Cached_Grind_2 CL3_Verify_Cached_Grind_3 CL3_Verify_Cached_Grind_4 CL3_Verify_Cached_Grind_5
  CL3_Verify_Cached_Grind_6 CL3_Verify_Cached_Grind_7 CL3_Verify_Cached_Grind_8 CL3_Verify_Cached_GuardsC_1
  CL3_Verify_Cached_GuardsC_2 CL3_Verify_Cached_GuardsC_3 CL3_Verify_Cached_GuardsC_4
  CL3_Verify_Cached_GuardsC_5 CL3_Kernel_CoreDefs_1 CL3_Verify_Cached_DiscC1_1 CL3_Verify_Cached_DiscC1_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.projsOf  Verify_Cached_DiscC1.lean:142 *)
Definition CL_Cached_projsOf_def:
  (CL_Cached_projsOf : CL_Name -> CL_Expr -> num list -> CL_Expr list) (TT:CL_Name) (b:CL_Expr) (l:num list) =
    MAP (\(i:num). CL_Expr_proj TT i b) l
End

(* Lean: ConLeche.Cached.projsOf_nil  Verify_Cached_DiscC1.lean:148 *)
Theorem CL_Cached_projsOf_nil:
  !(TT:CL_Name) (b:CL_Expr). CL_Cached_projsOf TT b [] = []
Proof
  simp [CL_Cached_projsOf_def]
QED

(* Lean: ConLeche.Cached.projsOf_cons  Verify_Cached_DiscC1.lean:150 *)
Theorem CL_Cached_projsOf_cons:
  !(TT:CL_Name) (b:CL_Expr) (i:num) (l:num list).
    CL_Cached_projsOf TT b (i :: l) = CL_Expr_proj TT i b :: CL_Cached_projsOf TT b l
Proof
  simp [CL_Cached_projsOf_def]
QED

(* Lean: ConLeche.Cached.etaProjs_eq  Verify_Cached_DiscC1.lean:153 *)
Theorem CL_Cached_etaProjs_eq:
  !(TT:CL_Name) (b:CL_Expr) (n:num). CL_etaProjs TT b n = CL_Cached_projsOf TT b (COUNT_LIST n)
Proof
  simp [CL_etaProjs_def, CL_Cached_projsOf_def]
QED

(* Lean: ConLeche.Cached.allWS_projsOf  Verify_Cached_DiscC1.lean:156 *)
Theorem CL_Cached_allWS_projsOf:
  !(d:num) (b:CL_Expr) (TT:CL_Name) (l:num list).
    CL_Expr_WScoped d b ==> CL_Cached_AllWS d (CL_Cached_projsOf TT b l)
Proof
  rw [CL_Cached_AllWS_def, CL_Cached_projsOf_def, MEM_MAP] >>
  simp [CL_Expr_WScoped_def]
QED

(* Lean: ConLeche.Cached.etaCtorShapeC_eq  Verify_Cached_DiscC1.lean:164 *)
Theorem CL_Cached_etaCtorShapeC_eq:
  !(env:CL_Env) (e:CL_Expr). CL_Cached_etaCtorShapeC (CL_mkFEnv env) e <=> CL_etaCtorShape env e
Proof
  metis_tac [CL_Cached_etaCtorShapeC_spec']
QED

(* Lean: ConLeche.Cached.optWS_natOpResult  Verify_Cached_DiscC1.lean:169 *)
Theorem CL_Cached_optWS_natOpResult:
  !(d:num) (c:CL_Name) (a:num) (b:num). CL_Cached_OptWS d (CL_natOpResult c a b)
Proof
  rpt gen_tac >> Cases_on `CL_natOpResult c a b` >> simp [CL_Cached_OptWS_def] >>
  drule CL_natOpResult_shape >> strip_tac >> simp [CL_Expr_WScoped_def]
QED

(* Lean: ConLeche.Cached.wscoped_piDom  Verify_Cached_DiscC1.lean:177 *)
Theorem CL_Cached_wscoped_piDom:
  !(d:num) (dom:CL_Expr) (body:CL_Expr) (acc:CL_Expr list).
    CL_Expr_WScoped d (CL_Expr_instantiateList (CL_Expr_forallE dom body) acc 0) ==>
    CL_Expr_WScoped d (CL_Expr_instantiateList dom acc 0)
Proof
  simp [CL_Expr_instantiateList_def, CL_Expr_WScoped_def]
QED

(* Lean: ConLeche.Cached.wscoped_piPeel  Verify_Cached_DiscC1.lean:186 *)
Theorem CL_Cached_wscoped_piPeel:
  !(d:num) (dom:CL_Expr) (body:CL_Expr) (a:CL_Expr) (acc:CL_Expr list).
    CL_Expr_WScoped d (CL_Expr_instantiateList (CL_Expr_forallE dom body) acc 0) ==>
    CL_Expr_WScoped d a ==>
    CL_Expr_WScoped d (CL_Expr_instantiateList body (a :: acc) 0)
Proof
  rpt gen_tac >> simp [CL_Expr_instantiateList_def, CL_Expr_WScoped_def,
                       CL_Expr_instantiateList_cons] >>
  metis_tac [CL_Expr_WScoped_instantiate1_gen]
QED
