Theory CL3_Rules_Derived_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Kernel_ExprOps CLT_Kernel_Name CLT_Kernel_CoreDefs CLT_Rules_Rel CLT_Kernel_Env CLT_Kernel_Basis_Names
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Rules.Expr.mkAppN_append_one'  Rules_Derived.lean:25 *)
Theorem CL_Rules_Expr_mkAppN_append_one':
  !(f:CL_Expr) (l:CL_Expr list) (a:CL_Expr).
    CL_Expr_mkAppN f (l ++ [a]) = CL_Expr_app (CL_Expr_mkAppN f l) a
Proof
  Induct_on `l` >> simp [CL_Expr_mkAppN_def]
QED

(* Lean: ConLeche.Rules.Expr.mkAppN_getApp'  Rules_Derived.lean:31 *)
Theorem CL_Rules_Expr_mkAppN_getApp':
  !(e:CL_Expr). CL_Expr_mkAppN (CL_Expr_getAppFn e) (CL_Expr_getAppArgs e) = e
Proof
  Induct >> simp [CL_Expr_getAppFn_def, CL_Expr_getAppArgs_def,
                  CL_Expr_mkAppN_def, CL_Rules_Expr_mkAppN_append_one']
QED

(* Lean: ConLeche.Rules.Red.strLitWhnf  Rules_Derived.lean:42 *)
Theorem CL_Rules_Red_strLitWhnf:
  !(env:CL_Env) (d:num) (s:CL_String) (e':CL_Expr).
    CL_strLitStored env ==>
    CL_Rules_Red env d (CL_strLitToConstructor s) e' ==>
    CL_Rules_Red env d (CL_Expr_lit (CL_Literal_strVal s)) e'
Proof
  metis_tac [CL_Rules_Red_trans, CL_Rules_Red_strLit]
QED

(* Lean: ConLeche.Rules.Red.litToCtorIfNat  Rules_Derived.lean:51 *)
Theorem CL_Rules_Red_litToCtorIfNat:
  !(env:CL_Env) (d:num) (e:CL_Expr). CL_Rules_Red env d e (CL_litToCtorIfNat env e)
Proof
  Cases_on `e` >> simp [CL_litToCtorIfNat_def, CL_Rules_Red_refl] >>
  rename1 `CL_Expr_lit lit` >> Cases_on `lit` >>
  simp [CL_litToCtorIfNat_def, CL_Rules_Red_refl] >>
  rw [] >> metis_tac [CL_Rules_Red_natLit, CL_Rules_Red_refl]
QED

(* Lean: ConLeche.Rules.DefEq.redR  Rules_Derived.lean:73 *)
Theorem CL_Rules_DefEq_redR:
  !(env:CL_Env) (d:num) (a:CL_Expr) (b:CL_Expr) (b':CL_Expr).
    CL_Rules_Red env d b b' ==> CL_Rules_DefEq env d a b' ==> CL_Rules_DefEq env d a b
Proof
  metis_tac [CL_Rules_DefEq_symm, CL_Rules_DefEq_redL]
QED

(* Lean: ConLeche.Rules.DefEq.redBoth  Rules_Derived.lean:79 *)
Theorem CL_Rules_DefEq_redBoth:
  !(env:CL_Env) (d:num) (a:CL_Expr) (a':CL_Expr) (b:CL_Expr) (b':CL_Expr).
    CL_Rules_Red env d a a' ==>
    CL_Rules_Red env d b b' ==>
    CL_Rules_DefEq env d a' b' ==>
    CL_Rules_DefEq env d a b
Proof
  metis_tac [CL_Rules_DefEq_redL, CL_Rules_DefEq_redR]
QED

(* Lean: ConLeche.Rules.DefEq.natZeroR  Rules_Derived.lean:85 *)
Theorem CL_Rules_DefEq_natZeroR:
  !(env:CL_Env) (d:num).
    CL_Rules_DefEq env d (CL_Expr_const CL_natZeroName []) (CL_Expr_lit (CL_Literal_natVal 0))
Proof
  metis_tac [CL_Rules_DefEq_symm, CL_Rules_DefEq_natZero]
QED

(* Lean: ConLeche.Rules.DefEq.natSuccR  Rules_Derived.lean:90 *)
Theorem CL_Rules_DefEq_natSuccR:
  !(env:CL_Env) (d:num) (k:num) (x:CL_Expr).
    CL_Rules_DefEq env d x (CL_Expr_lit (CL_Literal_natVal k)) ==>
    CL_Rules_DefEq env d (CL_Expr_app (CL_Expr_const CL_natSuccName []) x)
      (CL_Expr_lit (CL_Literal_natVal (k + 1)))
Proof
  rpt strip_tac >> irule CL_Rules_DefEq_symm >>
  irule CL_Rules_DefEq_natSucc >> irule CL_Rules_DefEq_symm >>
  first_assum ACCEPT_TAC
QED

(* Lean: ConLeche.Rules.DefEq.strLitL  Rules_Derived.lean:97 *)
Theorem CL_Rules_DefEq_strLitL:
  !(env:CL_Env) (d:num) (s:CL_String) (b:CL_Expr).
    CL_strLitStored env ==>
    CL_Rules_DefEq env d (CL_strLitToConstructor s) b ==>
    CL_Rules_DefEq env d (CL_Expr_lit (CL_Literal_strVal s)) b
Proof
  metis_tac [CL_Rules_DefEq_redL, CL_Rules_Red_strLit]
QED

(* Lean: ConLeche.Rules.DefEq.strLitR  Rules_Derived.lean:105 *)
Theorem CL_Rules_DefEq_strLitR:
  !(env:CL_Env) (d:num) (s:CL_String) (a:CL_Expr).
    CL_strLitStored env ==>
    CL_Rules_DefEq env d a (CL_strLitToConstructor s) ==>
    CL_Rules_DefEq env d a (CL_Expr_lit (CL_Literal_strVal s))
Proof
  metis_tac [CL_Rules_DefEq_redR, CL_Rules_Red_strLit]
QED

Theorem defeq_list_rel[local]:
  !env d ass bs.
    CL_Rules_DefEqList env d ass bs <=> LIST_REL (CL_Rules_DefEq env d) ass bs
Proof
  Induct_on `ass` >> Cases_on `bs` >>
  simp [Once (List.nth (CONJUNCTS (SPEC_ALL CL_Rules_Red_cases), 13))]
QED

(* Lean: ConLeche.Rules.DefEqList.append  Rules_Derived.lean:112 *)
Theorem CL_Rules_DefEqList_append:
  !(env:CL_Env) (d:num) (ass:CL_Expr list) (bs:CL_Expr list) (cs:CL_Expr list) (ds:CL_Expr list).
    CL_Rules_DefEqList env d ass bs ==>
    CL_Rules_DefEqList env d cs ds ==>
    CL_Rules_DefEqList env d (ass ++ cs) (bs ++ ds)
Proof
  simp [defeq_list_rel] >> rpt strip_tac >>
  irule LIST_REL_APPEND_suff >> simp []
QED

(* Lean: ConLeche.Rules.DefEqList.reverse  Rules_Derived.lean:119 *)
Theorem CL_Rules_DefEqList_reverse:
  !(env:CL_Env) (d:num) (ass:CL_Expr list) (bs:CL_Expr list).
    CL_Rules_DefEqList env d ass bs ==> CL_Rules_DefEqList env d (REVERSE ass) (REVERSE bs)
Proof
  simp [defeq_list_rel, LIST_REL_REVERSE_EQ]
QED

(* Lean: ConLeche.Rules.DefEq.mkAppN  Rules_Derived.lean:129 *)
Theorem CL_Rules_DefEq_mkAppN:
  !(env:CL_Env) (d:num) (ass:CL_Expr list) (bs:CL_Expr list) (f:CL_Expr) (g:CL_Expr).
    CL_Rules_DefEq env d f g ==>
    CL_Rules_DefEqList env d ass bs ==>
    CL_Rules_DefEq env d (CL_Expr_mkAppN f ass) (CL_Expr_mkAppN g bs)
Proof
  rpt gen_tac >> map_every qid_spec_tac [`g`, `f`, `bs`, `ass`] >>
  Induct >> Cases_on `bs` >> simp [defeq_list_rel, CL_Expr_mkAppN_def] >>
  metis_tac [CL_Rules_DefEq_app, defeq_list_rel]
QED

(* Lean: ConLeche.Rules.DefEq.spine  Rules_Derived.lean:138 *)
Theorem CL_Rules_DefEq_spine:
  !(env:CL_Env) (d:num) (a:CL_Expr) (b:CL_Expr).
    CL_Rules_DefEq env d (CL_Expr_getAppFn a) (CL_Expr_getAppFn b) ==>
    CL_Rules_DefEqList env d (CL_Expr_getAppArgs a) (CL_Expr_getAppArgs b) ==>
    CL_Rules_DefEq env d a b
Proof
  rpt strip_tac >> drule_all CL_Rules_DefEq_mkAppN >>
  simp [CL_Rules_Expr_mkAppN_getApp']
QED
