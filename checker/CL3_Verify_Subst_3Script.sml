Theory CL3_Verify_Subst_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_ExprOps CLT_Kernel_Expr CLT_Kernel_ExprOps
  CL_Verify_Subst_1 CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Name
  CL_Kernel_ExprOps_1 CL_Verify_Shift_2 CL3_Kernel_ExprOps_1 CL3_Kernel_ExprOps_2 CL3_Verify_Subst_1
  CL3_Verify_Subst_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Expr.instSeq_erasedEq  Verify_Subst.lean:431 *)
Theorem CL_Expr_instSeq_erasedEq:
  !(args:CL_Expr list) (t:num) (X:CL_Expr) (Y:CL_Expr).
    CL_Expr_ErasedEq X Y ==> CL_Expr_ErasedEq (CL_Expr_instSeq args t X) (CL_Expr_instSeq args t Y)
Proof
  Induct >> simp [CL_Expr_instSeq_def] >>
  rpt strip_tac >> first_x_assum irule >>
  metis_tac [CL_Expr_ErasedEq_instantiate1, CL_Expr_ErasedEq_rfl]
QED

(* Lean: ConLeche.Expr.stripPis_length  Verify_Subst.lean:443 *)
Theorem CL_Expr_stripPis_length:
  !(k:num) (e:CL_Expr) (bs:CL_Expr list) (body:CL_Expr).
    CL_Expr_stripPis k e = SOME (bs, body) ==> LENGTH bs = k
Proof
  Induct >> simp [CL_Expr_stripPis_def] >>
  Cases >> simp [CL_Expr_stripPis_def] >>
  rpt strip_tac >>
  qmatch_asmsub_rename_tac `SOME pp` >> PairCases_on `pp` >>
  gvs [] >> res_tac >> simp []
QED

(* Lean: ConLeche.Expr.instSeq_eq_self  Verify_Subst.lean:470 *)
Theorem CL_Expr_instSeq_eq_self:
  !(args:CL_Expr list) (t:num) (e:CL_Expr). CL_Expr_looseBVarsBounded 0 e ==> CL_Expr_instSeq args t e = e
Proof
  Induct >> simp [CL_Expr_instSeq_def] >> rpt strip_tac >>
  `CL_Expr_looseBVarsBounded t e` by
    metis_tac [CL_Expr_looseBVarsBounded_mono, ZERO_LESS_EQ] >>
  fs [CL_Expr_instantiate1_eq_self]
QED

(* Lean: ConLeche.Expr.instSeq_liftLooseBVars_prefix  Verify_Subst.lean:483 *)
Theorem CL_Expr_instSeq_liftLooseBVars_prefix:
  !(pre:CL_Expr list) (rest:CL_Expr list) (q:CL_Expr).
    (!(a:CL_Expr). MEM a pre ==> CL_Expr_looseBVarsBounded 0 a) ==>
    CL_Expr_looseBVarsBounded (LENGTH pre) q ==>
    CL_Expr_instSeq (pre ++ rest) (LENGTH pre + LENGTH rest - 1) (CL_Expr_liftLooseBVars (LENGTH rest) 0 q) =
      CL_Expr_instSeq pre (LENGTH pre - 1) q
Proof
  Induct >>
  simp [CL_Expr_instSeq_def, CL_Expr_instSeq_eq_self,
        CL_Expr_liftLooseBVars_eq_self, ADD_CLAUSES] >>
  rpt strip_tac >>
  simp [CL_Expr_liftLooseBVars_instantiate1] >>
  first_x_assum irule >>
  metis_tac [CL_Expr_looseBVarsBounded_instantiate1_gen, ADD1]
QED

(* Lean: ConLeche.Expr.instSeq_mkAppN  Verify_Subst.lean:523 *)
Theorem CL_Expr_instSeq_mkAppN:
  !(args:CL_Expr list) (t:num) (h:CL_Expr) (xs:CL_Expr list).
    CL_Expr_instSeq args t (CL_Expr_mkAppN h xs) =
      CL_Expr_mkAppN (CL_Expr_instSeq args t h) (MAP (\(x:CL_Expr). CL_Expr_instSeq args t x) xs)
Proof
  Induct >> simp [CL_Expr_instSeq_def] >>
  simp [CL_Expr_mkAppN_instantiate1, MAP_MAP_o, combinTheory.o_DEF,
        CL_Expr_instSeq_def]
QED

(* Lean: ConLeche.Expr.instSeq_bvar  Verify_Subst.lean:539 *)
Theorem CL_Expr_instSeq_bvar:
  !(args:CL_Expr list) (t:num) (j:num).
    (!(a:CL_Expr). MEM a args ==> CL_Expr_looseBVarsBounded 0 a) ==>
    j <= t ==>
    t - j < LENGTH args ==>
    oEL (t - j) args = SOME (CL_Expr_instSeq args t (CL_Expr_bvar j))
Proof
  Induct >> simp [CL_Expr_instSeq_def] >> rpt strip_tac >>
  Cases_on `j = t`
  >- gvs [oEL_def, CL_Expr_instantiate1_def, CL_Expr_instSeq_eq_self] >>
  `j <= t - 1 /\ ~(j > t) /\ t - j = SUC (t - 1 - j)` by decide_tac >>
  qpat_x_assum `!t j. _` (qspecl_then [`t - 1`, `j`] mp_tac) >>
  fs [oEL_def, CL_Expr_instantiate1_def]
QED

(* Lean: ConLeche.Expr.instantiate1Lift_eq_self  Verify_Subst.lean:577 *)
Theorem CL_Expr_instantiate1Lift_eq_self:
  !(v:CL_Expr) (e:CL_Expr) (k:num). CL_Expr_looseBVarsBounded k e ==> CL_Expr_instantiate1Lift e v k = e
Proof
  gen_tac >> Induct >>
  simp [CL_Expr_looseBVarsBounded_def, CL_Expr_instantiate1Lift_def] >>
  rw [] >> fs [] >> decide_tac
QED

(* Lean: ConLeche.Expr.instantiate1Lift_eq_instantiate1  Verify_Subst.lean:591 *)
Theorem CL_Expr_instantiate1Lift_eq_instantiate1:
  !(v:CL_Expr).
    CL_Expr_looseBVarsBounded 0 v ==>
    (!(e:CL_Expr) (k:num). CL_Expr_instantiate1Lift e v k = CL_Expr_instantiate1 e v k)
Proof
  gen_tac >> strip_tac >> Induct >>
  simp [CL_Expr_instantiate1Lift_def, CL_Expr_instantiate1_def,
        CL_Expr_liftLooseBVars_eq_self]
QED
