Theory CL3_Verify_Subst_5
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_ExprOps CLT_Kernel_Expr CLT_Kernel_ExprOps
  CL_Verify_Subst_1 CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CL_Verify_Shift_2
  CLT_Kernel_Name CL3_Kernel_ExprOps_1 CL3_Kernel_ExprOps_2 CL3_Verify_Subst_1 CL3_Verify_Subst_2
  CL3_Verify_Subst_3 CL3_Verify_Subst_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Expr.instSeq_instantiate1Lift  Verify_Subst.lean:699 *)
Theorem CL_Expr_instSeq_instantiate1Lift:
  !(sp:CL_Expr list) (t:num).
    (!(s:CL_Expr). MEM s sp ==> CL_Expr_looseBVarsBounded 0 s) ==>
    LENGTH sp = t + 1 ==>
    (!(a:CL_Expr).
       CL_Expr_looseBVarsBounded (t + 1) a ==>
       (!(e:CL_Expr) (k:num).
          CL_Expr_instSeq sp (k + t) (CL_Expr_instantiate1Lift e a k) =
            CL_Expr_instantiate1 (CL_Expr_instSeq sp (k + t + 1) e) (CL_Expr_instSeq sp t a) k))
Proof
  Induct_on `sp` >- simp [GSYM ADD1]
  >> rpt gen_tac >> simp [MEM, LENGTH, GSYM ADD1]
  >> strip_tac >> strip_tac >> rpt gen_tac >> strip_tac >> rpt gen_tac
  >> `CL_Expr_looseBVarsBounded 0 h /\
      (!s. MEM s sp ==> CL_Expr_looseBVarsBounded 0 s)` by metis_tac []
  >> simp [CL_Expr_instSeq_def, CL_Expr_instantiate1Lift_instantiate1]
  >> Cases_on `t`
  >- (gvs [LENGTH_NIL, CL_Expr_instSeq_def] >>
      `CL_Expr_looseBVarsBounded 0 (CL_Expr_instantiate1 a h 0)` by
        (irule CL_Expr_looseBVarsBounded_instantiate1_gen >> simp [GSYM ADD1]) >>
      simp [CL_Expr_instantiate1Lift_eq_instantiate1, GSYM ADD1])
  >> `CL_Expr_looseBVarsBounded (SUC n) (CL_Expr_instantiate1 a h (SUC n))` by
       (irule CL_Expr_looseBVarsBounded_instantiate1_gen >> simp [GSYM ADD1])
  >> qpat_x_assum `!t. _` (qspec_then `n` mp_tac)
  >> simp [GSYM ADD1, ADD_CLAUSES]
QED

(* Lean: ConLeche.Expr.instSeqLift  Verify_Subst.lean:741 *)
Definition CL_Expr_instSeqLift_def:
  (CL_Expr_instSeqLift : CL_Expr list -> num -> CL_Expr -> CL_Expr) [] _ (e:CL_Expr) = e /\
  (CL_Expr_instSeqLift : CL_Expr list -> num -> CL_Expr -> CL_Expr) ((a:CL_Expr) :: (ass:CL_Expr list))
    (t:num)
    (e:CL_Expr) =
    CL_Expr_instSeqLift ass (t - 1) (CL_Expr_instantiate1Lift e a t)
End

(* Lean: ConLeche.Expr.instSeq_instSeqLift  Verify_Subst.lean:749 *)
Theorem CL_Expr_instSeq_instSeqLift:
  !(sp:CL_Expr list) (t:num).
    (!(s:CL_Expr). MEM s sp ==> CL_Expr_looseBVarsBounded 0 s) ==>
    LENGTH sp = t + 1 ==>
    (!(args:CL_Expr list).
       (!(a:CL_Expr). MEM a args ==> CL_Expr_looseBVarsBounded (t + 1) a) ==>
       (!(e:CL_Expr).
          CL_Expr_instSeq sp t (CL_Expr_instSeqLift args (LENGTH args - 1) e) =
            CL_Expr_instSeq (MAP (\(a:CL_Expr). CL_Expr_instSeq sp t a) args) (LENGTH args - 1)
              (CL_Expr_instSeq sp (LENGTH args + t) e)))
Proof
  rpt gen_tac >> strip_tac >> strip_tac
  >> Induct_on `args` >> simp [CL_Expr_instSeqLift_def, CL_Expr_instSeq_def]
  >> rpt strip_tac
  >> `!a. MEM a args ==> CL_Expr_looseBVarsBounded (t + 1) a` by metis_tac []
  >> `CL_Expr_looseBVarsBounded (t + 1) h` by metis_tac []
  >> simp [] >> AP_TERM_TAC
  >> qspecl_then [`sp`, `t`] mp_tac CL_Expr_instSeq_instantiate1Lift
  >> simp [] >> disch_then (qspec_then `h` mp_tac) >> simp []
  >> disch_then (qspecl_then [`e`, `LENGTH args`] mp_tac)
  >> simp [GSYM ADD1, ADD_CLAUSES]
QED

(* Lean: ConLeche.Expr.instantiateLift_nil  Verify_Subst.lean:887 *)
Theorem CL_Expr_instantiateLift_nil:
  !(e:CL_Expr) (k:num). CL_Expr_instantiateLift e [] k = e
Proof
  Induct >> simp [CL_Expr_instantiateLift_def]
QED

(* Lean: ConLeche.Expr.instantiateLift_lift  Verify_Subst.lean:891 *)
Theorem CL_Expr_instantiateLift_lift:
  !(ws:CL_Expr list) (k:num) (v:CL_Expr) (c:num).
    CL_Expr_instantiateLift (CL_Expr_liftLooseBVars (k + LENGTH ws) c v) ws (k + c) =
      CL_Expr_liftLooseBVars k c v
Proof
  gen_tac >> gen_tac >> Induct_on `v`
  >- (rpt gen_tac >> rename1 `CL_Expr_bvar i` >>
      Cases_on `c <= i`
      >- (`~(i + (k + LENGTH ws) < k + c) /\
           ~(i + (k + LENGTH ws) - (k + c) < LENGTH ws)` by decide_tac >>
          simp [CL_Expr_liftLooseBVars_def, CL_Expr_instantiateLift_def,
                GREATER_EQ] >> decide_tac)
      >> `i < k + c` by decide_tac
      >> simp [CL_Expr_liftLooseBVars_def, CL_Expr_instantiateLift_def,
               GREATER_EQ])
  >> PURE_ASM_REWRITE_TAC
       [CL_Expr_liftLooseBVars_def, CL_Expr_instantiateLift_def, GSYM ADD_ASSOC]
  >> simp []
QED

(* Lean: ConLeche.Expr.instantiateLift_snoc  Verify_Subst.lean:918 *)
Theorem CL_Expr_instantiateLift_snoc:
  !(ws:CL_Expr list) (v:CL_Expr) (e:CL_Expr) (k:num).
    CL_Expr_instantiateLift e (ws ++ [v]) k =
      CL_Expr_instantiateLift (CL_Expr_instantiate1Lift e v (k + LENGTH ws)) ws k
Proof
  gen_tac >> gen_tac >> Induct_on `e`
  >- (rpt gen_tac >> rename1 `CL_Expr_bvar i` >>
      Cases_on `i < k + LENGTH ws`
      >- (`i <> k + LENGTH ws /\ ~(i > k + LENGTH ws)` by decide_tac >>
          simp [CL_Expr_instantiate1Lift_def, CL_Expr_instantiateLift_def,
                LENGTH_APPEND, EL_APPEND_EQN] >>
          Cases_on `i < k` >> simp [] >>
          `i - k < LENGTH ws /\ i - k < LENGTH ws + 1` by decide_tac >>
          simp [ADD1])
      >> Cases_on `i = k + LENGTH ws`
      >- (gvs [CL_Expr_instantiate1Lift_def] >>
          mp_tac (Q.SPECL [`ws`, `k`, `v`, `0`] CL_Expr_instantiateLift_lift) >>
          simp [CL_Expr_instantiateLift_def, LENGTH_APPEND, EL_APPEND_EQN,
                ADD1])
      >> `i > k + LENGTH ws /\ ~(i < k) /\ ~(i - 1 < k) /\
          ~(i - k < LENGTH ws + 1) /\ ~(i - 1 - k < LENGTH ws)` by decide_tac
      >> simp [CL_Expr_instantiate1Lift_def, CL_Expr_instantiateLift_def,
               LENGTH_APPEND, ADD1] >> decide_tac)
  >> `!d. d + LENGTH ws + 1 = (d + 1) + LENGTH ws` by decide_tac
  >> PURE_ASM_REWRITE_TAC [CL_Expr_instantiate1Lift_def, CL_Expr_instantiateLift_def]
  >> simp []
QED

(* Lean: ConLeche.Expr.instSeqLift_eq_instantiateLift  Verify_Subst.lean:963 *)
Theorem CL_Expr_instSeqLift_eq_instantiateLift:
  !(vs:CL_Expr list) (e:CL_Expr).
    CL_Expr_instSeqLift vs (LENGTH vs - 1) e = CL_Expr_instantiateLift e (REVERSE vs) 0
Proof
  Induct_on `vs` >>
  simp [CL_Expr_instSeqLift_def, CL_Expr_instantiateLift_nil,
        CL_Expr_instantiateLift_snoc, LENGTH_REVERSE]
QED

(* Lean: ConLeche.Expr.stripLams_instantiate1_isSome  Verify_Subst.lean:974 *)
Theorem CL_Expr_stripLams_instantiate1_isSome:
  !(v:CL_Expr) (k:num) (e:CL_Expr) (j:num).
    IS_SOME (CL_Expr_stripLams k e) ==> IS_SOME (CL_Expr_stripLams k (CL_Expr_instantiate1 e v j))
Proof
  gen_tac >> Induct_on `k` >> simp [CL_Expr_stripLams_def]
  >> Cases_on `e`
  >> simp [CL_Expr_stripLams_def, CL_Expr_instantiate1_def, IS_SOME_MAP]
QED

(* Lean: ConLeche.Expr.stripLams_instantiate1_eq  Verify_Subst.lean:988 *)
Theorem CL_Expr_stripLams_instantiate1_eq:
  !(v:CL_Expr) (k:num) (e:CL_Expr) (bs:CL_Expr list) (bs':CL_Expr list) (body:CL_Expr) (body':CL_Expr) (j:num).
    CL_Expr_stripLams k e = SOME (bs, body) ==>
    CL_Expr_stripLams k (CL_Expr_instantiate1 e v j) = SOME (bs', body') ==>
    body' = CL_Expr_instantiate1 body v (j + k) /\
    (!(i:num) (b:CL_Expr) (b':CL_Expr).
       oEL i bs = SOME b ==> oEL i bs' = SOME b' ==> b' = CL_Expr_instantiate1 b v (j + i))
Proof
  gen_tac >> Induct_on `k` >> simp [CL_Expr_stripLams_def, oEL_def]
  >> Cases_on `e`
  >> simp [CL_Expr_stripLams_def, CL_Expr_instantiate1_def]
  >> rpt strip_tac >> PairCases_on `x` >> PairCases_on `x'` >> gvs []
  >> qpat_x_assum `!e. _` (drule_all_then strip_assume_tac)
  >> gvs [ADD1, AC ADD_ASSOC ADD_COMM]
  >> Cases_on `i` >> gvs [oEL_def, ADD1, AC ADD_ASSOC ADD_COMM]
  >> qpat_x_assum `!i. _` (drule_all_then SUBST1_TAC)
  >> AP_TERM_TAC >> decide_tac
QED
