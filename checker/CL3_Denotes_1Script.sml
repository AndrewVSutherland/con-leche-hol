Theory CL3_Denotes_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT3_IsModel CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_CoreDefs CLT_SetTheory_Derive_Univ
  CLT_SetTheory_Derive_Graphs CLT_Kernel_Level CLT_SetModel_Ops CLT_SetTheory_Core CLT_Verify_Level
  CL_SetModel_Ops_2 CL3_Kernel_Inductives_IotaRead_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Denotes  Denotes.lean:102 *)
Inductive CL_Denotes:
[CL_Denotes_bvar:]
  (!(rho:num -> 'V) (i:num). CL_Denotes L cval env phi rho (CL_Expr_bvar i) (rho i))
[CL_Denotes_sort:]
  (!(rho:num -> 'V) (u:CL_Level).
     CL_Denotes L cval env phi rho (CL_Expr_sort u) (CL_SetTheory_univ L (CL_Level_eval phi u)))
[CL_Denotes_const:]
  (!(rho:num -> 'V) (n:CL_Name) (us:CL_Level list) (ci:CL_ConstantInfo).
     CL_Env_findQ env n = SOME ci /\ LENGTH us = LENGTH (CL_ConstantInfo_toConstantVal ci).levelParams ==>
     CL_Denotes L cval env phi rho (CL_Expr_const n us)
       (cval n (CL_Level_substFn phi (CL_ConstantInfo_toConstantVal ci).levelParams us)))
[CL_Denotes_app:]
  (!(rho:num -> 'V) (f:CL_Expr) (a:CL_Expr) (FF:'V) (X:'V).
     CL_Denotes L cval env phi rho f FF /\ CL_Denotes L cval env phi rho a X ==>
     CL_Denotes L cval env phi rho (CL_Expr_app f a) (CL_SetTheory_app L FF X))
[CL_Denotes_lam:]
  (!(rho:num -> 'V) (ty:CL_Expr) (body:CL_Expr) (A:'V) (FF:'V -> 'V).
     CL_Denotes L cval env phi rho ty A /\
     (!(x:'V). L.Mem x A ==> CL_Denotes L cval env phi (CL_push x rho) body (FF x)) ==>
     CL_Denotes L cval env phi rho (CL_Expr_lam ty body) (CL_SetModel_lamV L A FF))
[CL_Denotes_pi:]
  (!(rho:num -> 'V) (ty:CL_Expr) (body:CL_Expr) (A:'V) (B:'V -> 'V).
     CL_Denotes L cval env phi rho ty A /\
     (!(x:'V). L.Mem x A ==> CL_Denotes L cval env phi (CL_push x rho) body (B x)) ==>
     CL_Denotes L cval env phi rho (CL_Expr_forallE ty body) (CL_SetModel_piV L A B))
[CL_Denotes_letE:]
  (!(rho:num -> 'V) (ty:CL_Expr) (v:CL_Expr) (body:CL_Expr) (Y:'V) (X:'V).
     CL_Denotes L cval env phi rho v Y /\ CL_Denotes L cval env phi (CL_push Y rho) body X ==>
     CL_Denotes L cval env phi rho (CL_Expr_letE ty v body) X)
[CL_Denotes_proj_table:]
  (!(rho:num -> 'V) (TT:CL_Name) (i:num) (e:CL_Expr) (entry:CL_ProjEntry) (P:'V).
     CL_Env_findProjQ env TT i = SOME entry /\ CL_Denotes L cval env phi rho e P ==>
     CL_Denotes L cval env phi rho (CL_Expr_proj TT i e) (CL_field L (i + 1) P))
[CL_Denotes_natLit:]
  (!(rho:num -> 'V) (n:num) (X:'V).
     CL_Denotes L cval env phi rho (CL_natLitToConstructor n) X ==>
     CL_Denotes L cval env phi rho (CL_Expr_lit (CL_Literal_natVal n)) X)
[CL_Denotes_strLit:]
  (!(rho:num -> 'V) (s:CL_String) (X:'V).
     CL_Denotes L cval env phi rho (CL_strLitToConstructor s) X ==>
     CL_Denotes L cval env phi rho (CL_Expr_lit (CL_Literal_strVal s)) X)
End

(* Lean: ConLeche.Denotes_functional  Denotes.lean:156 *)
Theorem CL_Denotes_functional:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(cval:CL_Name -> (CL_Name -> num) -> 'V) (env:CL_Env) (phi:CL_Name -> num) (rho:num -> 'V) (e:CL_Expr) (v:'V) (w:'V).
       CL_Denotes L cval env phi rho e v ==> CL_Denotes L cval env phi rho e w ==> v = w)
Proof
  gen_tac >> disch_tac >> NTAC 3 gen_tac >>
  mp_tac (BETA_RULE (Q.SPECL [`L`, `cval`, `env`, `phi`,
       `\rho e v. !w. CL_Denotes L cval env phi rho e w ==> v = w`]
       CL_Denotes_ind)) >>
  impl_tac >| [ALL_TAC, metis_tac []] >>
  rpt conj_tac >> rpt strip_tac >>
  qpat_x_assum `CL_Denotes _ _ _ _ _ _ _`
    (mp_tac o ONCE_REWRITE_RULE [CL_Denotes_cases]) >>
  simp [] >> rpt strip_tac >> gvs [] >>
  TRY (first_assum (fn th => drule th >> disch_then SUBST_ALL_TAC)) >>
  TRY (irule CL_SetModel_lamV_congr) >>
  TRY (irule CL_SetModel_piV_congr) >>
  TRY (metis_tac [])
QED

(* Lean: ConLeche.iotaEq  Denotes.lean:202 *)
Definition CL_iotaEq_def:
  (CL_iotaEq : (CL_Name -> CL_ConstantInfo option) -> CL_ConstantVal -> num -> num -> CL_RecRule -> CL_Expr option)
    (findQ:CL_Name -> CL_ConstantInfo option)
    (cv:CL_ConstantVal)
    (mI:num)
    (rP:num)
    (rl:CL_RecRule) =
    case findQ rl.ctor of
      NONE => NONE
    | SOME xx =>
          (case xx of CL_ConstantInfo_ctorInfo cvj cnP _ _ => CL_iotaEqAt cvj cnP cv mI rP rl | _ => NONE)
End

(* Lean: ConLeche.ruleEqs  Denotes.lean:209 *)
Definition CL_ruleEqs_def:
  (CL_ruleEqs : CL_Env -> CL_Expr list) (env:CL_Env) =
    FLAT
      (MAP
         (\(c:CL_ConstantInfo).
            case CL_Env_findQ env (CL_ConstantInfo_name c) of
              SOME (CL_ConstantInfo_recInfo cv mI rP _ rules) =>
                  CL_List_filterMap (CL_iotaEq (CL_Env_findQ env) cv mI rP) rules
            | _ => [])
         env.consts)
End

(* Lean: ConLeche.RuleEqsHold  Denotes.lean:218 *)
Definition CL_RuleEqsHold_def:
  (CL_RuleEqsHold : 'V CL_SetTheory_ops -> (CL_Name -> (CL_Name -> num) -> 'V) -> CL_Env -> bool)
    (L:'V CL_SetTheory_ops)
    (cval:CL_Name -> (CL_Name -> num) -> 'V)
    (env:CL_Env) <=>
    !(e:CL_Expr).
      MEM e (CL_ruleEqs env) ==>
      (!(phi:CL_Name -> num) (rho:num -> 'V) (P:'V).
         CL_Denotes L cval env phi rho e P ==> (?(x:'V). L.Mem x P))
End

(* Lean: ConLeche.Model  Denotes.lean:225 *)
Definition CL_Model_def:
  CL_Model (L:'V CL_SetTheory_ops) (env:CL_Env) (cval:CL_Name -> (CL_Name -> num) -> 'V) <=>
    (!(c:CL_ConstantInfo).
       MEM c env.consts ==>
       (!(phi:CL_Name -> num) (rho:num -> 'V).
          ?(TT:'V).
            CL_Denotes L cval env phi rho (CL_ConstantInfo_toConstantVal c).type TT /\
            L.Mem (cval (CL_ConstantInfo_name c) phi) TT)) /\
    (!(cv:CL_ConstantVal) (value:CL_Expr) (hint:CL_ReducibilityHint).
       MEM (CL_ConstantInfo_defnInfo cv value hint) env.consts ==>
       (!(phi:CL_Name -> num) (rho:num -> 'V). CL_Denotes L cval env phi rho value (cval cv.name phi))) /\
    CL_RuleEqsHold L cval env
End
