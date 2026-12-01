Theory Frag_NestSem_1
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Lib_1 Frag_Lib_2 Frag_Lib_3
  Frag_Lib_4 Frag_Lib_5 Frag_Syntax_1 Frag_Syntax_2 Frag_Interp_1 Frag_Interp_2 Frag_Univ_1 Frag_Univ_2
  Frag_IndLib_1 Frag_LfpSet_1 Frag_Spec_1 Frag_WellDenoted_1 Frag_Access_1 Frag_Access_2 Frag_Env_1
  Frag_Hygiene_1 Frag_Hygiene_2 Frag_Hygiene_3 Frag_EnvModel_1 Frag_ScopeOfInfer_1 Frag_Tele_1 Frag_Tele_2
  Frag_Tele_3 Frag_Decl_1 Frag_Ctx_1 Frag_Ctx_2 Frag_Ctx_3 Frag_IndCommon_1 Frag_IndCommon_2 Frag_IndCommon_3
  Frag_IndSem_1 Frag_IndSem_2 Frag_IndSem_3 Frag_IndSem_4 Frag_IndSem_5 Frag_IndSem_6 Frag_IndSem_7
  Frag_IndSem_8

Libs intLib

(* Lean: Fragment.consList_append_cons_self  NestSem.lean:68 *)
Theorem consList_append_cons_self:
  consList (l1 ++ x :: l2) rho (LENGTH l1) = x
Proof
  Induct_on `l1` >> simp[consList_def,cons_def]
QED

(* Lean: Fragment.consList_append_cons_ne  NestSem.lean:74 *)
Theorem consList_append_cons_ne:
  i <> LENGTH l1 ==>
  consList (l1 ++ x :: l2) rho i = consList (l1 ++ y :: l2) rho i
Proof
  qid_spec_tac `i` >> Induct_on `l1` >>
  Cases_on `i` >> simp[consList_def,cons_def]
QED

(* Lean: Fragment.NestInfo.FieldPos  NestSem.lean:91 *)
Definition NestInfo_FieldPos_def:
  (NestInfo_FieldPos N fields i (Field_ordinary A) <=>
     A = Expr_bvar (NestInfo_memberVar N (LENGTH fields - 1 - i)) \/
     (~Expr_usesVar (NestInfo_memberVar N (LENGTH fields - 1 - i)) A /\
      !j f'. oEL j fields = SOME f' ==> i < j ==>
        NestInfo_isMember N (LENGTH fields - 1 - j) f' ==> ~Expr_usesVar (j - i - 1) A)) /\
  (NestInfo_FieldPos N fields i (Field_reflexive tele es) <=> tele = [] /\ es = []) /\
  (NestInfo_FieldPos N fields i Field_container <=> F)
End

(* Lean: Fragment.NestInfo.FieldPos_of_positive  NestSem.lean:105 *)
Theorem NestInfo_FieldPos_of_positive:
  NestInfo_Positive N ==> MEM c N.K.ctors ==>
  !i f. oEL i c.fields = SOME f ==> NestInfo_FieldPos N c.fields i f
Proof
  rw[NestInfo_Positive_def] >>
  qpat_x_assum `!c. MEM c N.K.ctors ==> _` (qspec_then `c` mp_tac) >>
  impl_tac >- (first_assum ACCEPT_TAC) >> strip_tac >>
  first_x_assum (qspecl_then [`i`,`f`] mp_tac) >>
  Cases_on `f` >> simp[NestInfo_FieldPos_def]
QED

(* Lean: Fragment.NestInfo.FieldPos_tail  NestSem.lean:111 *)
Theorem NestInfo_FieldPos_tail:
  (!i f'. oEL i (f :: rest) = SOME f' ==> NestInfo_FieldPos N (f :: rest) i f') ==>
  !i f'. oEL i rest = SOME f' ==> NestInfo_FieldPos N rest i f'
Proof
  rpt strip_tac >>
  `oEL (SUC i) (f :: rest) = SOME f'` by simp[oEL_def] >>
  qpat_x_assum `!i f'. _` (qspecl_then [`SUC i`,`f'`] mp_tac) >>
  impl_tac >- (first_assum ACCEPT_TAC) >>
  Cases_on `f'` >> simp[NestInfo_FieldPos_def,SUC_SUB1,SUB_MONO_EQ,GSYM ADD1] >>
  strip_tac >- simp[] >> disj2_tac >> simp[] >> rpt strip_tac >>
  first_x_assum (qspecl_then [`SUC j`,`f'`] mp_tac) >>
  simp[oEL_def,SUC_SUB1,SUB_MONO_EQ,GSYM ADD1]
QED

(* Lean: Fragment.NestInfo.isMember_self  NestSem.lean:133 *)
Theorem NestInfo_isMember_self:
  NestInfo_isMember N k (Field_ordinary (Expr_bvar (NestInfo_memberVar N k)))
Proof
  simp[NestInfo_isMember_def]
QED

(* Lean: Fragment.NestInfo.isMember_eq_false_of_usesVar  NestSem.lean:136 *)
Theorem NestInfo_isMember_eq_false_of_usesVar:
  ~Expr_usesVar (NestInfo_memberVar N k) A ==> ~NestInfo_isMember N k (Field_ordinary A)
Proof
  Cases_on `A` >> simp[NestInfo_isMember_def,Expr_usesVar_def]
QED

(* Lean: Fragment.NestInfo.KS_nest  NestSem.lean:161 *)
Theorem NestInfo_KS_nest:
  (NestInfo_KS N).nest = NONE
Proof
  simp[NestInfo_KS_def,IndBase_spec_def]
QED

(* Lean: Fragment.IndSpec.NestFacts  NestSem.lean:170 *)
Definition IndSpec_NestFacts_def:
  IndSpec_NestFacts L SS M ls N <=>
    (!ls'. M N.K.name ls' = IndSpec_famSet L (NestInfo_KS N) M ls') /\
    NestInfo_Positive N /\
    IndSpec_NoRecDep (NestInfo_KS N) /\
    (!ps'. FitsVals L M (IndSpec_psi (NestInfo_KS N) (IndSpec_lsK SS ls N)) (base L) (NestInfo_KS N).toIndBase.params ps' ==>
      IndSpec_DomsBounded L (NestInfo_KS N) M (IndSpec_lsK SS ls N) ps') /\
    (!ps. FitsVals L M (IndSpec_psi SS ls) (base L) SS.toIndBase.params ps ==> !X. L.Mem X (SetLib_typeU L (IndSpec_u0 SS ls)) ==>
      FitsVals L M (IndSpec_psi (NestInfo_KS N) (IndSpec_lsK SS ls N)) (base L) (NestInfo_KS N).toIndBase.params (IndSpec_psK L SS M ls N ps X)) /\
    IndSpec_u0 (NestInfo_KS N) (IndSpec_lsK SS ls N) = IndSpec_u0 SS ls /\
    LENGTH N.args + 1 = NestInfo_nPK N
End

(* Lean: Fragment.IndSpec.NestFacts.z_eq  NestSem.lean:203 *)
Theorem IndSpec_NestFacts_z_eq:
  IndLib L ==> IndSpec_NestFacts L SS M ls N ==>
  IndSpec_z (NestInfo_KS N) (IndSpec_lsK SS ls N) = IndSpec_z SS ls
Proof
  simp[IndSpec_NestFacts_def,IndSpec_z_def]
QED

(* Lean: Fragment.IndSpec.NestFacts.contOkK  NestSem.lean:208 *)
Theorem IndSpec_NestFacts_contOkK:
  IndLib L ==> IndSpec_NestFacts L SS M ls N ==>
  !ps'. IndSpec_ContOk L (NestInfo_KS N) M (IndSpec_lsK SS ls N) ps'
Proof
  simp[IndSpec_ContOk_def,NestInfo_KS_nest]
QED

(* Lean: Fragment.IndSpec.psK_eq  NestSem.lean:216 *)
Theorem IndSpec_psK_eq:
  IndLib L ==>
  IndSpec_psK L SS M ls N ps X =
    REVERSE (MAP (interp L M (IndSpec_psi SS ls) (envP L ps)) (DROP N.p N.args)) ++
    X :: REVERSE (MAP (interp L M (IndSpec_psi SS ls) (envP L ps)) (TAKE N.p N.args))
Proof
  simp[IndSpec_psK_def,IndSpec_classArgsV_def,REVERSE_APPEND]
QED

(* Lean: Fragment.IndSpec.length_dropK  NestSem.lean:222 *)
Theorem IndSpec_length_dropK:
  IndLib L ==> IndSpec_NestFacts L SS M ls N ==>
  !ps. LENGTH (REVERSE (MAP (interp L M (IndSpec_psi SS ls) (envP L ps)) (DROP N.p N.args))) = NestInfo_nPK N - 1 - N.p
Proof
  simp[IndSpec_NestFacts_def,LENGTH_DROP] >> strip_tac >>
  qpat_x_assum `LENGTH N.args + 1 = _` (SUBST1_TAC o SYM) >> simp[]
QED

(* Lean: Fragment.IndSpec.envP_psK_member  NestSem.lean:229 *)
Theorem IndSpec_envP_psK_member:
  IndLib L ==> IndSpec_NestFacts L SS M ls N ==>
  !ps X. envP L (IndSpec_psK L SS M ls N ps X) (NestInfo_nPK N - 1 - N.p) = X
Proof
  rpt strip_tac >>
  drule_all_then (qspec_then `ps` (fn th => PURE_ONCE_REWRITE_TAC [GSYM th]))
    IndSpec_length_dropK >>
  asm_simp_tac bool_ss [IndSpec_psK_eq,envP_def,consList_append_cons_self]
QED

(* Lean: Fragment.IndSpec.envP_psK_ne  NestSem.lean:235 *)
Theorem IndSpec_envP_psK_ne:
  IndLib L ==> IndSpec_NestFacts L SS M ls N ==>
  !ps X Y i. i <> NestInfo_nPK N - 1 - N.p ==> envP L (IndSpec_psK L SS M ls N ps X) i = envP L (IndSpec_psK L SS M ls N ps Y) i
Proof
  rpt strip_tac >>
  drule_all_then (qspec_then `ps` assume_tac) IndSpec_length_dropK >>
  asm_simp_tac bool_ss [IndSpec_psK_eq,envP_def] >>
  irule consList_append_cons_ne >> fs[]
QED

Theorem nestSem_consList_ge[local]:
  !vs rho i. consList vs rho (i + LENGTH vs) = rho i
Proof
  Induct >> simp[consList_def,cons_def,ADD_CLAUSES]
QED

(* Lean: Fragment.IndSpec.interp_memberVar  NestSem.lean:243 *)
Theorem IndSpec_interp_memberVar:
  IndLib L ==> IndSpec_NestFacts L SS M ls N ==>
  !phi ps X vs k. LENGTH vs = k ==>
  interp L M phi (consList vs (envP L (IndSpec_psK L SS M ls N ps X))) (Expr_bvar (NestInfo_memberVar N k)) = X
Proof
  ntac 2 strip_tac >> rpt gen_tac >> disch_then (SUBST1_TAC o SYM) >>
  `N.p < NestInfo_nPK N` by fs[IndSpec_NestFacts_def,NestInfo_Positive_def] >>
  PURE_REWRITE_TAC [interp_def,NestInfo_memberVar_def] >>
  `LENGTH vs + NestInfo_nPK N - 1 - N.p =
     (NestInfo_nPK N - 1 - N.p) + LENGTH vs` by
    (qpat_x_assum `N.p < _` mp_tac >> rpt (pop_assum kall_tac) >> intLib.ARITH_TAC) >>
  PURE_ASM_REWRITE_TAC [nestSem_consList_ge] >>
  irule IndSpec_envP_psK_member >> simp[]
QED
