Theory CL3_Verify_Denote_TeleOpen_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_Kernel_CoreDefs CLT_Kernel_Expr CLT_Kernel_ExprOps
  CLT_Term_Subst CLT_Term_Syntax CL_Verify_Subst_1 CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS
  CL_T3Triple CLT_Kernel_Name CL_Verify_Denote_TeleOpen_1 CL3_Verify_Denote_OpenVars_1 CL3_Verify_Subst_1
  CL3_Verify_Subst_2 CL3_Verify_Subst_3 CL3_Verify_Subst_4 CL3_Verify_Subst_5 CL3_Verify_Subst_6
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Term.Term.instSeq  Verify_Denote_TeleOpen.lean:44 *)
Definition CL_Term_Term_instSeq_def:
  (CL_Term_Term_instSeq : CL_Term_Term list -> num -> CL_Term_Term -> CL_Term_Term) [] _ (e:CL_Term_Term) =
    e /\
  (CL_Term_Term_instSeq : CL_Term_Term list -> num -> CL_Term_Term -> CL_Term_Term)
    ((a:CL_Term_Term) :: (ass:CL_Term_Term list))
    (t:num)
    (e:CL_Term_Term) =
    CL_Term_Term_instSeq ass (t - 1) (CL_Term_Term_inst e a t)
End

(* Lean: ConLeche.Term.Term.instSeq_cons  Verify_Denote_TeleOpen.lean:52 *)
Theorem CL_Term_Term_instSeq_cons:
  !(a:CL_Term_Term) (ass:CL_Term_Term list) (t:num) (e:CL_Term_Term).
    CL_Term_Term_instSeq (a :: ass) t e = CL_Term_Term_instSeq ass (t - 1) (CL_Term_Term_inst e a t)
Proof
  simp [CL_Term_Term_instSeq_def]
QED

Theorem tele_strip_some[local]:
  IS_SOME (CL_Expr_stripPis k e) <=> ?bs body. CL_Expr_stripPis k e = SOME (bs,body)
Proof
  simp [IS_SOME_EXISTS, EXISTS_PROD]
QED

Theorem tele_erased_trans[local]:
  !a b c. CL_Expr_ErasedEq a b ==> CL_Expr_ErasedEq b c ==> CL_Expr_ErasedEq a c
Proof
  Induct >> rpt gen_tac
  >> rename1 `CL_Expr_ErasedEq _ b ==> CL_Expr_ErasedEq b c ==> _`
  >> Cases_on `b` >> simp [CL_Expr_ErasedEq_def]
  >> Cases_on `c` >> simp [CL_Expr_ErasedEq_def]
  >> metis_tac []
QED

Theorem tele_instSeq_erased[local]:
  !args k a b. CL_Expr_ErasedEq a b ==>
    CL_Expr_ErasedEq (CL_Expr_instSeq args k a) (CL_Expr_instSeq args k b)
Proof
  Induct >> simp [CL_Expr_instSeq_def] >> rpt strip_tac
  >> first_x_assum irule
  >> irule CL_Expr_ErasedEq_instantiate1
  >> simp [CL_Expr_ErasedEq_rfl]
QED

(* Lean: ConLeche.Verify.openPisAtFvars_stripPis  Verify_Denote_TeleOpen.lean:104 *)
Theorem CL_Verify_openPisAtFvars_stripPis:
  !(k:num) (e:CL_Expr) (d:num) (fvs:CL_Expr list) (body:CL_Expr).
    CL_openPisAtFvars k e d = SOME (fvs, body) ==>
    (?(bs:CL_Expr list) (body0:CL_Expr).
       CL_Expr_stripPis k e = SOME (bs, body0) /\
       LENGTH fvs = k /\
       (!(j:num). j < k ==> (?(ty:CL_Expr). oEL j fvs = SOME (CL_Expr_fvar (d + j) ty))) /\
       CL_Expr_ErasedEq body (CL_Expr_instSeq (CL_Verify_openFvars d k) (k - 1) body0))
Proof
  Induct_on `k`
  >- simp [CL_openPisAtFvars_def, CL_Expr_stripPis_def,
           CL_Verify_openFvars_def, CL_Expr_instSeq_def, CL_Expr_ErasedEq_rfl]
  >> Cases_on `e`
  >> rw [CL_openPisAtFvars_def, CL_Expr_stripPis_def,
         AllCaseEqs(), EXISTS_PROD, CL_Verify_openFvars_def, CL_Expr_instSeq_def]
  >> first_x_assum (drule_then strip_assume_tac)
  >> `?rawbs raw. CL_Expr_stripPis k C0 = SOME (rawbs,raw)` by
       metis_tac [tele_strip_some, CL_Verify_stripPis_instantiate1_fvar_isSome_rev,
                  IS_SOME_DEF]
  >> `body0 = CL_Expr_instantiate1 raw (CL_Expr_fvar d C) k` by
       metis_tac [CL_Expr_stripPis_instantiate1_eq, ADD_CLAUSES]
  >> qexistsl_tac [`C::rawbs`, `raw`]
  >> simp []
  >> conj_tac
  >- (Cases >> simp [oEL_def, ADD_SUC, ADD_ASSOC] >>
      metis_tac [ADD_ASSOC, ADD_COMM, ADD1])
  >> irule tele_erased_trans
  >> qexists_tac `CL_Expr_instSeq (CL_Verify_openFvars (d + 1) k) (k - 1) body0`
  >> simp []
  >> irule tele_instSeq_erased
  >> irule CL_Expr_ErasedEq_instantiate1
  >> simp [CL_Expr_ErasedEq_rfl, CL_Expr_ErasedEq_def]
QED

(* Lean: ConLeche.Verify.openPisAtFvars_instSeq  Verify_Denote_TeleOpen.lean:163 *)
Theorem CL_Verify_openPisAtFvars_instSeq:
  !(k:num) (e:CL_Expr) (d:num) (fvs:CL_Expr list) (body:CL_Expr) (bs:CL_Expr list) (body0:CL_Expr).
    CL_openPisAtFvars k e d = SOME (fvs, body) ==>
    CL_Expr_stripPis k e = SOME (bs, body0) ==>
    body = CL_Expr_instSeq fvs (k - 1) body0
Proof
  Induct_on `k`
  >- simp [CL_openPisAtFvars_def, CL_Expr_stripPis_def, CL_Expr_instSeq_def]
  >> Cases_on `e`
  >> rw [CL_openPisAtFvars_def, CL_Expr_stripPis_def,
         AllCaseEqs(), OPTION_MAP_EQ_SOME, EXISTS_PROD, CL_Expr_instSeq_def]
  >> `?bs' body'. CL_Expr_stripPis k (CL_Expr_instantiate1 C0 (CL_Expr_fvar d C) 0) = SOME (bs',body')` by
       metis_tac [tele_strip_some, CL_Expr_stripPis_instantiate1_isSome,
                  IS_SOME_DEF]
  >> `body' = CL_Expr_instantiate1 body0 (CL_Expr_fvar d C) k` by
       metis_tac [CL_Expr_stripPis_instantiate1_eq, ADD_CLAUSES]
  >> simp [CL_Expr_instSeq_def]
  >> metis_tac []
QED
