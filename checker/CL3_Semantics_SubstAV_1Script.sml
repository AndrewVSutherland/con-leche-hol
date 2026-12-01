Theory CL3_Semantics_SubstAV_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Term_Subst CLT_Verify_Denote_VClosed CLT_Verify_Denote CL_Semantics_Interp_1 CLT_Semantics_Interp
  CLT_SetTheory_Core CLT_SetTheory_Derive_Graphs CLT_SetModel_Ops CLT_SetTheory_Derive_Sigma CL_Semantics_Kit_1
  CLT_SetTheory_Derive_Pt CL3_Term_Syntax_1 CL3_Term_Syntax_2 CL3_Semantics_Interp_1
  CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3
  CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6
  CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9
  CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12
  CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Term.Term.substAV  Semantics_SubstAV.lean:36 *)
Definition CL_Term_Term_substAV_def:
  (CL_Term_Term_substAV : (num -> CL_Term_Term) -> CL_Term_Term -> num -> CL_Term_Term)
    (tau:num -> CL_Term_Term)
    (CL_Term_Term_bvar i)
    (k:num) =
    (if i < k then CL_Term_Term_bvar i else CL_Term_Term_liftN k (tau (i - k)) 0) /\
  (CL_Term_Term_substAV : (num -> CL_Term_Term) -> CL_Term_Term -> num -> CL_Term_Term)
    (tau:num -> CL_Term_Term)
    (CL_Term_Term_sort u)
    _ =
    CL_Term_Term_sort u /\
  (CL_Term_Term_substAV : (num -> CL_Term_Term) -> CL_Term_Term -> num -> CL_Term_Term)
    (tau:num -> CL_Term_Term)
    (CL_Term_Term_const c us)
    _ =
    CL_Term_Term_const c us /\
  (CL_Term_Term_substAV : (num -> CL_Term_Term) -> CL_Term_Term -> num -> CL_Term_Term)
    (tau:num -> CL_Term_Term)
    (CL_Term_Term_app f a)
    (k:num) =
    CL_Term_Term_app (CL_Term_Term_substAV tau f k) (CL_Term_Term_substAV tau a k) /\
  (CL_Term_Term_substAV : (num -> CL_Term_Term) -> CL_Term_Term -> num -> CL_Term_Term)
    (tau:num -> CL_Term_Term)
    (CL_Term_Term_lam A b)
    (k:num) =
    CL_Term_Term_lam (CL_Term_Term_substAV tau A k) (CL_Term_Term_substAV tau b (k + 1)) /\
  (CL_Term_Term_substAV : (num -> CL_Term_Term) -> CL_Term_Term -> num -> CL_Term_Term)
    (tau:num -> CL_Term_Term)
    (CL_Term_Term_pi A B)
    (k:num) =
    CL_Term_Term_pi (CL_Term_Term_substAV tau A k) (CL_Term_Term_substAV tau B (k + 1)) /\
  (CL_Term_Term_substAV : (num -> CL_Term_Term) -> CL_Term_Term -> num -> CL_Term_Term)
    (tau:num -> CL_Term_Term)
    (CL_Term_Term_letE v b)
    (k:num) =
    CL_Term_Term_letE (CL_Term_Term_substAV tau v k) (CL_Term_Term_substAV tau b (k + 1)) /\
  (CL_Term_Term_substAV : (num -> CL_Term_Term) -> CL_Term_Term -> num -> CL_Term_Term)
    (tau:num -> CL_Term_Term)
    (CL_Term_Term_eqE a b)
    (k:num) =
    CL_Term_Term_eqE (CL_Term_Term_substAV tau a k) (CL_Term_Term_substAV tau b k) /\
  (CL_Term_Term_substAV : (num -> CL_Term_Term) -> CL_Term_Term -> num -> CL_Term_Term)
    (tau:num -> CL_Term_Term)
    (CL_Term_Term_fst e)
    (k:num) =
    CL_Term_Term_fst (CL_Term_Term_substAV tau e k) /\
  (CL_Term_Term_substAV : (num -> CL_Term_Term) -> CL_Term_Term -> num -> CL_Term_Term)
    (tau:num -> CL_Term_Term)
    (CL_Term_Term_snd e)
    (k:num) =
    CL_Term_Term_snd (CL_Term_Term_substAV tau e k) /\
  (CL_Term_Term_substAV : (num -> CL_Term_Term) -> CL_Term_Term -> num -> CL_Term_Term)
    (tau:num -> CL_Term_Term)
    CL_Term_Term_prf
    _ =
    CL_Term_Term_prf
End

(* Lean: ConLeche.Term.Term.substAV_app  Semantics_SubstAV.lean:50 *)
Theorem CL_Term_Term_substAV_app:
  !(tau:num -> CL_Term_Term) (f:CL_Term_Term) (a:CL_Term_Term) (k:num).
    CL_Term_Term_substAV tau (CL_Term_Term_app f a) k =
      CL_Term_Term_app (CL_Term_Term_substAV tau f k) (CL_Term_Term_substAV tau a k)
Proof
  simp [CL_Term_Term_substAV_def]
QED

(* Lean: ConLeche.Term.Term.substAV_pi  Semantics_SubstAV.lean:52 *)
Theorem CL_Term_Term_substAV_pi:
  !(tau:num -> CL_Term_Term) (A:CL_Term_Term) (B:CL_Term_Term) (k:num).
    CL_Term_Term_substAV tau (CL_Term_Term_pi A B) k =
      CL_Term_Term_pi (CL_Term_Term_substAV tau A k) (CL_Term_Term_substAV tau B (k + 1))
Proof
  simp [CL_Term_Term_substAV_def]
QED

(* Lean: ConLeche.Term.Term.substAV_lam  Semantics_SubstAV.lean:54 *)
Theorem CL_Term_Term_substAV_lam:
  !(tau:num -> CL_Term_Term) (A:CL_Term_Term) (b:CL_Term_Term) (k:num).
    CL_Term_Term_substAV tau (CL_Term_Term_lam A b) k =
      CL_Term_Term_lam (CL_Term_Term_substAV tau A k) (CL_Term_Term_substAV tau b (k + 1))
Proof
  simp [CL_Term_Term_substAV_def]
QED

(* Lean: ConLeche.Term.Term.substAV_letE  Semantics_SubstAV.lean:56 *)
Theorem CL_Term_Term_substAV_letE:
  !(tau:num -> CL_Term_Term) (v:CL_Term_Term) (b:CL_Term_Term) (k:num).
    CL_Term_Term_substAV tau (CL_Term_Term_letE v b) k =
      CL_Term_Term_letE (CL_Term_Term_substAV tau v k) (CL_Term_Term_substAV tau b (k + 1))
Proof
  simp [CL_Term_Term_substAV_def]
QED

(* Lean: ConLeche.Term.Term.substAV_fst  Semantics_SubstAV.lean:58 *)
Theorem CL_Term_Term_substAV_fst:
  !(tau:num -> CL_Term_Term) (e:CL_Term_Term) (k:num).
    CL_Term_Term_substAV tau (CL_Term_Term_fst e) k = CL_Term_Term_fst (CL_Term_Term_substAV tau e k)
Proof
  simp [CL_Term_Term_substAV_def]
QED

(* Lean: ConLeche.Term.Term.substAV_snd  Semantics_SubstAV.lean:60 *)
Theorem CL_Term_Term_substAV_snd:
  !(tau:num -> CL_Term_Term) (e:CL_Term_Term) (k:num).
    CL_Term_Term_substAV tau (CL_Term_Term_snd e) k = CL_Term_Term_snd (CL_Term_Term_substAV tau e k)
Proof
  simp [CL_Term_Term_substAV_def]
QED

(* Lean: ConLeche.Term.Term.substAV_bvar_lt  Semantics_SubstAV.lean:63 *)
Theorem CL_Term_Term_substAV_bvar_lt:
  !(tau:num -> CL_Term_Term) (i:num) (k:num).
    i < k ==> CL_Term_Term_substAV tau (CL_Term_Term_bvar i) k = CL_Term_Term_bvar i
Proof
  simp [CL_Term_Term_substAV_def]
QED

(* Lean: ConLeche.Term.Term.substAV_bvar_ge  Semantics_SubstAV.lean:67 *)
Theorem CL_Term_Term_substAV_bvar_ge:
  !(tau:num -> CL_Term_Term) (i:num) (k:num).
    k <= i ==> CL_Term_Term_substAV tau (CL_Term_Term_bvar i) k = CL_Term_Term_liftN k (tau (i - k)) 0
Proof
  simp [CL_Term_Term_substAV_def, NOT_LESS]
QED

(* Lean: ConLeche.Term.Term.substAV_eq_self  Semantics_SubstAV.lean:71 *)
Theorem CL_Term_Term_substAV_eq_self:
  !(tau:num -> CL_Term_Term) (e:CL_Term_Term) (k:num).
    CL_Term_Term_bvarsBelow k e ==> CL_Term_Term_substAV tau e k = e
Proof
  gen_tac >> Induct_on `e` >>
  simp [CL_Term_Term_bvarsBelow_def, CL_Term_Term_substAV_def] >>
  rw []
QED

(* Lean: ConLeche.Term.Term.substAV_mkAppN  Semantics_SubstAV.lean:91 *)
Theorem CL_Term_Term_substAV_mkAppN:
  !(tau:num -> CL_Term_Term) (k:num) (ass:CL_Term_Term list) (f:CL_Term_Term).
    CL_Term_Term_substAV tau (CL_Term_Term_mkAppN f ass) k =
      CL_Term_Term_mkAppN (CL_Term_Term_substAV tau f k)
        (MAP (\(x:CL_Term_Term). CL_Term_Term_substAV tau x k) ass)
Proof
  rpt gen_tac >> qid_spec_tac `f` >> Induct_on `ass` >>
  simp [CL_Term_Term_mkAppN_def, CL_Term_Term_substAV_def]
QED

(* Lean: ConLeche.Term.Term.substAV_projNV  Semantics_SubstAV.lean:98 *)
Theorem CL_Term_Term_substAV_projNV:
  !(tau:num -> CL_Term_Term) (k:num) (i:num) (e:CL_Term_Term).
    CL_Term_Term_substAV tau (CL_Verify_projNV i e) k = CL_Verify_projNV i (CL_Term_Term_substAV tau e k)
Proof
  rpt gen_tac >> qid_spec_tac `e` >> Induct_on `i` >>
  simp [CL_Verify_projNV_def, CL_Term_Term_substAV_def]
QED

(* Lean: ConLeche.Semantics.substE  Semantics_SubstAV.lean:116 *)
Definition CL_Semantics_substE_def:
  (CL_Semantics_substE : 'V CL_SetTheory_ops -> (num -> CL_Term_Term) -> num -> (num -> 'V) -> num -> 'V)
    (L:'V CL_SetTheory_ops)
    (tau:num -> CL_Term_Term)
    (k:num)
    (rho:num -> 'V)
    (i:num) =
    if i < k then rho i else CL_Semantics_interp L (CL_Semantics_shiftE k 0 rho) (tau (i - k))
End

(* Lean: ConLeche.Semantics.cons_substE  Semantics_SubstAV.lean:122 *)
Theorem CL_Semantics_cons_substE:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(tau:num -> CL_Term_Term) (k:num) (x:'V) (rho:num -> 'V).
       CL_Semantics_cons x (CL_Semantics_substE L tau k rho) =
         CL_Semantics_substE L tau (k + 1) (CL_Semantics_cons x rho))
Proof
  PURE_REWRITE_TAC [FUN_EQ_THM] >> rpt strip_tac >>
  rename1 `CL_Semantics_cons _ _ i = _` >> Cases_on `i` >>
  simp [CL_Semantics_substE_def, CL_Semantics_cons_def, GSYM ADD1,
        REWRITE_RULE [GSYM ADD1] CL_Semantics_shiftE_succ_cons]
QED

(* Lean: ConLeche.Semantics.interp_substAV  Semantics_SubstAV.lean:135 *)
Theorem CL_Semantics_interp_substAV:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(tau:num -> CL_Term_Term) (e:CL_Term_Term) (k:num) (rho:num -> 'V).
       CL_Semantics_interp L rho (CL_Term_Term_substAV tau e k) =
         CL_Semantics_interp L (CL_Semantics_substE L tau k rho) e)
Proof
  gen_tac >> disch_tac >> gen_tac >> Induct_on `e` >>
  simp [CL_Term_Term_substAV_def, CL_Semantics_interp_def,
        GSYM CL_Semantics_cons_substE] >>
  rw [CL_Semantics_substE_def, CL_Semantics_interp_def, CL_Semantics_interp_liftN]
QED

(* Lean: ConLeche.Semantics.substE_consList  Semantics_SubstAV.lean:175 *)
Theorem CL_Semantics_substE_consList:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(tau:num -> CL_Term_Term) (fs:'V list) (k:num) (rho:num -> 'V).
       CL_Semantics_substE L tau (LENGTH fs + k) (CL_Semantics_consList fs rho) =
         CL_Semantics_consList fs (CL_Semantics_substE L tau k rho))
Proof
  gen_tac >> disch_tac >> gen_tac >> Induct_on `fs` >>
  PURE_REWRITE_TAC [LENGTH, CL_Semantics_consList_def,
                    DECIDE ``!n k:num. SUC n + k = n + (k + 1)``] >>
  asm_simp_tac bool_ss [ADD_CLAUSES, GSYM CL_Semantics_cons_substE]
QED
