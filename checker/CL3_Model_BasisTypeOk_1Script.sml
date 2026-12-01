Theory CL3_Model_BasisTypeOk_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_Model_Currency CLT_Semantics_Interp
  CLT_Semantics_WellDenoted CLT_SetModel_Ops CLT_SetModel_Value CLT_SetTheory_Core CLT_SetTheory_Derive_Graphs
  CLT_SetTheory_Derive_TypeU CLT_SetTheory_Derive_Univ CLT_Term_Syntax CL_T3FEnvOk CL_T3InstancesPairM
  CL_T3PairM CL_T3TeleS CL_T3Triple CL_SetModel_Ops_3 CL_Semantics_WellDenoted_1 CL_SetTheory_Derive_Univ_1
  CL_Semantics_Interp_1 CLT_SetTheory_Derive_Quot CLT_SetTheory_Derive_Omega CL_SetModel_Ops_2 CLT_Term_Const
  CL_SetModel_Ops_1 CLT_Term_Subst CLT_SetTheory_Derive_Pt CL_Term_Subst_1 CL3_Semantics_BasisType_1
  CL3_Semantics_BasisOk_1 CL3_Semantics_BasisOk_2 CL3_Semantics_BasisOk_3 CL3_SetModel_Value_1
  CL3_SetModel_Value_2 CL3_SetModel_Value_3 CL3_SetModel_Value_4 CL3_SetTheory_Derive_Quot_1
  CL3_SetTheory_Derive_Univ_1 CL3_Term_Const_1 CL3_SetTheory_Basic_1 CL3_SetTheory_Derive_Sigma_1
  CL3_SetTheory_Derive_Sigma_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.WellDenoted_lfpTuple  Model_BasisTypeOk.lean:44 *)
Theorem CL_Model_WellDenoted_lfpTuple:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(k:num) (us:num list) (rho:num -> 'V).
       CL_Semantics_WellDenoted L rho (CL_Semantics_BConst_typeAV (CL_Term_BConst_lfpTuple k) us))
Proof
  let
    val lookup = prove (
      ``!a rho n. CL_Semantics_cons a rho n = if n = 0 then a else rho (n - 1)``,
      rpt gen_tac >> Cases_on `n` >> simp [CL_Semantics_cons_def]);
    val fams_typed = prove (
      ``!L k us j rho. CL_SetTheory L ==>
          L.Mem (rho j) (CL_SetModel_tupleSortsSpace L k us) ==>
          CL_SetTheory_IsTy L (CL_Semantics_interp L rho (CL_Semantics_tupleFamsAV k us j))``,
      rpt strip_tac >> drule_all CL_Semantics_tupleFamsAV_facts >>
      simp [CL_Semantics_IsTy_tupleFamsSpace]);
  in
    rpt strip_tac >>
    simp [CL_Semantics_BConst_typeAV_def, CL_Semantics_WellDenoted_pi,
          CL_Semantics_tupleSortsAV_facts, CL_Semantics_IsTy_tupleSortsSpace,
          CL_Semantics_interp_pi, CL_SetModel_IsTy_piV] >>
    rpt strip_tac >>
    simp [CL_Semantics_tupleFamsAV_facts, fams_typed, lookup]
  end
QED
(* Lean: ConLeche.Model.IsTy_app_piV_univ  Model_BasisTypeOk.lean:71 *)
Theorem CL_Model_IsTy_app_piV_univ:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(u:num) (f:'V) (a:'V) (SS:'V).
       L.Mem f (CL_SetModel_piV L SS (\(x:'V). CL_SetTheory_univ L u)) ==>
       L.Mem a SS ==>
       CL_SetTheory_IsTy L (CL_SetTheory_app L f a))
Proof
  rpt strip_tac >> drule_all CL_SetModel_app_mem_piV >> simp [] >> metis_tac [CL_SetTheory_IsTy_of_mem_univ]
QED
(* Lean: ConLeche.Model.IsTy_app2_piV_univ  Model_BasisTypeOk.lean:77 *)
Theorem CL_Model_IsTy_app2_piV_univ:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(u:num) (R:'V) (a:'V) (b:'V) (A:'V) (A2:'V -> 'V).
       L.Mem R (CL_SetModel_piV L A (\(x:'V). CL_SetModel_piV L (A2 x) (\(x1:'V). CL_SetTheory_univ L u))) ==>
       L.Mem a A ==>
       L.Mem b (A2 a) ==>
       CL_SetTheory_IsTy L (CL_SetTheory_app L (CL_SetTheory_app L R a) b))
Proof
  rpt strip_tac >> drule_all CL_SetModel_app_mem_piV >> simp [] >> metis_tac [CL_Model_IsTy_app_piV_univ]
QED
(* Lean: ConLeche.Model.appliesTo_app_piV  Model_BasisTypeOk.lean:85 *)
Theorem CL_Model_appliesTo_app_piV:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(R:'V) (a:'V) (b:'V) (A:'V) (A2:'V -> 'V) (B2:'V -> 'V -> 'V).
       L.Mem R (CL_SetModel_piV L A (\(x:'V). CL_SetModel_piV L (A2 x) (B2 x))) ==>
       L.Mem a A ==>
       L.Mem b (A2 a) ==>
       CL_SetTheory_IsTy L (A2 a) ==>
       CL_SetModel_AppliesTo L (CL_SetTheory_app L R a) b)
Proof
  rpt strip_tac >> drule_all CL_SetModel_app_mem_piV >> simp [] >> metis_tac [CL_SetModel_appliesTo_of_mem_piV]
QED

Theorem basis_pi_step[local]:
  !L rho A B f a. CL_SetTheory L ==>
    L.Mem f (CL_Semantics_interp L rho (CL_Term_Term_pi A B)) ==>
    L.Mem a (CL_Semantics_interp L rho A) ==>
    L.Mem (CL_SetTheory_app L f a) (CL_Semantics_interp L (CL_Semantics_cons a rho) B)
Proof
  rw [CL_Semantics_interp_pi] >> drule_all CL_SetModel_app_mem_piV >> simp []
QED

Theorem basis_pi_applies[local]:
  !L rho A B f a. CL_SetTheory L ==>
    L.Mem f (CL_Semantics_interp L rho (CL_Term_Term_pi A B)) ==>
    L.Mem a (CL_Semantics_interp L rho A) ==>
    CL_SetTheory_IsTy L (CL_Semantics_interp L rho A) ==>
    CL_SetModel_AppliesTo L f a
Proof
  rw [CL_Semantics_interp_pi] >> metis_tac [CL_SetModel_appliesTo_of_mem_piV]
QED
(* Lean: ConLeche.Model.bconst_appliesTo  Model_BasisTypeOk.lean:92 *)
Theorem CL_Model_bconst_appliesTo:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(c:CL_Term_BConst) (us:num list) (rho:num -> 'V) (A:CL_Term_Term) (B:CL_Term_Term).
       CL_Semantics_BConst_typeAV c us = CL_Term_Term_pi A B ==>
       (!(a:'V).
          L.Mem a (CL_Semantics_interp L rho A) ==>
          CL_SetTheory_IsTy L (CL_Semantics_interp L rho A) ==>
          CL_SetModel_AppliesTo L (CL_SetModel_bval L c us) a))
Proof
  rpt strip_tac >>
  drule CL_Semantics_bval_mem_type >> disch_then (qspecl_then [`c`, `us`, `rho`] mp_tac) >>
  simp [] >> strip_tac >>
  metis_tac [basis_pi_applies]
QED
(* Lean: ConLeche.Model.bconst_appliesTo_2  Model_BasisTypeOk.lean:103 *)
Theorem CL_Model_bconst_appliesTo_2:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(c:CL_Term_BConst) (us:num list) (rho:num -> 'V) (A:CL_Term_Term) (A2:CL_Term_Term) (B2:CL_Term_Term).
       CL_Semantics_BConst_typeAV c us = CL_Term_Term_pi A (CL_Term_Term_pi A2 B2) ==>
       (!(a1:'V).
          L.Mem a1 (CL_Semantics_interp L rho A) ==>
          (!(a:'V).
             L.Mem a (CL_Semantics_interp L (CL_Semantics_cons a1 rho) A2) ==>
             CL_SetTheory_IsTy L (CL_Semantics_interp L (CL_Semantics_cons a1 rho) A2) ==>
             CL_SetModel_AppliesTo L (CL_SetTheory_app L (CL_SetModel_bval L c us) a1) a)))
Proof
  rpt strip_tac >>
  drule CL_Semantics_bval_mem_type >> disch_then (qspecl_then [`c`, `us`, `rho`] mp_tac) >>
  simp [] >> strip_tac >>
  `L.Mem (CL_SetTheory_app L (CL_SetModel_bval L c us) a1)
     (CL_Semantics_interp L (CL_Semantics_cons a1 (rho)) (CL_Term_Term_pi A2 B2))` by metis_tac [basis_pi_step] >>
  metis_tac [basis_pi_applies]
QED
(* Lean: ConLeche.Model.bconst_appliesTo_3  Model_BasisTypeOk.lean:117 *)
Theorem CL_Model_bconst_appliesTo_3:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(c:CL_Term_BConst) (us:num list) (rho:num -> 'V) (A:CL_Term_Term) (A2:CL_Term_Term) (A3:CL_Term_Term) (B3:CL_Term_Term).
       CL_Semantics_BConst_typeAV c us = CL_Term_Term_pi A (CL_Term_Term_pi A2 (CL_Term_Term_pi A3 B3)) ==>
       (!(a1:'V).
          L.Mem a1 (CL_Semantics_interp L rho A) ==>
          (!(a2:'V).
             L.Mem a2 (CL_Semantics_interp L (CL_Semantics_cons a1 rho) A2) ==>
             (!(a:'V).
                L.Mem a (CL_Semantics_interp L (CL_Semantics_cons a2 (CL_Semantics_cons a1 rho)) A3) ==>
                CL_SetTheory_IsTy L
                  (CL_Semantics_interp L (CL_Semantics_cons a2 (CL_Semantics_cons a1 rho)) A3) ==>
                CL_SetModel_AppliesTo L
                  (CL_SetTheory_app L (CL_SetTheory_app L (CL_SetModel_bval L c us) a1) a2)
                  a))))
Proof
  rpt strip_tac >>
  drule CL_Semantics_bval_mem_type >> disch_then (qspecl_then [`c`, `us`, `rho`] mp_tac) >>
  simp [] >> strip_tac >>
  `L.Mem (CL_SetTheory_app L (CL_SetModel_bval L c us) a1)
     (CL_Semantics_interp L (CL_Semantics_cons a1 (rho)) (CL_Term_Term_pi A2 (CL_Term_Term_pi A3 B3)))` by metis_tac [basis_pi_step] >>
  `L.Mem (CL_SetTheory_app L (CL_SetTheory_app L (CL_SetModel_bval L c us) a1) a2)
     (CL_Semantics_interp L (CL_Semantics_cons a2 (CL_Semantics_cons a1 (rho))) (CL_Term_Term_pi A3 B3))` by metis_tac [basis_pi_step] >>
  metis_tac [basis_pi_applies]
QED
(* Lean: ConLeche.Model.bconst_appliesTo_4  Model_BasisTypeOk.lean:134 *)
Theorem CL_Model_bconst_appliesTo_4:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(c:CL_Term_BConst) (us:num list) (rho:num -> 'V) (A:CL_Term_Term) (A2:CL_Term_Term) (A3:CL_Term_Term) (A4:CL_Term_Term) (B4:CL_Term_Term).
       CL_Semantics_BConst_typeAV c us =
         CL_Term_Term_pi A (CL_Term_Term_pi A2 (CL_Term_Term_pi A3 (CL_Term_Term_pi A4 B4))) ==>
       (!(a1:'V).
          L.Mem a1 (CL_Semantics_interp L rho A) ==>
          (!(a2:'V).
             L.Mem a2 (CL_Semantics_interp L (CL_Semantics_cons a1 rho) A2) ==>
             (!(a3:'V).
                L.Mem a3 (CL_Semantics_interp L (CL_Semantics_cons a2 (CL_Semantics_cons a1 rho)) A3) ==>
                (!(a:'V).
                   L.Mem a
                     (CL_Semantics_interp L
                        (CL_Semantics_cons a3 (CL_Semantics_cons a2 (CL_Semantics_cons a1 rho)))
                        A4) ==>
                   CL_SetTheory_IsTy L
                     (CL_Semantics_interp L
                        (CL_Semantics_cons a3 (CL_Semantics_cons a2 (CL_Semantics_cons a1 rho)))
                        A4) ==>
                   CL_SetModel_AppliesTo L
                     (CL_SetTheory_app L
                        (CL_SetTheory_app L (CL_SetTheory_app L (CL_SetModel_bval L c us) a1) a2)
                        a3)
                     a)))))
Proof
  rpt strip_tac >>
  drule CL_Semantics_bval_mem_type >> disch_then (qspecl_then [`c`, `us`, `rho`] mp_tac) >>
  simp [] >> strip_tac >>
  `L.Mem (CL_SetTheory_app L (CL_SetModel_bval L c us) a1)
     (CL_Semantics_interp L (CL_Semantics_cons a1 (rho)) (CL_Term_Term_pi A2 (CL_Term_Term_pi A3 (CL_Term_Term_pi A4 B4))))` by metis_tac [basis_pi_step] >>
  `L.Mem (CL_SetTheory_app L (CL_SetTheory_app L (CL_SetModel_bval L c us) a1) a2)
     (CL_Semantics_interp L (CL_Semantics_cons a2 (CL_Semantics_cons a1 (rho))) (CL_Term_Term_pi A3 (CL_Term_Term_pi A4 B4)))` by metis_tac [basis_pi_step] >>
  `L.Mem (CL_SetTheory_app L (CL_SetTheory_app L (CL_SetTheory_app L (CL_SetModel_bval L c us) a1) a2) a3)
     (CL_Semantics_interp L (CL_Semantics_cons a3 (CL_Semantics_cons a2 (CL_Semantics_cons a1 (rho)))) (CL_Term_Term_pi A4 B4))` by metis_tac [basis_pi_step] >>
  metis_tac [basis_pi_applies]
QED
(* Lean: ConLeche.Model.quotMk_mem_quot  Model_BasisTypeOk.lean:157 *)
Theorem CL_Model_quotMk_mem_quot:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(u:num) (A:'V) (R:'V) (a:'V).
       L.Mem A (CL_SetTheory_univ L u) ==>
       L.Mem R (CL_SetModel_relSpace L A) ==>
       L.Mem a A ==>
       L.Mem (CL_SetTheory_app L (CL_SetTheory_app L (CL_SetTheory_app L (CL_SetModel_quotMkV L u) A) R) a)
         (CL_SetTheory_app L (CL_SetTheory_app L (CL_SetModel_quotV L u) A) R))
Proof
  rw [CL_SetModel_quotMkV_app, CL_SetModel_quotV_app, CL_SetTheory_quotClass_mem]
QED

Theorem basis_cons_lookup[local]:
  !a rho n. CL_Semantics_cons a rho n = if n = 0 then a else rho (n - 1)
Proof
  rpt gen_tac >> Cases_on `n` >> simp [CL_Semantics_cons_def]
QED

Theorem basis_levels[local]:
  (!u. CL_Term_lv [u] 0 = u) /\
  (!u v. CL_Term_lv [u; v] 0 = u) /\
  (!u v. CL_Term_lv [u; v] 1 = v)
Proof
  simp [CL_Term_lv_def, CL_List_getD_def, CL_Option_getD_def, oEL_THM, EL_CONS]
QED

val basis_mem_const = #1 (strip_comb ``(L:'V CL_SetTheory_ops).Mem a A``);

val basis_eval =
  [LET_THM, CL_Semantics_BConst_typeAV_def, CL_Semantics_arrowA_def,
   CL_Semantics_relAV_def, CL_Semantics_negTyAV_def,
   CL_Semantics_natTyAV_def, CL_Semantics_natZeroAV_def,
   CL_Semantics_natSuccAV_def, CL_Semantics_punitAV_def, CL_Term_emptyT_def,
   CL_Semantics_psigmaAV_def, CL_Semantics_quotAV_def, CL_Semantics_quotMkAV_def,
   CL_Term_Term_mkAppN_def, CL_Term_Term_lift_def, CL_Term_Term_liftN_def,
   CL_Semantics_interp_def, basis_cons_lookup,
   basis_levels] @
  map (fn n => List.nth (CONJUNCTS CL_SetModel_bval_def,n)) [0,4,8];

(* Synthesize membership proofs by following a semantic application spine.
   The piV domain is read from the head's membership proof, not guessed. *)
fun basis_leaf_tac (asl,w) =
  let
    val hyps = map ASSUME asl
    fun args c t =
      let val (h,xs) = strip_comb t in if same_const c h then SOME xs else NONE end
    val law = List.find (fn h => isSome (args ``CL_SetTheory`` (concl h))) hyps
    val law = valOf law
    val l = rand (concl law)
    fun mem t = args basis_mem_const t
    fun pi t = args ``CL_SetModel_piV`` t
    fun norm th = SIMP_RULE (srw_ss ()) basis_eval th
    fun memberships x =
      let
        val direct = List.filter (fn th => case mem (concl th) of
            SOME [_,y,_] => aconv y x | _ => false) hyps
        fun step f a mf = case mem (concl mf) of
          SOME [_,_,s] => (case pi s of
              SOME [_,dom,cod] =>
                (case List.find (fn th => case mem (concl th) of
                  SOME [_,_,d] => aconv d dom | _ => false) (memberships a) of
                    SOME ma => SOME (norm (MATCH_MP
                      (MATCH_MP (MP (SPECL [l,dom,f,a,cod] CL_SetModel_app_mem_piV) law) mf) ma))
                  | NONE => NONE)
            | _ => NONE)
        | _ => NONE
        val inferred = case args ``CL_SetModel_bval`` x of
          SOME [_,c,us] =>
            [norm (SPECL [c,us,mk_abs(mk_var("i",numSyntax.num),x)]
                (MP (SPEC l CL_Semantics_bval_mem_type) law))]
        | _ => (case args ``CL_SetTheory_app`` x of
            SOME [_,f,a] => List.mapPartial (step f a) (memberships f)
          | _ => [])
      in direct @ inferred end
    fun type_from_mem th = case mem (concl th) of
        SOME [_,_,s] => isSome (args ``CL_SetTheory_univ`` s)
      | _ => false
    fun typed ty = FIRST
      [first_assum ACCEPT_TAC,
       simp [CL_SetModel_IsTy_piV, CL_SetTheory_IsTy_univ,
          CL_SetTheory_IsTy_eqv, CL_SetTheory_IsTy_empty, CL_SetTheory_IsTy_omega] THEN NO_TAC,
       FIRST (map (fn th => ACCEPT_TAC (MATCH_MP
           (MATCH_MP CL_SetTheory_IsTy_of_mem_univ law) th))
         (List.filter type_from_mem (memberships ty))),
       metis_tac [CL_SetTheory_unitSetAt_mem_univ, CL_SetTheory_IsTy_of_mem_univ]]
    fun applies f a =
      let fun use_h mf = case mem (concl mf) of
        SOME [_,_,s] => (case pi s of
          SOME [_,dom,cod] =>
            let val app = MP (SPECL [l,dom,f,a,cod] CL_SetModel_appliesTo_of_mem_piV) law
                val ty_and_mem = MP app mf
                val p = #1 (dest_imp (concl ty_and_mem))
                val ma = List.find (fn th => case mem (concl th) of
                    SOME [_,_,d] => aconv d dom | _ => false) (memberships a)
            in case ma of SOME th => SOME (SUBGOAL_THEN p ASSUME_TAC >- typed dom >>
                    ACCEPT_TAC (MP (MP ty_and_mem (ASSUME p)) th))
               | NONE => NONE
            end
        | _ => NONE)
      | _ => NONE
      in FIRST (List.mapPartial use_h (memberships f)) end
  in
    case args ``CL_SetTheory_IsTy`` w of SOME [_,ty] => typed ty (asl,w)
    | _ => (case args ``CL_SetModel_AppliesTo`` w of SOME [_,f,a] => applies f a (asl,w)
            | _ => NO_TAC (asl,w))
  end;
(* Lean: ConLeche.Model.WellDenoted_bconst_type  Model_BasisTypeOk.lean:166 *)
Theorem CL_Model_WellDenoted_bconst_type:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(c:CL_Term_BConst) (us:num list) (rho:num -> 'V).
       CL_Semantics_WellDenoted L rho (CL_Semantics_BConst_typeAV c us))
Proof
  rpt strip_tac >> Cases_on `c` >>
  TRY (simp [CL_Model_WellDenoted_lfpTuple] >> NO_TAC) >>
  simp (basis_eval @ [CL_Semantics_WellDenoted_pi, CL_Semantics_WellDenoted_app,
    CL_Semantics_WellDenoted_eqE, CL_Semantics_WellDenoted_bvar,
    CL_Semantics_WellDenoted_sort, CL_Semantics_WellDenoted_const]) >>
  rpt strip_tac >> basis_leaf_tac
QED
(* Lean: ConLeche.Model.IsTy_bconst_type  Model_BasisTypeOk.lean:233 *)
Theorem CL_Model_IsTy_bconst_type:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(c:CL_Term_BConst) (us:num list) (rho:num -> 'V).
       CL_SetTheory_IsTy L (CL_Semantics_interp L rho (CL_Semantics_BConst_typeAV c us)))
Proof
  rpt strip_tac >> Cases_on `c` >>
  simp [LET_THM, CL_Semantics_BConst_typeAV_def, CL_Semantics_arrowA_def,
        CL_Semantics_natTyAV_def, CL_Semantics_punitAV_def, CL_Semantics_interp_def,
        CL_SetModel_bval_def, CL_SetModel_IsTy_piV, CL_SetTheory_IsTy_univ, CL_SetTheory_IsTy_omega] >>
  metis_tac [CL_SetTheory_unitSetAt_mem_univ, CL_SetTheory_IsTy_of_mem_univ]
QED
(* Lean: ConLeche.Model.WellDenotedTy_bconst_type  Model_BasisTypeOk.lean:244 *)
Theorem CL_Model_WellDenotedTy_bconst_type:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(c:CL_Term_BConst) (us:num list) (rho:num -> 'V).
       CL_Model_WellDenotedTy L rho (CL_Semantics_BConst_typeAV c us))
Proof
  simp [CL_Model_WellDenotedTy_def, CL_Model_WellDenoted_bconst_type, CL_Model_IsTy_bconst_type]
QED
