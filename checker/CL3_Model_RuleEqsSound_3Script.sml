Theory CL3_Model_RuleEqsSound_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT3_Kernel_ExprOps CLT_Kernel_Name CLT_Kernel_ExprOps CLT_Kernel_Env CLT3_IsModel CLT_Kernel_CoreDefs
  CLT_SetTheory_Derive_Univ CLT_SetTheory_Derive_Graphs CLT_Kernel_Level CLT_SetModel_Ops CLT_SetTheory_Core
  CLT_Verify_Level CLT_Semantics_Interp CLT_Term_Syntax CLT_Model_Env_Laws CLT_Verify_Denote_VClosed
  CL_Model_Env_Laws_1 CL_Semantics_Kit_1 CL_Verify_Denote_Lemmas_1 CLT_Verify_Shift CL_Verify_Abstract_1
  CL_Verify_Shift_1 CLT_Verify_Denote CLT3_Kernel_Inductives_IotaRead CLT3_Kernel_Inductives_IotaEq
  CLT_Kernel_Basis_Names CLT_Kernel_Inductives_IotaEq CL3_Verify_Close_1 CL3_Denotes_1 CL3_Model_Denotes_1
  CL3_Model_Denotes_2 CL3_Model_IndTele_1 CL3_Verify_Inductives_IotaRead_1 CL3_Verify_Inductives_IotaRead_2
  CL3_Verify_Inductives_IotaRead_3 CL3_Kernel_Inductives_IotaRead_1 CL3_Model_RuleEqsSound_1
  CL3_Model_RuleEqsSound_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

fun choose_names qs ttac = List.foldr (fn (q,t) => qx_choose_then q t) ttac qs;

(* Lean: ConLeche.Model.instantiateLift_foldr  Model_RuleEqsSound.lean:593 *)
Theorem CL_Model_instantiateLift_foldr:
  !(vs:CL_Expr list) (ds:CL_Expr list) (b:CL_Expr) (d:num).
    ?(ds':CL_Expr list).
      LENGTH ds' = LENGTH ds /\
      CL_Expr_instantiateLift (FOLDR CL_Expr_forallE b ds) vs d =
        FOLDR CL_Expr_forallE (CL_Expr_instantiateLift b vs (d + LENGTH ds)) ds' /\
      (!(i:num).
         i < LENGTH ds ==> i < LENGTH ds' ==> EL i ds' = CL_Expr_instantiateLift (EL i ds) vs (d + i))
Proof
  gen_tac >> Induct >> simp [] >> rpt gen_tac >>
  first_x_assum (qspecl_then [`b`,`d+1`] strip_assume_tac) >>
  qexists_tac `CL_Expr_instantiateLift h vs d :: ds'` >>
  simp [CL_Expr_instantiateLift_def] >> conj_tac
  >- (`d + SUC (LENGTH ds) = d + 1 + LENGTH ds` by decide_tac >> simp []) >>
  Cases >> simp [ADD1]
QED

(* Lean: ConLeche.Model.getAppArgs_closeN  Model_RuleEqsSound.lean:611 *)
Theorem CL_Model_getAppArgs_closeN:
  !(D:num) (e:CL_Expr) (c:num).
    CL_Expr_getAppArgs (CL_Expr_closeN D e c) =
      MAP (\(x:CL_Expr). CL_Expr_closeN D x c) (CL_Expr_getAppArgs e)
Proof
  gen_tac >> Induct >> simp [CL_Expr_getAppArgs_def, CL_Expr_closeN_def]
QED

(* Lean: ConLeche.Model.getAppArgs_instantiateLift  Model_RuleEqsSound.lean:620 *)
Theorem CL_Model_getAppArgs_instantiateLift:
  !(vs:CL_Expr list) (d:num) (e:CL_Expr).
    (?(n:CL_Name) (us:CL_Level list). CL_Expr_getAppFn e = CL_Expr_const n us) ==>
    CL_Expr_getAppArgs (CL_Expr_instantiateLift e vs d) =
      MAP (\(x:CL_Expr). CL_Expr_instantiateLift x vs d) (CL_Expr_getAppArgs e)
Proof
  ntac 2 gen_tac >> Induct >>
  simp [CL_Expr_getAppFn_def, CL_Expr_getAppArgs_def, CL_Expr_instantiateLift_def]
QED

(* Lean: ConLeche.Model.Denotes_mkAppN_inv  Model_RuleEqsSound.lean:633 *)
Theorem CL_Model_Denotes_mkAppN_inv:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(cval:CL_Name -> (CL_Name -> num) -> 'V) (env:CL_Env) (phi:CL_Name -> num) (ass:CL_Expr list) (f:CL_Expr) (rho:num -> 'V) (X:'V).
       CL_Denotes L cval env phi rho (CL_Expr_mkAppN f ass) X ==>
       (?(FF:'V) (Xs:'V list).
          CL_Denotes L cval env phi rho f FF /\
          LENGTH Xs = LENGTH ass /\
          (!(i:num).
             i < LENGTH ass ==> i < LENGTH Xs ==> CL_Denotes L cval env phi rho (EL i ass) (EL i Xs)) /\
          X = FOLDL (CL_SetTheory_app L) FF Xs))
Proof
  gen_tac >> strip_tac >> ntac 3 gen_tac >>
  Induct >> simp [CL_Expr_mkAppN_def] >> rpt strip_tac >>
  first_x_assum (qspecl_then [`CL_Expr_app f h`,`rho`,`X`] mp_tac) >> simp [] >>
  disch_then (choose_names [`F0`,`Xs`] strip_assume_tac) >>
  qpat_x_assum `CL_Denotes _ _ _ _ _ (CL_Expr_app _ _) _`
    (mp_tac o SIMP_RULE (srw_ss()) [Once CL_Denotes_cases]) >>
  disch_then (choose_names [`FF`,`A0`] strip_assume_tac) >> gvs [] >>
  qexistsl_tac [`FF`,`A0::Xs`] >> simp [] >> Cases >> simp []
QED

(* Lean: ConLeche.Model.Fits.foldr_prefix  Model_RuleEqsSound.lean:651 *)
Theorem CL_Model_Fits_foldr_prefix:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(cval:CL_Name -> (CL_Name -> num) -> 'V) (env:CL_Env) (phi:CL_Name -> num) (rho:num -> 'V) (rho':num -> 'V) (TT:CL_Expr) (R:CL_Expr) (vs:'V list).
       CL_Model_Fits L cval env phi rho TT vs rho' R ==>
       (!(ds:CL_Expr list) (b:CL_Expr).
          TT = FOLDR CL_Expr_forallE b ds ==>
          LENGTH vs <= LENGTH ds ==>
          R = FOLDR CL_Expr_forallE b (DROP (LENGTH vs) ds) /\
          rho' = CL_Model_consN vs rho /\
          (!(b':CL_Expr).
             CL_Model_Fits L cval env phi rho (FOLDR CL_Expr_forallE b' (TAKE (LENGTH vs) ds)) vs rho' b')))
Proof
  gen_tac >> strip_tac >> ntac 3 gen_tac >>
  `!rho TT vs rho' R. CL_Model_Fits L cval env phi rho TT vs rho' R ==>
     !ds b. TT = FOLDR CL_Expr_forallE b ds ==> LENGTH vs <= LENGTH ds ==>
       R = FOLDR CL_Expr_forallE b (DROP (LENGTH vs) ds) /\
       rho' = CL_Model_consN vs rho /\
       !b'. CL_Model_Fits L cval env phi rho (FOLDR CL_Expr_forallE b' (TAKE (LENGTH vs) ds)) vs rho' b'`
    suffices_by metis_tac [] >>
  ho_match_mp_tac CL_Model_Fits_ind >> conj_tac
  >- simp [CL_Model_consN_def, CL_Model_Fits_nil] >>
  rpt gen_tac >> strip_tac >> Cases >> simp [] >> rpt strip_tac >> gvs [] >>
  first_x_assum (qspecl_then [`t`,`b`] mp_tac) >> simp [] >> strip_tac >>
  simp [CL_Model_consN_cons] >>
  metis_tac [CL_Model_Fits_cons, CL_Model_push_eq_cons]
QED

(* Lean: ConLeche.Model.TeleFit.transfer_rest  Model_RuleEqsSound.lean:672 *)
Theorem CL_Model_TeleFit_transfer_rest:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(rho:num -> 'V) (sigma:num -> 'V) (TT:CL_Term_Term) (vs:'V list) (rest:'V) (k:num).
       CL_Model_TeleFit L rho TT vs rest ==>
       CL_Term_Term_bvarsBelow k TT ==>
       (!(i:num). i < k ==> rho i = sigma i) ==>
       CL_Model_TeleFit L sigma TT vs rest)
Proof
  rpt gen_tac >> strip_tac >>
  `!rho TT vs rest. CL_Model_TeleFit L rho TT vs rest ==>
      !sigma k. CL_Term_Term_bvarsBelow k TT ==>
         (!i. i < k ==> rho i = sigma i) ==> CL_Model_TeleFit L sigma TT vs rest`
    suffices_by metis_tac [] >>
  ho_match_mp_tac CL_Model_TeleFit_ind >> conj_tac
  >- metis_tac [CL_Model_TeleFit_nil, CL_Semantics_interp_congr_below] >>
  simp [CL_Term_Term_bvarsBelow_def] >> rpt strip_tac >>
  irule CL_Model_TeleFit_cons >>
  conj_tac >- metis_tac [CL_Semantics_interp_congr_below] >>
  first_x_assum irule >> qexists_tac `k+1` >> simp [] >>
  Cases >> simp [CL_Semantics_cons_def, GSYM ADD1]
QED

(* Lean: ConLeche.Model.instantiate1_foldr  Model_RuleEqsSound.lean:689 *)
Theorem CL_Model_instantiate1_foldr:
  !(v:CL_Expr) (ds:CL_Expr list) (b:CL_Expr) (c:num).
    ?(ds':CL_Expr list).
      LENGTH ds' = LENGTH ds /\
      CL_Expr_instantiate1 (FOLDR CL_Expr_forallE b ds) v c =
        FOLDR CL_Expr_forallE (CL_Expr_instantiate1 b v (c + LENGTH ds)) ds'
Proof
  gen_tac >> Induct >> simp [] >> rpt gen_tac >>
  first_x_assum (qspecl_then [`b`,`c+1`] strip_assume_tac) >>
  qexists_tac `CL_Expr_instantiate1 h v c :: ds'` >>
  `c + SUC (LENGTH ds) = c + 1 + LENGTH ds` by decide_tac >>
  simp [CL_Expr_instantiate1_def]
QED

(* Lean: ConLeche.Model.denote_peelStrip  Model_RuleEqsSound.lean:700 *)
Theorem CL_Model_denote_peelStrip:
  !(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (env:CL_Env) (phi:CL_Name -> num) (k:num) (d:num) (e:CL_Expr) (ta:CL_Term_Term) (ds:CL_Expr list) (b:CL_Expr).
    CL_Verify_denote acval env phi d e = SOME ta ==>
    CL_Expr_stripPis k e = SOME (ds, b) ==>
    CL_Expr_fvarsBelow d e ==>
    CL_Expr_looseBVarsBounded 0 e ==>
    (?(Gamma:CL_Term_Term list) (R:CL_Term_Term) (b':CL_Expr).
       CL_Model_PiTeleAV k ta Gamma R /\
       CL_Verify_denote acval env phi (d + k) b' = SOME R /\
       CL_Expr_closeN (d + k) b' 0 = CL_Expr_closeN d b k /\
       CL_Expr_fvarsBelow (d + k) b' /\
       CL_Expr_looseBVarsBounded 0 b')
Proof
  ntac 3 gen_tac >> Induct_on `k`
  >- (simp [CL_Expr_stripPis_def] >> metis_tac [CL_Model_PiTeleAV_nil]) >>
  rpt gen_tac >> Cases_on `e` >> simp [CL_Expr_stripPis_def] >>
  rpt gen_tac >> disch_tac >> rename1 `CL_Expr_stripPis k body` >>
  rename1 `CL_Verify_denote _ _ _ d (CL_Expr_forallE ty body)` >>
  Cases_on `CL_Expr_stripPis k body` >> simp [] >> PairCases_on `x` >>
  simp [CL_Expr_fvarsBelow_def, CL_Expr_looseBVarsBounded_def] >> rpt strip_tac >> gvs [] >>
  drule CL_Verify_denote_forallE_inv >>
  disch_then (choose_names [`tA`,`tB`] strip_assume_tac) >> gvs [] >>
  drule CL_Model_stripPis_eq_foldr >> strip_tac >>
  qspecl_then [`CL_Expr_fvar d ty`,`x0`,`b`,`0`] strip_assume_tac CL_Model_instantiate1_foldr >>
  qabbrev_tac `opened = CL_Expr_instantiate1 body (CL_Expr_fvar d ty) 0` >>
  `CL_Expr_stripPis k opened = SOME (ds', CL_Expr_instantiate1 b (CL_Expr_fvar d ty) k)` by
    (unabbrev_all_tac >> fs [] >> metis_tac [CL_Model_stripPis_foldr]) >>
  `CL_Expr_fvarsBelow (d+1) opened /\ CL_Expr_looseBVarsBounded 0 opened` by
    (unabbrev_all_tac >> metis_tac [CL_Expr_fvarsBelow_instantiate1, CL_looseBVarsBounded_instantiate1, ADD_CLAUSES]) >>
  first_x_assum (qspecl_then [`d+1`,`opened`,`tB`,`ds'`,`CL_Expr_instantiate1 b (CL_Expr_fvar d ty) k`] mp_tac) >>
  impl_tac >- (simp [] >> metis_tac []) >>
  simp [] >> disch_then (choose_names [`Gamma`,`R`,`b'`] strip_assume_tac) >>
  `d + SUC k = d + 1 + k` by decide_tac >>
  qexistsl_tac [`Gamma ++ [tA]`,`R`,`b'`] >> simp [] >>
  conj_tac >- metis_tac [CL_Model_PiTeleAV_cons, ADD1] >>
  qpat_x_assum `CL_Expr_closeN _ b' 0 = _` (SUBST1_TAC) >>
  ONCE_REWRITE_TAC [ADD1] >> irule CL_Expr_closeN_instantiate1 >>
  `1 + LENGTH x0 = k + 1` by decide_tac >>
  metis_tac [CL_Model_looseBVarsBounded_foldr_body, CL_Model_fvarsBelow_foldr_body]
QED

(* Lean: ConLeche.Model.Fits_instantiateLift_inv  Model_RuleEqsSound.lean:740 *)
Theorem CL_Model_Fits_instantiateLift_inv:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(cval:CL_Name -> (CL_Name -> num) -> 'V) (env:CL_Env) (phi:CL_Name -> num) (vs:CL_Expr list) (Ys:'V list) (sigma:num -> 'V).
       LENGTH Ys = LENGTH vs ==>
       (!(j:num). j < LENGTH vs ==> CL_Denotes L cval env phi sigma (EL j vs) (EL j Ys)) ==>
       (!(ds:CL_Expr list) (b:CL_Expr) (fs:'V list) (d:num) (rho:num -> 'V) (rho':num -> 'V) (R:CL_Expr).
          (!(i:num). rho (i + d) = sigma i) ==>
          LENGTH fs = LENGTH ds ==>
          CL_Model_Fits L cval env phi rho (CL_Expr_instantiateLift (FOLDR CL_Expr_forallE b ds) vs d) fs
            rho'
            R ==>
          CL_Model_Fits L cval env phi (CL_Model_insAt d Ys rho) (FOLDR CL_Expr_forallE b ds) fs
            (CL_Model_insAt (d + LENGTH ds) Ys rho')
            b /\
          rho' = CL_Model_consN fs rho /\
          R = CL_Expr_instantiateLift b vs (d + LENGTH ds)))
Proof
  gen_tac >> strip_tac >> ntac 6 gen_tac >> ntac 2 disch_tac >>
  Induct >> simp []
  >- (simp [Once CL_Model_Fits_cases, CL_Model_consN_def] >>
      rw [CL_Model_Fits_nil]) >>
  gen_tac >> gen_tac >> Cases_on `fs` >>
  simp [CL_Expr_instantiateLift_def, Once CL_Model_Fits_cases] >>
  rpt strip_tac >> gvs [] >>
  `!i. CL_push h' rho (i + (d+1)) = sigma i` by
    (simp [CL_Model_push_eq_cons, GSYM ADD1, CL_Semantics_cons_def, ADD_ASSOC]) >>
  `!i. CL_push h' rho (d + (i+1)) = sigma i` by
    (gen_tac >> `d + (i+1) = i + (d+1)` by decide_tac >> metis_tac []) >>
  first_x_assum (qspecl_then [`b`,`t`,`d+1`,`CL_push h' rho`,`rho'`,`R`] mp_tac) >>
  simp [] >> strip_tac >>
  `d + SUC (LENGTH ds) = d + 1 + LENGTH ds` by decide_tac >>
  simp [CL_Model_consN_cons] >> rpt conj_tac
  >- (irule CL_Model_Fits_cons >>
      conj_tac
      >- (qexists_tac `A'` >> simp [] >>
          qpat_assum `CL_SetTheory L` (fn hL =>
            qspecl_then [`cval`,`env`,`phi`,`vs`,`Ys`,`sigma`] mp_tac
              (MATCH_MP CL_Model_Denotes_instantiateLift_inv hL)) >>
          simp [] >> disch_then (qspecl_then [`h`,`d`,`rho`,`A'`] mp_tac) >>
          simp []) >>
      gvs [CL_Model_push_insAt]) >>
  fs [CL_Model_push_eq_cons]
QED

(* Lean: ConLeche.Model.iotaEq_inv  Model_RuleEqsSound.lean:771 *)
Theorem CL_Model_iotaEq_inv:
  !(findQ:CL_Name -> CL_ConstantInfo option) (cv:CL_ConstantVal) (mI:num) (rP:num) (rl:CL_RecRule) (e:CL_Expr).
    CL_iotaEq findQ cv mI rP rl = SOME e ==>
    (?(cvj:CL_ConstantVal) (cnP:num) (cnF:num) (iT:CL_Name) (pre:CL_Expr list) (idx:CL_Expr list) (pd:CL_Expr list) (fd:CL_Expr list) (rest:CL_Expr) (body:CL_Expr) (ctorBody:CL_Expr) (concl:CL_Expr) (u:CL_Level).
       findQ rl.ctor = SOME (CL_ConstantInfo_ctorInfo cvj cnP cnF iT) /\
       CL_Expr_stripPis rP cv.type = SOME (pre, rest) /\
       CL_Expr_stripPis (mI - rP + 1) rest = SOME (idx, body) /\
       CL_motiveLevelQ pre (mI - rP) body = SOME u /\
       CL_Expr_stripPis cnP
         (CL_Expr_instantiateLevelParams cvj.levelParams (CL_RecRule_ctorLevels rl cvj.levelParams) cvj.type) =
         SOME (pd, ctorBody) /\
       CL_Expr_stripPis rl.nfields
         (CL_Expr_instantiateLift ctorBody (REVERSE (CL_RecRule_iotaParams rl rP cnP)) 0) =
         SOME (fd, concl) /\
       LENGTH (CL_RecRule_iotaParams rl rP cnP) = cnP /\
       rP <= mI /\
       LENGTH (DROP cnP (CL_Expr_getAppArgs concl)) = mI - rP /\
       e =
         FOLDR CL_Expr_forallE
           (CL_Expr_app
              (CL_Expr_app
                 (CL_Expr_app (CL_Expr_const CL_eqName [u])
                    (CL_Expr_instantiateLift (CL_Expr_liftLooseBVars rl.nfields (mI - rP + 1) body)
                       (CL_Expr_mkAppN (CL_Expr_const rl.ctor (CL_RecRule_ctorLevels rl cvj.levelParams))
                          (MAP (\(x:CL_Expr). CL_Expr_liftLooseBVars rl.nfields 0 x)
                             (CL_RecRule_iotaParams rl rP cnP) ++
                             MAP (\(j:num). CL_Expr_bvar (rl.nfields - 1 - j)) (COUNT_LIST rl.nfields)) ::
                          REVERSE (DROP cnP (CL_Expr_getAppArgs concl)))
                       0))
                 (CL_Expr_mkAppN (CL_Expr_const cv.name (MAP CL_Level_param cv.levelParams))
                    (MAP (\(i:num). CL_Expr_bvar (rP + rl.nfields - 1 - i)) (COUNT_LIST rP) ++
                       DROP cnP (CL_Expr_getAppArgs concl) ++
                       [CL_Expr_mkAppN (CL_Expr_const rl.ctor (CL_RecRule_ctorLevels rl cvj.levelParams))
                          (MAP (\(x:CL_Expr). CL_Expr_liftLooseBVars rl.nfields 0 x)
                             (CL_RecRule_iotaParams rl rP cnP) ++
                             MAP (\(j:num). CL_Expr_bvar (rl.nfields - 1 - j)) (COUNT_LIST rl.nfields))])))
              (CL_Expr_mkAppN rl.rhs
                 (MAP (\(i:num). CL_Expr_bvar (rP + rl.nfields - 1 - i)) (COUNT_LIST rP) ++
                    MAP (\(j:num). CL_Expr_bvar (rl.nfields - 1 - j)) (COUNT_LIST rl.nfields))))
           (pre ++ fd))
Proof
  rpt gen_tac >> simp [CL_iotaEq_def] >>
  Cases_on `findQ rl.ctor` >> simp [] >> Cases_on `x` >> simp [] >>
  disch_then (choose_names [`pre`,`idx`,`pd`,`fd`,`rest`,`body`,`ctorBody`,`concl`,`u`] strip_assume_tac o MATCH_MP CL_iotaEqAt_inv) >>
  qexistsl_tac [`pre`,`idx`,`pd`,`fd`,`rest`,`body`,`ctorBody`,`concl`,`u`] >> simp [CL_iotaEqMk_def] >> fs []
QED

(* Lean: ConLeche.Model.consN_append  Model_RuleEqsSound.lean:815 *)
Theorem CL_Model_consN_append:
  !(L1:'V list) (L2:'V list) (rho:num -> 'V).
    CL_Model_consN (L1 ++ L2) rho = CL_Model_consN L2 (CL_Model_consN L1 rho)
Proof
  Induct >> simp [CL_Model_consN_def]
QED

(* Lean: ConLeche.Model.consN_lt  Model_RuleEqsSound.lean:821 *)
Theorem CL_Model_consN_lt:
  !(L:'V list) (rho:num -> 'V) (j:num). j < LENGTH L ==> CL_Model_consN L rho j = EL (LENGTH L - 1 - j) L
Proof
  rpt gen_tac >> disch_then (mp_tac o MATCH_MP CL_Model_consN_getElemQ) >>
  simp [oEL_EQ_EL]
QED

(* Lean: ConLeche.Model.consN_ge  Model_RuleEqsSound.lean:828 *)
Theorem CL_Model_consN_ge:
  !(L:'V list) (rho:num -> 'V) (j:num). LENGTH L <= j ==> CL_Model_consN L rho j = rho (j - LENGTH L)
Proof
  rpt strip_tac >>
  qspecl_then [`L`,`rho`,`j - LENGTH L`] mp_tac CL_Model_consN_shift >>
  `j - LENGTH L + LENGTH L = j` by decide_tac >> simp []
QED
