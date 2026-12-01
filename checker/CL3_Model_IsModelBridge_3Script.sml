Theory CL3_Model_IsModelBridge_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Kernel_Basis_Names CLT_Kernel_Expr CLT_Kernel_Name CLT_SetTheory_Derive_Graphs CLT3_IsModel
  CL_Verify_EnvGuards_1 CLT_Kernel_CoreDefs CLT_SetTheory_Core CLT_Verify_Level CL_Verify_EnvGuards_2
  CLT_SetTheory_Derive_Univ CLT_Kernel_Level CLT_SetModel_Ops CL_Kernel_Name_1 CLT3_Kernel_Inductives_IotaRead
  CLT_SetTheory_Derive_Pt CL_SetModel_Ops_1 CLT_SetTheory_Derive_TypeU CL3_Denotes_1 CL3_Verify_Resolves_1
  CL3_Verify_Resolves_2 CL3_Verify_Resolves_3 CL3_SetModel_Ops_1 CL3_SetModel_Ops_2 CL3_Model_RuleEqsSound_1
  CL3_Model_RuleEqsSound_2 CL3_Model_RuleEqsSound_3 CL3_Model_RuleEqsSound_4 CL3_Model_RuleEqsSound_5
  CL3_Model_RuleEqsSound_6 CL3_Model_IsModelBridge_1 CL3_Model_IsModelBridge_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem denotes_const_exists:
  CL_Env_findQ env n = SOME ci /\
  LENGTH us = LENGTH (CL_ConstantInfo_toConstantVal ci).levelParams ==>
  ?X. CL_Denotes L cval env phi rho (CL_Expr_const n us) X
Proof
  metis_tac [CL_Denotes_const]
QED

Theorem denotes_app_exists:
  (?F. CL_Denotes L cval env phi rho f F) /\
  (?X. CL_Denotes L cval env phi rho a X) ==>
  ?Y. CL_Denotes L cval env phi rho (CL_Expr_app f a) Y
Proof
  metis_tac [CL_Denotes_app]
QED

(* Lean: ConLeche.Denotes_natLit  Model_IsModelBridge.lean:163 *)
Theorem CL_Denotes_natLit:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(cval:CL_Name -> (CL_Name -> num) -> 'V) (env:CL_Env) (phi:CL_Name -> num).
       CL_natLitSupported env ==>
       (!(rho:num -> 'V) (n:num).
          ?(X:'V). CL_Denotes L cval env phi rho (CL_Expr_lit (CL_Literal_natVal n)) X))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >>
  disch_then (strip_assume_tac o MATCH_MP CL_natLitSupported_inv) >>
  gen_tac >>
  ‘?X. CL_Denotes L cval env phi rho (CL_Expr_const CL_natZeroName []) X’ by
    (irule denotes_const_exists >> simp [CL_ConstantInfo_toConstantVal_def] >> metis_tac []) >>
  ‘?X. CL_Denotes L cval env phi rho (CL_Expr_const CL_natSuccName []) X’ by
    (irule denotes_const_exists >> simp [CL_ConstantInfo_toConstantVal_def] >> metis_tac []) >>
  Induct_on ‘n’ >>
  irule (GEN_ALL (prove (
    “(?X. CL_Denotes L cval env phi rho (CL_natLitToConstructor n) X) ==>
        ?X. CL_Denotes L cval env phi rho (CL_Expr_lit (CL_Literal_natVal n)) X”,
    metis_tac [CL3_Denotes_1Theory.CL_Denotes_natLit]))) >>
  simp [CL_natLitToConstructor_def] >> metis_tac [denotes_app_exists]
QED

(* Lean: ConLeche.Denotes_strLit  Model_IsModelBridge.lean:175 *)
Theorem CL_Denotes_strLit:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(cval:CL_Name -> (CL_Name -> num) -> 'V) (env:CL_Env) (phi:CL_Name -> num).
       CL_strLitSupported env ==>
       (!(rho:num -> 'V) (s:CL_String).
          ?(X:'V). CL_Denotes L cval env phi rho (CL_Expr_lit (CL_Literal_strVal s)) X))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >>
  disch_then (strip_assume_tac o MATCH_MP CL_strLitSupported_inv) >> rpt gen_tac >>
  ‘!n us. (?ci. CL_Env_findQ env n = SOME ci /\
                 LENGTH us = LENGTH (CL_ConstantInfo_toConstantVal ci).levelParams) ==>
          ?X. CL_Denotes L cval env phi rho (CL_Expr_const n us) X’ by
    metis_tac [denotes_const_exists] >>
  ‘?X. CL_Denotes L cval env phi rho (CL_Expr_const CL_listNilName [CL_Level_zero]) X’ by
    (first_x_assum irule >> qexists_tac ‘ciN’ >> simp []) >>
  ‘?X. CL_Denotes L cval env phi rho (CL_Expr_const CL_listConsName [CL_Level_zero]) X’ by
    (first_x_assum irule >> qexists_tac ‘ciC’ >> simp []) >>
  ‘?X. CL_Denotes L cval env phi rho (CL_Expr_const CL_charName []) X’ by
    (first_x_assum irule >> qexists_tac ‘ciH’ >> simp []) >>
  ‘?X. CL_Denotes L cval env phi rho (CL_Expr_const CL_charOfNatName []) X’ by
    (first_x_assum irule >> qexists_tac ‘ciF’ >> simp []) >>
  ‘?X. CL_Denotes L cval env phi rho (CL_Expr_const CL_stringOfListName []) X’ by
    (first_x_assum irule >> qexists_tac ‘ciO’ >> simp []) >>
  ‘!cs. ?X. CL_Denotes L cval env phi rho
    (FOLDR (\c e. CL_Expr_app
       (CL_Expr_app
         (CL_Expr_app (CL_Expr_const CL_listConsName [CL_Level_zero]) (CL_Expr_const CL_charName []))
         (CL_Expr_app (CL_Expr_const CL_charOfNatName [])
           (CL_Expr_lit (CL_Literal_natVal (CL_Char_toNat c))))) e)
      (CL_Expr_app (CL_Expr_const CL_listNilName [CL_Level_zero]) (CL_Expr_const CL_charName [])) cs) X’ by
    (Induct >> simp [] >> rpt gen_tac >>
     rpt (irule denotes_app_exists >> conj_tac) >>
     simp [CL_Denotes_natLit]) >>
  ‘?X. CL_Denotes L cval env phi rho (CL_strLitToConstructor s) X’ by
    (simp [CL_strLitToConstructor_def] >> irule denotes_app_exists >>
     simp []) >>
  metis_tac [CL3_Denotes_1Theory.CL_Denotes_strLit]
QED

(* Lean: ConLeche.Denotes_of_resolves  Model_IsModelBridge.lean:204 *)
Theorem CL_Denotes_of_resolves:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(cval:CL_Name -> (CL_Name -> num) -> 'V) (env:CL_Env) (phi:CL_Name -> num) (e:CL_Expr) (rho:num -> 'V).
       CL_Expr_Resolves env e ==> (?(v:'V). CL_Denotes L cval env phi rho e v))
Proof
  rpt gen_tac >> strip_tac >> ntac 3 gen_tac >>
  Induct_on ‘e’ >> simp [CL_Expr_Resolves_def] >>
  TRY (metis_tac [CL_Denotes_bvar, CL_Denotes_sort, denotes_const_exists])
  >- metis_tac [denotes_app_exists]
  >- (rpt strip_tac >>
      ‘?FF. !x. CL_Denotes L cval env phi (CL_push x rho) e' (FF x)’ by
        (simp [GSYM SKOLEM_THM] >> metis_tac []) >>
      metis_tac [CL_Denotes_lam])
  >- (rpt strip_tac >>
      ‘?BB. !x. CL_Denotes L cval env phi (CL_push x rho) e' (BB x)’ by
        (simp [GSYM SKOLEM_THM] >> metis_tac []) >>
      metis_tac [CL_Denotes_pi])
  >- metis_tac [CL_Denotes_letE]
  >- (gen_tac >> rename1 ‘!rho. _ ==> ?v. CL_Denotes L cval env phi rho (CL_Expr_lit lit) v’ >>
      Cases_on ‘lit’ >> simp [CL_Expr_Resolves_def] >>
      metis_tac [CL_Denotes_natLit, CL_Denotes_strLit])
  >- metis_tac [CL_Denotes_proj_table, IS_SOME_EXISTS]
QED

(* Lean: ConLeche.find?_name  Model_IsModelBridge.lean:238 *)
Theorem CL_findQ_name:
  !(env:CL_Env) (n:CL_Name) (ci:CL_ConstantInfo).
    CL_Env_findQ env n = SOME ci ==> CL_ConstantInfo_name ci = n
Proof
  rpt gen_tac >> simp [CL_Env_findQ_def] >>
  ‘!xs. FIND (\x. CL_ConstantInfo_name x = n) xs = SOME ci ==>
        CL_ConstantInfo_name ci = n’ by (Induct >> rw [FIND_thm] >> gvs []) >>
  first_x_assum (qspec_then ‘env.consts’ ACCEPT_TAC)
QED

(* Lean: ConLeche.ctorLevels_length  Model_IsModelBridge.lean:243 *)
Theorem CL_ctorLevels_length:
  !(rl:CL_RecRule) (lps:CL_Name list). LENGTH (CL_RecRule_ctorLevels rl lps) = CL_recFireLevelCount rl lps
Proof
  rpt gen_tac >> Cases_on ‘rl.fire’ >>
  simp [CL_RecRule_ctorLevels_def, CL_recFireLevelCount_def]
QED

(* Lean: ConLeche.eval_tele  Model_IsModelBridge.lean:248 *)
Theorem CL_eval_tele:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(cval:CL_Name -> (CL_Name -> num) -> 'V) (env:CL_Env).
       CL_CvalLocal cval env ==>
       (!(model:CL_Name -> num list -> 'V).
          CL_AgreesOn L model cval env ==>
          (!(phi:CL_Name -> num) (B:CL_Expr) (ds:CL_Expr list) (rho:num -> 'V).
             (!(d:CL_Expr). MEM d ds ==> CL_Expr_Resolves env d) ==>
             (!(vs:'V list) (rho':num -> 'V).
                LENGTH vs = LENGTH ds ==>
                CL_Model_Fits L cval env phi rho (FOLDR CL_Expr_forallE B ds) vs rho' B ==>
                L.Mem (CL_Expr_eval L model phi rho' B) (CL_SetTheory_univZero L) /\
                L.Mem (CL_SetTheory_pt L) (CL_Expr_eval L model phi rho' B)) ==>
             L.Mem (CL_Expr_eval L model phi rho (FOLDR CL_Expr_forallE B ds)) (CL_SetTheory_univZero L) /\
             L.Mem (CL_SetTheory_pt L) (CL_Expr_eval L model phi rho (FOLDR CL_Expr_forallE B ds)))))
Proof
  rpt gen_tac >> disch_tac >> rpt gen_tac >> disch_tac >>
  gen_tac >> disch_tac >> ntac 2 gen_tac >> Induct_on ‘ds’
  >- (simp [] >> metis_tac [CL_Model_Fits_nil]) >>
  simp [MEM, DISJ_IMP_THM, FORALL_AND_THM] >> rpt gen_tac >> strip_tac >> disch_tac >>
  ‘?A. CL_Denotes L cval env phi rho h A’ by
    metis_tac [CL_Denotes_of_resolves] >>
  sg ‘!x. L.Mem x A ==>
       L.Mem (CL_Expr_eval L model phi (CL_push x rho) (FOLDR CL_Expr_forallE B ds))
         (CL_SetTheory_univZero L) /\
       L.Mem (CL_SetTheory_pt L)
         (CL_Expr_eval L model phi (CL_push x rho) (FOLDR CL_Expr_forallE B ds))’
  >- (gen_tac >> disch_tac >>
     first_x_assum (qspec_then ‘CL_push x rho’
       (match_mp_tac o CONV_RULE (REWR_CONV AND_IMP_INTRO))) >>
     conj_tac >- first_assum ACCEPT_TAC >>
     rpt gen_tac >> disch_tac >> disch_tac >>
     first_x_assum (qspecl_then [‘x::vs’, ‘rho'’] mp_tac) >>
     simp [] >> metis_tac [CL_Model_Fits_cons]) >>
  ‘CL_Expr_eval L model phi rho h = A’ by metis_tac [CL_eval_of_Denotes] >>
  simp [CL_Expr_eval_def] >> conj_tac
  >- (‘CL_SetModel_piV L A
        (\x. CL_Expr_eval L model phi (CL_push x rho) (FOLDR CL_Expr_forallE B ds)) =
      CL_SetModel_piR L 0 A
        (\x. CL_Expr_eval L model phi (CL_push x rho) (FOLDR CL_Expr_forallE B ds))’ by
         (irule CL_SetModel_piV_eq_zero >> simp []) >>
      simp [CL_SetModel_piR_zero_mem_univZero]) >>
  qpat_x_assum ‘CL_SetTheory L’ (fn hL =>
    qspecl_then [‘A’,
      ‘\x. CL_Expr_eval L model phi (CL_push x rho) (FOLDR CL_Expr_forallE B ds)’]
      mp_tac (MATCH_MP CL_SetModel_pt_mem_piV_iff hL)) >>
  simp [CL_SetTheory_IsTy_def] >> metis_tac []
QED
