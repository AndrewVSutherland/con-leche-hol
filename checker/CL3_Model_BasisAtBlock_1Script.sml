Theory CL3_Model_BasisAtBlock_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Verify_EnvPreds CLT_Kernel_Name CLT_Verify_Denote_Pinned CLT_Kernel_Basis_Names CL_Kernel_Name_1
  CLT_Kernel_Expr CLT3_Kernel_Level CLT3_Kernel_Basis CLT_Kernel_Basis CLT3_Kernel_Canon CLT_Model_Env_Laws
  CLT_Kernel_CoreDefs CLT_Kernel_ExprOps CL3_Verify_PinRen_1 CL3_Verify_PinRen_2 CL3_Verify_PinRen_3
  CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3 CL3_Semantics_Decl_1 CL3_Model_Install_1
  CL3_Model_Install_2 CL3_Model_Install_3 CL3_Model_Install_4 CL3_Model_Install_5 CL3_Model_Install_6
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.PinPairs  Model_BasisAtBlock.lean:40 *)
Inductive CL_Model_PinPairs:
[CL_Model_PinPairs_nil:]
  (CL_Model_PinPairs kappa [] [])
[CL_Model_PinPairs_cons:]
  (!(p:CL_ConstantInfo) (p':CL_ConstantInfo) (ps:CL_ConstantInfo list) (ps':CL_ConstantInfo list).
     MEM (CL_ConstantInfo_name p) CL_reservedBasisNames /\
     CL_Verify_PinCopy p (CL_pinnedInfo (CL_ConstantInfo_name p)) /\
     CL_Verify_PinCopy p' (CL_pinnedInfo (CL_ConstantInfo_name p)) /\
     (kappa ==>
      (!(cv:CL_ConstantVal) (mI:num) (rP:num) (isK:bool) (rules:CL_RecRule list).
         p <> CL_ConstantInfo_recInfo cv mI rP isK rules) ==>
      p' = p) /\
     CL_Model_PinPairs kappa ps ps' ==>
     CL_Model_PinPairs kappa (p :: ps) (p' :: ps'))
End

(* Lean: ConLeche.Model.RenRel  Model_BasisAtBlock.lean:49 *)
Definition CL_Model_RenRel_def:
  CL_Model_RenRel (kappa:bool) (L0:CL_ConstantInfo list) (E:CL_Env) (env:CL_Env) (env':CL_Env) <=>
    CL_Verify_RenEnv env env' /\
    (!(c':CL_ConstantInfo).
       MEM c' env'.consts ==>
       (?(c:CL_ConstantInfo).
          MEM c env.consts /\
          (c' = c /\ CL_Env_findQ env' (CL_ConstantInfo_name c) = CL_Env_findQ env (CL_ConstantInfo_name c) \/
           CL_Env_findQ env (CL_ConstantInfo_name c) = SOME c /\
           CL_Env_findQ env' (CL_ConstantInfo_name c) = SOME c' /\
           MEM (CL_ConstantInfo_name c) CL_reservedBasisNames /\
           CL_Verify_PinCopy c (CL_pinnedInfo (CL_ConstantInfo_name c)) /\
           CL_Verify_PinCopy c' (CL_pinnedInfo (CL_ConstantInfo_name c))))) /\
    (!(n:CL_Name).
       IS_SOME (CL_Env_findQ E n) ==>
       CL_Env_findQ env n = CL_Env_findQ E n /\ CL_Env_findQ env' n = CL_Env_findQ E n) /\
    (kappa ==>
     (!(n:CL_Name) (ci:CL_ConstantInfo) (ci':CL_ConstantInfo).
        CL_Env_findQ env n = SOME ci ==>
        CL_Env_findQ env' n = SOME ci' ==>
        (!(cv:CL_ConstantVal) (mI:num) (rP:num) (isK:bool) (rules:CL_RecRule list).
           ci <> CL_ConstantInfo_recInfo cv mI rP isK rules) ==>
        ci' = ci)) /\
    (!(n:CL_Name) (ci:CL_ConstantInfo).
       CL_Env_findQ env n = SOME ci ==> ~IS_SOME (CL_Env_findQ E n) ==> MEM ci L0)
End

(* Lean: ConLeche.Model.constsRen_refl  Model_BasisAtBlock.lean:62 *)
Theorem CL_Model_constsRen_refl:
  !(cs:CL_ConstantInfo list). CL_Verify_ConstsRen cs cs
Proof
  Induct >> simp [CL_Verify_ConstsRen_nil] >>
  strip_tac >> irule CL_Verify_ConstsRen_cons >> simp [CL_Verify_ConstRen_def]
QED

(* Lean: ConLeche.Model.RenRel.refl  Model_BasisAtBlock.lean:66 *)
Theorem CL_Model_RenRel_refl:
  !(kappa:bool) (L0:CL_ConstantInfo list) (E:CL_Env). CL_Model_RenRel kappa L0 E E E
Proof
  simp [CL_Model_RenRel_def, CL_Verify_RenEnv_def, CL_Model_constsRen_refl] >>
  metis_tac []
QED

(* Lean: ConLeche.Model.name_ne_of_mem_of_none  Model_BasisAtBlock.lean:75 *)
Theorem CL_Model_name_ne_of_mem_of_none:
  !(env:CL_Env) (c0:CL_ConstantInfo) (n:CL_Name).
    MEM c0 env.consts ==> CL_Env_findQ env n = NONE ==> CL_ConstantInfo_name c0 <> n
Proof
  `!cs c n. MEM c cs ==> FIND (\x. CL_ConstantInfo_name x = n) cs = NONE ==>
              CL_ConstantInfo_name c <> n` suffices_by metis_tac [CL_Env_findQ_def] >>
  Induct >> simp [FIND_thm] >> rw [] >> fs [] >> metis_tac []
QED

Theorem CL_Model_pinPair_name[local]:
  !p p'. MEM (CL_ConstantInfo_name p) CL_reservedBasisNames /\
          CL_Verify_PinCopy p' (CL_pinnedInfo (CL_ConstantInfo_name p)) ==>
          CL_ConstantInfo_name p' = CL_ConstantInfo_name p
Proof
  metis_tac [CL_Verify_PinCopy_name, CL_Verify_pinnedInfo_name]
QED

Theorem CL_Model_pinPair_find_cons[local]:
  !env p n.
    CL_Env_findQ <| consts := p :: env.consts; tables := env.tables |> n =
    if CL_ConstantInfo_name p = n then SOME p else CL_Env_findQ env n
Proof
  simp [CL_Env_findQ_def, FIND_thm]
QED

Theorem CL_Model_pinPair_none[local]:
  !env env' n. CL_Verify_RenEnv env env' ==>
    (CL_Env_findQ env' n = NONE <=> CL_Env_findQ env n = NONE)
Proof
  rpt gen_tac >> disch_then (mp_tac o Q.SPEC `n` o MATCH_MP CL_Verify_RenEnv_isSome) >>
  Cases_on `CL_Env_findQ env' n` >> Cases_on `CL_Env_findQ env n` >> simp []
QED

(* Lean: ConLeche.Model.RenRel.cons  Model_BasisAtBlock.lean:81 *)
Theorem CL_Model_RenRel_cons:
  !(kappa:bool) (L0:CL_ConstantInfo list) (E:CL_Env) (env:CL_Env) (env':CL_Env).
    CL_Model_RenRel kappa L0 E env env' ==>
    (!(p:CL_ConstantInfo) (p':CL_ConstantInfo).
       MEM (CL_ConstantInfo_name p) CL_reservedBasisNames ==>
       CL_Verify_PinCopy p (CL_pinnedInfo (CL_ConstantInfo_name p)) ==>
       CL_Verify_PinCopy p' (CL_pinnedInfo (CL_ConstantInfo_name p)) ==>
       (kappa ==>
        (!(cv:CL_ConstantVal) (mI:num) (rP:num) (isK:bool) (rules:CL_RecRule list).
           p <> CL_ConstantInfo_recInfo cv mI rP isK rules) ==>
        p' = p) ==>
       MEM p L0 ==>
       CL_Env_findQ env (CL_ConstantInfo_name p) = NONE ==>
       CL_Model_RenRel kappa L0 E <| consts := (p :: env.consts) ; tables := env.tables |>
         <| consts := (p' :: env'.consts) ; tables := env'.tables |>)
Proof
  rpt strip_tac >>
  `CL_ConstantInfo_name p' = CL_ConstantInfo_name p` by (irule CL_Model_pinPair_name >> simp []) >>
  fs [CL_Model_RenRel_def] >>
  simp [CL_Model_pinPair_find_cons] >>
  rpt conj_tac
  >- (fs [CL_Verify_RenEnv_def] >> irule CL_Verify_ConstsRen_cons >>
      simp [CL_Verify_ConstRen_def])
  >- (rpt strip_tac >> fs []
      >- (qexists_tac `p` >> simp []) >>
      qpat_x_assum `!c'. MEM c' env'.consts ==> _` drule >>
      strip_tac >> qexists_tac `c` >>
      `CL_ConstantInfo_name p <> CL_ConstantInfo_name c` by
        metis_tac [CL_Model_name_ne_of_mem_of_none] >>
      fs [])
  >- (rpt strip_tac >>
      qpat_x_assum `!n. IS_SOME (CL_Env_findQ E n) ==> _` drule >> strip_tac >>
      Cases_on `CL_ConstantInfo_name p = n` >> gvs [])
  >- (rpt strip_tac >> Cases_on `CL_ConstantInfo_name p = n` >>
      fs [] >>
      qpat_x_assum `!n ci ci'. CL_Env_findQ env n = SOME ci ==> _`
        (qspecl_then [`n`, `ci`, `ci'`] mp_tac) >> simp [])
  >- (rpt strip_tac >> Cases_on `CL_ConstantInfo_name p = n` >>
      fs [] >>
      qpat_x_assum `!n ci. CL_Env_findQ env n = SOME ci ==> _`
        (qspecl_then [`n`, `ci`] mp_tac) >> simp [])
QED

(* Lean: ConLeche.Model.renRel_chain  Model_BasisAtBlock.lean:137 *)
Theorem CL_Model_renRel_chain:
  !(kappa:bool) (L0:CL_ConstantInfo list) (E:CL_Env) (L:CL_ConstantInfo list) (L':CL_ConstantInfo list).
    CL_Model_PinPairs kappa L L' ==>
    (!(p:CL_ConstantInfo). MEM p L ==> MEM p L0) ==>
    (!(env:CL_Env) (env':CL_Env) (env2':CL_Env).
       CL_Model_RenRel kappa L0 E env env' ==>
       CL_Semantics_BasisInstallRun env' L' env2' ==>
       (?(env2:CL_Env). CL_Semantics_BasisInstallRun env L env2 /\ CL_Model_RenRel kappa L0 E env2 env2'))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  qpat_x_assum `CL_Semantics_BasisInstallRun _ _ _` mp_tac >>
  qpat_x_assum `CL_Model_RenRel _ _ _ _ _` mp_tac >>
  qpat_x_assum `!p. MEM p L ==> _` mp_tac >>
  qid_spec_tac `env2'` >> qid_spec_tac `env'` >> qid_spec_tac `env` >>
  qpat_x_assum `CL_Model_PinPairs _ _ _` mp_tac >>
  MAP_EVERY qid_spec_tac [`L'`, `L`] >>
  ho_match_mp_tac CL_Model_PinPairs_ind >>
  conj_tac
  >- (simp [CL_Semantics_BasisInstallRun_def] >> metis_tac []) >>
  simp [CL_Semantics_BasisInstallRun_def, IS_NONE_EQ_NONE] >> rpt strip_tac >>
  `CL_ConstantInfo_name p' = CL_ConstantInfo_name p` by metis_tac [CL_Model_pinPair_name] >>
  `CL_Env_findQ env (CL_ConstantInfo_name p) = NONE` by
    metis_tac [CL_Model_pinPair_none, CL_Model_RenRel_def] >>
  qabbrev_tac `en = <|consts := p :: env.consts; tables := env.tables|>` >>
  qabbrev_tac `en' = <|consts := p' :: env'.consts; tables := env'.tables|>` >>
  `CL_Model_RenRel kappa L0 E en en'` by
    (unabbrev_all_tac >> irule CL_Model_RenRel_cons >> metis_tac []) >>
  first_x_assum (qspecl_then [`en`, `en'`, `env2'`] mp_tac) >>
  simp [] >> metis_tac []
QED

(* Lean: ConLeche.Model.pinPairs_of_ok  Model_BasisAtBlock.lean:158 *)
Theorem CL_Model_pinPairs_of_ok:
  !(kappa:bool) (block:CL_ConstantInfo list) (pins:CL_ConstantInfo list) (ins:CL_ConstantInfo list).
    CL_listBeqBy CL_pinCopyOk block pins ==>
    MAP (\(x:CL_ConstantInfo). (CL_ConstantInfo_toConstantVal x).levelParams) pins =
      MAP (\(x:CL_ConstantInfo). (CL_ConstantInfo_toConstantVal x).levelParams) ins ==>
    (!(p:CL_ConstantInfo).
       MEM p ins ==>
       MEM (CL_ConstantInfo_name p) CL_reservedBasisNames /\
       CL_pinnedInfo (CL_ConstantInfo_name p) = p /\
       (kappa ==>
        (!(cv:CL_ConstantVal) (mI:num) (rP:num) (isK:bool) (rules:CL_RecRule list).
           p <> CL_ConstantInfo_recInfo cv mI rP isK rules) ==>
        (CL_ConstantInfo_toConstantVal p).levelParams = [] /\ CL_ConstantInfo_atLps p [] = p)) ==>
    CL_Model_PinPairs kappa ins
      (MAP2
         (\(pin:CL_ConstantInfo) (c:CL_ConstantInfo).
            CL_ConstantInfo_atLps pin (CL_ConstantInfo_toConstantVal c).levelParams)
         ins
         block)
Proof
  gen_tac >> Induct_on `block` >> Cases_on `pins` >> Cases_on `ins` >>
  simp [CL_listBeqBy_def, CL_Model_PinPairs_nil, CL_pinCopyOk_def] >>
  rpt strip_tac >> irule CL_Model_PinPairs_cons >>
  rename1 `CL_ConstantInfo_atLps p (CL_ConstantInfo_toConstantVal c).levelParams` >>
  `MEM (CL_ConstantInfo_name p) CL_reservedBasisNames /\
   CL_pinnedInfo (CL_ConstantInfo_name p) = p /\
   (kappa ==> (!cv mI rP isK rules. p <> CL_ConstantInfo_recInfo cv mI rP isK rules) ==>
     (CL_ConstantInfo_toConstantVal p).levelParams = [] /\ CL_ConstantInfo_atLps p [] = p)`
      by metis_tac [] >>
  `CL_Verify_PinCopy p (CL_pinnedInfo (CL_ConstantInfo_name p))` by
    metis_tac [CL_Model_pinCopy_self] >>
  simp [] >> rpt conj_tac
  >- (rpt strip_tac >>
      `(CL_ConstantInfo_toConstantVal p).levelParams = [] /\ CL_ConstantInfo_atLps p [] = p`
        by (qpat_x_assum `kappa ==> _ ==> _ /\ _` mp_tac >> simp []) >>
      `(CL_ConstantInfo_toConstantVal c).levelParams = []` by fs [] >> simp [])
  >- (simp [CL_Verify_PinCopy_def, CL_Verify_atLps_cv, CL_ConstantVal_atLps_def] >>
      fs [CL_nodup_of_nameNodup])
  >- (first_x_assum irule >> metis_tac [])
QED

(* Lean: ConLeche.Model.ctorFamily_ind_congr  Model_BasisAtBlock.lean:195 *)
Theorem CL_Model_ctorFamily_ind_congr:
  !(find1:CL_Name -> CL_ConstantInfo option) (find2:CL_Name -> CL_ConstantInfo option) (cvj:CL_ConstantVal).
    (!(TT:CL_Name) (us':CL_Level list).
       CL_Expr_getAppFn (CL_Expr_piResult cvj.type) = CL_Expr_const TT us' ==>
       (!(cv:CL_ConstantVal) (caps:CL_IndCaps).
          find1 TT = SOME (CL_ConstantInfo_indInfo cv caps) <=>
            find2 TT = SOME (CL_ConstantInfo_indInfo cv caps))) ==>
    CL_Model_ctorTypeFamily find1 cvj = CL_Model_ctorTypeFamily find2 cvj
Proof
  rpt strip_tac >> simp [CL_Model_ctorTypeFamily_def] >>
  Cases_on `CL_Expr_getAppFn (CL_Expr_piResult cvj.type)` >> gvs [] >>
  rename1 `CL_ctorFamily find1 n` >>
  Cases_on `find1 n` >> Cases_on `find2 n` >>
  gvs [CL_ctorFamily_def] >> rpt CASE_TAC >> gvs [] >> metis_tac []
QED
