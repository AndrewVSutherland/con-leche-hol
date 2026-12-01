Theory CL3_Model_BasisRename_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Model_Env_Laws CLT_Term_Syntax CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_Level
  CLT_SetTheory_Core CLT_Verify_Denote CLT_Kernel_CoreDefs CLT_Kernel_ExprOps CLT_Model_Env_EnvModel
  CLT_Verify_Level CLT_Verify_Denote_OpenVars CLT_SetTheory_Derive_Pt CLT_Semantics_Interp
  CLT_Semantics_WellDenoted CLT_SetTheory_Derive_Univ CLT_Kernel_Inductives_IotaEq CLT_Kernel_Basis
  CLT_Verify_Denote_Pinned CL3_Model_Env_Laws_1 CL3_Kernel_CoreDefs_1 CL3_Verify_PinRen_1 CL3_Verify_PinRen_2
  CL3_Verify_PinRen_3 CL3_Model_BasisRename_1 CL3_Model_BasisRename_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.famNZ_of_ctorFamily  Model_BasisRename.lean:200 *)
Theorem CL_Model_famNZ_of_ctorFamily:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (acval':CL_Name -> (CL_Name -> num) -> CL_Term_Term) (env:CL_Env) (env':CL_Env) (phi:CL_Name -> num) (cvj:CL_ConstantVal) (us:CL_Level list).
       CL_Model_ctorTypeFamily (CL_Env_findQ env') cvj = CL_Model_ctorTypeFamily (CL_Env_findQ env) cvj ==>
       (!(d:num) (e:CL_Expr). CL_Verify_denote acval' env' phi d e = CL_Verify_denote acval env phi d e) ==>
       (CL_Model_FamNZ L acval' env' phi cvj us <=> CL_Model_FamNZ L acval env phi cvj us))
Proof
  rw [CL_Model_FamNZ_def]
QED

(* Lean: ConLeche.Model.RuleRen  Model_BasisRename.lean:210 *)
Definition CL_Model_RuleRen_def:
  CL_Model_RuleRen (L:'V CL_SetTheory_ops) (env:CL_Env) (env':CL_Env)
    (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (m':CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (phi:CL_Name -> num)
    (n:CL_Name)
    (cv:CL_ConstantVal)
    (cv':CL_ConstantVal)
    (mI:num)
    (rP:num)
    (isK:bool)
    (rl:CL_RecRule)
    (rl':CL_RecRule) <=>
    (!(d:num) (e:CL_Expr). CL_Verify_denote m' env' phi d e = CL_Verify_denote m env phi d e) /\
    LENGTH cv'.levelParams = LENGTH cv.levelParams /\
    (!(us:CL_Level list).
       LENGTH us = LENGTH cv.levelParams ==>
       CL_Expr_instantiateLevelParams cv'.levelParams us cv'.type =
         CL_Expr_instantiateLevelParams cv.levelParams us cv.type) /\
    (!(us:CL_Level list).
       LENGTH us = LENGTH cv.levelParams ==>
       CL_Expr_instantiateLevelParams cv'.levelParams us rl'.rhs =
         CL_Expr_instantiateLevelParams cv.levelParams us rl.rhs) /\
    rl'.ctor = rl.ctor /\
    rl'.nfields = rl.nfields /\
    (!(lvls:CL_Level list) (pins:CL_Expr list).
       rl'.fire = CL_RecRuleFire_nested lvls pins <=> rl.fire = CL_RecRuleFire_nested lvls pins) /\
    (rl'.fire = CL_RecRuleFire_plain <=> rl.fire = CL_RecRuleFire_plain) /\
    (!(lvls:CL_Level list) (pins:CL_Expr list). rl.fire = CL_RecRuleFire_nested lvls pins ==> cv' = cv) /\
    (!(us:CL_Level list).
       LENGTH us = LENGTH cv.levelParams ==>
       m' n (CL_Level_substFn phi cv'.levelParams us) = m n (CL_Level_substFn phi cv.levelParams us)) /\
    (!(cvj':CL_ConstantVal) (cnP:num) (cnF:num) (iT:CL_Name).
       CL_Env_findQ env' rl.ctor = SOME (CL_ConstantInfo_ctorInfo cvj' cnP cnF iT) ==>
       (?(cvj:CL_ConstantVal).
          CL_Env_findQ env rl.ctor = SOME (CL_ConstantInfo_ctorInfo cvj cnP cnF iT) /\
          LENGTH cvj'.levelParams = LENGTH cvj.levelParams /\
          (!(usj:CL_Level list).
             LENGTH usj = LENGTH cvj.levelParams ==>
             CL_Expr_instantiateLevelParams cvj'.levelParams usj cvj'.type =
               CL_Expr_instantiateLevelParams cvj.levelParams usj cvj.type) /\
          (!(usj:CL_Level list).
             LENGTH usj = LENGTH cvj.levelParams ==>
             m' rl.ctor (CL_Level_substFn phi cvj'.levelParams usj) =
               m rl.ctor (CL_Level_substFn phi cvj.levelParams usj)) /\
          (IS_SOME (CL_Expr_stripPis (cnP + rl.nfields) cvj'.type) <=>
             IS_SOME (CL_Expr_stripPis (cnP + rl.nfields) cvj.type)) /\
          (!(us:CL_Level list).
             LENGTH us = LENGTH cv.levelParams ==>
             FST (CL_recFireComparands rl' cnP cv'.levelParams us cvj'.levelParams [] rP) =
               FST (CL_recFireComparands rl cnP cv.levelParams us cvj.levelParams [] rP)) /\
          (!(us:CL_Level list).
             LENGTH us = LENGTH cv.levelParams ==>
             (!(a:CL_Level list).
                LENGTH a = LENGTH cvj.levelParams ==>
                (CL_Level_substFn phi cvj'.levelParams a =
                   CL_Level_substFn phi cvj'.levelParams
                     (FST (CL_recFireComparands rl cnP cv.levelParams us cvj.levelParams [] rP)) <=>
                   CL_Level_substFn phi cvj.levelParams a =
                     CL_Level_substFn phi cvj.levelParams
                       (FST (CL_recFireComparands rl cnP cv.levelParams us cvj.levelParams [] rP))))) /\
          (~isK ==>
           (!(us:CL_Level list). CL_Model_FamNZ L m' env' phi cvj' us <=> CL_Model_FamNZ L m env phi cvj us))))
End

val basis_intro = rpt (gen_tac ORELSE disch_then strip_assume_tac);

val basis_finish = gvs [] >> TRY (FIRST_ASSUM ACCEPT_TAC);

val basis_ctor =
  rename1 `CL_Env_findQ env' _ = SOME (CL_ConstantInfo_ctorInfo cvj' cnP cnF iT)` >>
  qpat_x_assum `!c p f i. CL_Env_findQ _ _ = SOME (CL_ConstantInfo_ctorInfo c p f i) ==> ?cj. _`
    (qspecl_then [`cvj'`,`cnP`,`cnF`,`iT`] mp_tac)
  >> impl_tac >- gvs [] >> strip_tac >> rename1 `LENGTH cvj'.levelParams = LENGTH cvj.levelParams`;

val basis_us =
  `LENGTH us = LENGTH (cv:CL_ConstantVal).levelParams` by fs [];

val basis_usj =
  `LENGTH usj = LENGTH (cvj:CL_ConstantVal).levelParams` by fs [];

(* Lean: ConLeche.Model.recRuleExtra_ren  Model_BasisRename.lean:251 *)
Theorem CL_Model_recRuleExtra_ren:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (env':CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(m':CL_Name -> (CL_Name -> num) -> CL_Term_Term).
          CL_Model_EnvModel L env' m' ==>
          (!(phi:CL_Name -> num) (n:CL_Name) (cv:CL_ConstantVal) (cv':CL_ConstantVal) (mI:num) (rP:num) (isK:bool) (rl:CL_RecRule) (rl':CL_RecRule).
             CL_Model_RuleRen L env env' m m' phi n cv cv' mI rP isK rl rl' ==>
             CL_Model_RecRuleExtra L env m phi n cv mI rP isK rl ==>
             CL_Model_RecRuleExtra L env' m' phi n cv' mI rP isK rl')))
Proof
  rewrite_tac [CL_Model_RuleRen_def, CL_Model_RecRuleExtra_def]
  >> basis_intro >> basis_us
  >> qpat_x_assum `!u. _ ==> !TVa. _ ==> _`
       (qspec_then `us` mp_tac)
  >> impl_tac >- basis_finish
  >> disch_then (qspec_then `TVa` mp_tac)
  >> impl_tac >- basis_finish
  >> strip_tac >> conj_tac
  >- (strip_tac >> basis_finish)
  >> basis_intro >> basis_ctor
  >> qpat_x_assum `!cj p f i. _ ==> IS_SOME _ /\ _`
       (qspecl_then [`cvj`,`cnP`,`cnF`,`iT`] mp_tac)
  >> impl_tac >- basis_finish
  >> strip_tac >> conj_tac >- basis_finish
  >> strip_tac
  >> qpat_x_assum `~isK ==> _ /\ _` mp_tac
  >> impl_tac >- basis_finish >> strip_tac
  >> rpt conj_tac
  >- basis_finish
  >- (basis_intro >> basis_usj
      >> qpat_x_assum `CL_Model_FamNZ L m env phi cvj _ ==> !u. _`
           mp_tac
      >> impl_tac >- basis_finish
      >> disch_then (qspec_then `usj` mp_tac)
      >> impl_tac >- basis_finish
      >> disch_then (qspec_then `TVja` mp_tac)
      >> impl_tac >- basis_finish
      >> disch_then (qspecl_then [`rho`,`xs`,`ys`,`restR`,`restC`] mp_tac)
      >> ntac 7 (impl_tac >- basis_finish)
      >> strip_tac
      >> rename1 `LENGTH us2 = LENGTH (cvj:CL_ConstantVal).levelParams`
      >> qexistsl_tac [`us2`, `ys'`, `TVja'`, `restC'`] >> basis_finish)
  >> basis_intro >> basis_usj
  >> qpat_x_assum `!u. LENGTH u = LENGTH (cvj:CL_ConstantVal).levelParams ==> CL_Level_substFn _ _ _ = _ ==> !t. _`
       (qspec_then `usj` mp_tac)
  >> ntac 2 (impl_tac >- basis_finish)
  >> disch_then (qspec_then `TVja` mp_tac)
  >> impl_tac >- basis_finish
  >> strip_tac >> conj_tac >- basis_finish
  >> basis_intro
  >> qpat_x_assum `!r a b c d. _ ==> _`
       (qspecl_then [`rho`,`xs`,`ys`,`restR`,`restC`] mp_tac)
  >> ntac 6 (impl_tac >- basis_finish)
  >> impl_tac >- basis_finish
  >> impl_tac >- (basis_intro >> `cv' = cv` by metis_tac [] >> basis_finish)
  >> basis_finish
QED

Theorem basis_fire_count:
  !rl cnP lps us cvjLps args rP.
    LENGTH (FST (CL_recFireComparands rl cnP lps us cvjLps args rP)) =
    CL_recFireLevelCount rl cvjLps
Proof
  rpt gen_tac >> Cases_on `(rl:CL_RecRule).fire`
  >> simp [CL_recFireComparands_def, CL_recFireLevelCount_def]
QED

(* Lean: ConLeche.Model.recRuleFit_ren  Model_BasisRename.lean:295 *)
Theorem CL_Model_recRuleFit_ren:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (env':CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(m':CL_Name -> (CL_Name -> num) -> CL_Term_Term).
          CL_Model_EnvModel L env' m' ==>
          (!(phi:CL_Name -> num) (n:CL_Name) (cv:CL_ConstantVal) (cv':CL_ConstantVal) (mI:num) (rP:num) (isK:bool) (rl:CL_RecRule) (rl':CL_RecRule).
             CL_Model_RuleRen L env env' m m' phi n cv cv' mI rP isK rl rl' ==>
             CL_Model_RecRuleFit L env m phi cv mI rP rl ==>
             CL_Model_RecRuleFit L env' m' phi cv' mI rP rl')))
Proof
  rewrite_tac [CL_Model_RuleRen_def, CL_Model_RecRuleFit_def, CL_Model_RecRuleLevels_def]
  >> basis_intro >> conj_tac
  >- (basis_intro >> basis_ctor
      >> qpat_x_assum `!u. _ ==> FST (CL_recFireComparands _ _ _ _ _ _ _) = _`
           (qspec_then `MAP CL_Level_param (cv:CL_ConstantVal).levelParams` mp_tac)
      >> simp [] >> disch_then (mp_tac o AP_TERM ``LENGTH : CL_Level list -> num``)
      >> simp [basis_fire_count] >> metis_tac [])
  >> basis_intro >> basis_us >> basis_ctor >> basis_usj
  >> `CL_Model_RuleParamsRead L env m phi cv rP cnP us rl rho xs ps` by
     (qpat_x_assum `CL_Model_RuleParamsRead L env' m' phi cv' rP cnP us rl' rho xs ps` mp_tac
      >> rewrite_tac [CL_Model_RuleParamsRead_def]
      >> `rl'.fire = rl.fire \/ (~(?lvls pins. rl'.fire = CL_RecRuleFire_nested lvls pins) /\
                                 ~(?lvls pins. rl.fire = CL_RecRuleFire_nested lvls pins))` by metis_tac []
      >> Cases_on `(rl:CL_RecRule).fire` >> Cases_on `(rl':CL_RecRule).fire`
      >> gvs [] >> metis_tac [])
  >> qpat_x_assum `!u. _ ==> !TVa. _ ==> !(cj:CL_ConstantVal) p f i. _`
       (qspecl_then [`us`] mp_tac)
  >> impl_tac >- basis_finish >> disch_then (qspec_then `TVa` mp_tac)
  >> impl_tac >- basis_finish
  >> disch_then (qspecl_then [`cvj`,`cnP`,`cnF`,`iT`] mp_tac)
  >> impl_tac >- basis_finish >> disch_then (qspec_then `usj` mp_tac)
  >> ntac 2 (impl_tac >- basis_finish)
  >> disch_then (qspec_then `TVja` mp_tac)
  >> impl_tac >- basis_finish
  >> disch_then (qspecl_then [`rho`,`xs`,`ps`,`mid`] mp_tac)
  >> ntac 5 (impl_tac >- basis_finish)
  >> basis_finish
QED

(* Lean: ConLeche.Model.recRuleLaw_ren  Model_BasisRename.lean:326 *)
Theorem CL_Model_recRuleLaw_ren:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (env':CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(m':CL_Name -> (CL_Name -> num) -> CL_Term_Term).
          CL_Model_EnvModel L env' m' ==>
          (!(phi:CL_Name -> num) (n:CL_Name) (cv:CL_ConstantVal) (cv':CL_ConstantVal) (mI:num) (rP:num) (isK:bool) (rl:CL_RecRule) (rl':CL_RecRule).
             CL_Model_RuleRen L env env' m m' phi n cv cv' mI rP isK rl rl' ==>
             CL_Model_RecRuleLaw L env m phi n cv mI rP isK rl ==>
             CL_Model_RecRuleLaw L env' m' phi n cv' mI rP isK rl')))
Proof
  basis_intro
  >> `CL_Model_RecRuleExtra L env' m' phi n cv' mI rP isK rl' /\
       CL_Model_RecRuleFit L env' m' phi cv' mI rP rl'` by
      (fs [CL_Model_RecRuleLaw_def] >>
       metis_tac [CL_Model_recRuleExtra_ren, CL_Model_recRuleFit_ren])
  >> qpat_x_assum `CL_Model_RecRuleLaw L env _ _ _ _ _ _ _ _` mp_tac
  >> qpat_x_assum `CL_Model_RuleRen _ _ _ _ _ _ _ _ _ _ _ _ _ _` mp_tac
  >> rewrite_tac [CL_Model_RecRuleLaw_def, CL_Model_RuleRen_def]
  >> ntac 2 (disch_then strip_assume_tac)
  >> conj_tac >- (FIRST_ASSUM ACCEPT_TAC)
  >> reverse conj_tac >- simp []
  >> basis_intro >> basis_us
  >> qpat_x_assum `!u. _ ==> ?Ra. _` (qspec_then `us` mp_tac)
  >> impl_tac >- basis_finish >> strip_tac
  >> qexists_tac `Ra`
  >> conj_tac >- basis_finish
  >> conj_tac >- basis_finish
  >> conj_tac
  >- (basis_intro
      >> `rl.fire = CL_RecRuleFire_nested lvls pins` by metis_tac []
      >> `cv' = cv` by metis_tac []
      >> qpat_x_assum `!ls ps. _ ==> !i. _`
           (qspecl_then [`lvls`,`pins`] mp_tac)
      >> impl_tac >- basis_finish >> disch_then (qspec_then `i` mp_tac)
      >> basis_finish)
  >> basis_intro >> basis_ctor >> basis_usj
  >> qpat_x_assum `CL_Level_substFn phi cvj'.levelParams usj = _`
       (fn h =>
          `CL_Level_substFn phi cvj.levelParams usj =
           CL_Level_substFn phi cvj.levelParams
             (FST (CL_recFireComparands rl cnP cv.levelParams us cvj.levelParams [] rP))`
          by (ASSUME_TAC h >> basis_finish))
  >> qpat_x_assum `!u. _ ==> !a. _ ==> (CL_Level_substFn _ _ _ = _ <=> _)` kall_tac
  >> qpat_x_assum `!cj p f i. _ ==> !u r x y t j a b. _`
       (qspecl_then [`cvj`,`cnP`,`cnF`,`iT`] mp_tac)
  >> impl_tac >- basis_finish
  >> disch_then (qspecl_then [`usj`,`rho`,`xs`,`ys`,`TVa`,`TVja`,`restR`,`restC`] mp_tac)
  >> ntac 10 (impl_tac >- basis_finish)
  >> basis_finish
QED

(* Lean: ConLeche.Model.substFn_pos  Model_BasisRename.lean:357 *)
Theorem CL_Model_substFn_pos:
  !(phi:CL_Name -> num) (ks:CL_Name list) (ks':CL_Name list) (a:CL_Level list) (b:CL_Level list).
    ALL_DISTINCT ks ==>
    ALL_DISTINCT ks' ==>
    LENGTH ks = LENGTH ks' ==>
    LENGTH a = LENGTH ks ==>
    LENGTH b = LENGTH ks ==>
    (!(q:CL_Name). MEM q ks ==> CL_Level_substFn phi ks a q = CL_Level_substFn phi ks b q) ==>
    CL_Level_substFn phi ks' a = CL_Level_substFn phi ks' b
Proof
  gen_tac >> Induct_on `ks`
  >- (rpt gen_tac >> Cases_on `ks'` >> Cases_on `a` >> Cases_on `b` >> simp [])
  >> rpt gen_tac >> Cases_on `ks'` >> Cases_on `a` >> Cases_on `b`
  >> simp [] >> rpt strip_tac
  >> rename1 `CL_Level_substFn phi (k'::ks') (x::xs) = CL_Level_substFn phi (k'::ks') (y::ys)`
  >> rename1 `~MEM k ks`
  >> `CL_Level_eval phi x = CL_Level_eval phi y` by
       (qpat_x_assum `!q. _` (qspec_then `k` mp_tac) >> simp [CL_Level_substFn_def])
  >> `CL_Level_substFn phi ks' xs = CL_Level_substFn phi ks' ys` by
       (qpat_x_assum `!ks' a b. _` (qspecl_then [`ks'`,`xs`,`ys`] mp_tac)
        >> simp [] >> disch_then match_mp_tac >> rpt strip_tac
        >> qpat_x_assum `!q. _` (qspec_then `q` mp_tac)
        >> `k <> q` by metis_tac [] >> simp [CL_Level_substFn_def])
  >> simp [FUN_EQ_THM, CL_Level_substFn_def]
QED

(* Lean: ConLeche.Verify.PinCopy.cv  Model_BasisRename.lean:385 *)
Theorem CL_Verify_PinCopy_cv:
  !(pin:CL_ConstantInfo) (c:CL_ConstantInfo).
    CL_Verify_PinCopy c pin ==>
    CL_ConstantInfo_toConstantVal c =
      CL_ConstantVal_atLps (CL_ConstantInfo_toConstantVal pin) (CL_ConstantInfo_toConstantVal c).levelParams
Proof
  simp [CL_Verify_PinCopy_def] >> rpt strip_tac
  >> qpat_x_assum `c = _` (mp_tac o AP_TERM ``CL_ConstantInfo_toConstantVal``)
  >> Cases_on `pin` >> simp [CL_ConstantInfo_atLps_def, CL_ConstantInfo_toConstantVal_def]
QED

Theorem basis_copy_type:
  !pin c. CL_Verify_PinCopy c pin ==>
    (CL_ConstantInfo_toConstantVal c).type =
    CL_Expr_instantiateLevelParams (CL_ConstantInfo_toConstantVal pin).levelParams
      (MAP CL_Level_param (CL_ConstantInfo_toConstantVal c).levelParams)
      (CL_ConstantInfo_toConstantVal pin).type
Proof
  rpt gen_tac >> disch_tac >> drule CL_Verify_PinCopy_cv
  >> disch_then (mp_tac o AP_TERM ``\(v:CL_ConstantVal). v.type``)
  >> simp [CL_ConstantVal_atLps_def]
QED

Theorem basis_copy_inst:
  !pin c us. CL_Verify_PinCopy c pin /\
    CL_Expr_allLevelParamsDefined (CL_ConstantInfo_toConstantVal pin).levelParams
      (CL_ConstantInfo_toConstantVal pin).type /\
    LENGTH us = LENGTH (CL_ConstantInfo_toConstantVal c).levelParams ==>
    CL_Expr_instantiateLevelParams (CL_ConstantInfo_toConstantVal c).levelParams us
      (CL_ConstantInfo_toConstantVal c).type =
    CL_Expr_instantiateLevelParams (CL_ConstantInfo_toConstantVal pin).levelParams us
      (CL_ConstantInfo_toConstantVal pin).type
Proof
  rpt strip_tac >> drule basis_copy_type >> simp [] >> disch_then kall_tac
  >> irule CL_Verify_inst_ren >> fs [CL_Verify_PinCopy_def]
QED

(* Lean: ConLeche.Verify.PinCopy.type_eq  Model_BasisRename.lean:391 *)
Theorem CL_Verify_PinCopy_type_eq:
  !(pin:CL_ConstantInfo) (c:CL_ConstantInfo) (c':CL_ConstantInfo).
    CL_Verify_PinCopy c pin ==>
    CL_Verify_PinCopy c' pin ==>
    CL_Expr_allLevelParamsDefined (CL_ConstantInfo_toConstantVal pin).levelParams
      (CL_ConstantInfo_toConstantVal pin).type ==>
    (CL_ConstantInfo_toConstantVal c').type =
      CL_Expr_instantiateLevelParams (CL_ConstantInfo_toConstantVal c).levelParams
        (MAP CL_Level_param (CL_ConstantInfo_toConstantVal c').levelParams)
        (CL_ConstantInfo_toConstantVal c).type
Proof
  rpt strip_tac
  >> `LENGTH (MAP CL_Level_param (CL_ConstantInfo_toConstantVal c').levelParams) = LENGTH (CL_ConstantInfo_toConstantVal c).levelParams` by
       (fs [CL_Verify_PinCopy_def])
  >> `CL_Expr_instantiateLevelParams (CL_ConstantInfo_toConstantVal c).levelParams
       (MAP CL_Level_param (CL_ConstantInfo_toConstantVal c').levelParams)
       (CL_ConstantInfo_toConstantVal c).type = (CL_ConstantInfo_toConstantVal c').type` suffices_by (simp [])
  >> qspecl_then [`pin`,`c`,`MAP CL_Level_param (CL_ConstantInfo_toConstantVal c').levelParams`] mp_tac basis_copy_inst
  >> simp [] >> metis_tac [basis_copy_type]
QED

(* Lean: ConLeche.Verify.PinCopy.inst  Model_BasisRename.lean:403 *)
Theorem CL_Verify_PinCopy_inst:
  !(pin:CL_ConstantInfo) (c:CL_ConstantInfo) (c':CL_ConstantInfo).
    CL_Verify_PinCopy c pin ==>
    CL_Verify_PinCopy c' pin ==>
    CL_Expr_allLevelParamsDefined (CL_ConstantInfo_toConstantVal pin).levelParams
      (CL_ConstantInfo_toConstantVal pin).type ==>
    (!(us:CL_Level list).
       LENGTH us = LENGTH (CL_ConstantInfo_toConstantVal c).levelParams ==>
       CL_Expr_instantiateLevelParams (CL_ConstantInfo_toConstantVal c').levelParams us
         (CL_ConstantInfo_toConstantVal c').type =
         CL_Expr_instantiateLevelParams (CL_ConstantInfo_toConstantVal c).levelParams us
           (CL_ConstantInfo_toConstantVal c).type)
Proof
  rpt strip_tac
  >> `LENGTH us = LENGTH (CL_ConstantInfo_toConstantVal c').levelParams` by fs [CL_Verify_PinCopy_def]
  >> metis_tac [basis_copy_inst]
QED

(* Lean: ConLeche.Model.conKind  Model_BasisRename.lean:417 *)
Definition CL_Model_conKind_def:
  (CL_Model_conKind : CL_ConstantInfo -> num) (CL_ConstantInfo_axiomInfo _) = 0 /\
  (CL_Model_conKind : CL_ConstantInfo -> num) (CL_ConstantInfo_defnInfo _ _ _) = 1 /\
  (CL_Model_conKind : CL_ConstantInfo -> num) (CL_ConstantInfo_thmInfo _) = 2 /\
  (CL_Model_conKind : CL_ConstantInfo -> num) (CL_ConstantInfo_indInfo _ _) = 3 /\
  (CL_Model_conKind : CL_ConstantInfo -> num) (CL_ConstantInfo_ctorInfo _ _ _ _) = 4 /\
  (CL_Model_conKind : CL_ConstantInfo -> num) (CL_ConstantInfo_recInfo _ _ _ _ _) = 5
End

(* Lean: ConLeche.Model.conKind_atLps  Model_BasisRename.lean:426 *)
Theorem CL_Model_conKind_atLps:
  !(ci:CL_ConstantInfo) (ps:CL_Name list).
    CL_Model_conKind (CL_ConstantInfo_atLps ci ps) = CL_Model_conKind ci
Proof
  Cases >> simp [CL_Model_conKind_def, CL_ConstantInfo_atLps_def]
QED

(* Lean: ConLeche.Verify.PinCopy.kind  Model_BasisRename.lean:429 *)
Theorem CL_Verify_PinCopy_kind:
  !(pin:CL_ConstantInfo) (c:CL_ConstantInfo).
    CL_Verify_PinCopy c pin ==> CL_Model_conKind c = CL_Model_conKind pin
Proof
  simp [CL_Verify_PinCopy_def] >> rpt strip_tac
  >> qpat_x_assum `c = _` (mp_tac o AP_TERM ``CL_Model_conKind``)
  >> simp [CL_Model_conKind_atLps]
QED

(* Lean: ConLeche.Verify.PinCopy.not_defn  Model_BasisRename.lean:432 *)
Theorem CL_Verify_PinCopy_not_defn:
  !(pin:CL_ConstantInfo) (c:CL_ConstantInfo).
    CL_Verify_PinCopy c pin ==>
    CL_Verify_pinShapeOk pin ==>
    (!(cv:CL_ConstantVal) (v:CL_Expr) (hint:CL_ReducibilityHint). c <> CL_ConstantInfo_defnInfo cv v hint)
Proof
  rpt strip_tac >> gvs []
  >> drule CL_Verify_PinCopy_kind >> Cases_on `pin`
  >> gvs [CL_Model_conKind_def, CL_Verify_pinShapeOk_def]
QED

(* Lean: ConLeche.Verify.PinCopy.ctor  Model_BasisRename.lean:443 *)
Theorem CL_Verify_PinCopy_ctor:
  !(pin:CL_ConstantInfo) (c':CL_ConstantInfo) (cv:CL_ConstantVal) (nP:num) (nF:num) (TT:CL_Name).
    CL_Verify_PinCopy (CL_ConstantInfo_ctorInfo cv nP nF TT) pin ==>
    CL_Verify_PinCopy c' pin ==>
    (?(cv':CL_ConstantVal). c' = CL_ConstantInfo_ctorInfo cv' nP nF TT)
Proof
  simp [CL_Verify_PinCopy_def] >> Cases >> rpt strip_tac
  >> fs [CL_ConstantInfo_atLps_def] >> metis_tac []
QED
