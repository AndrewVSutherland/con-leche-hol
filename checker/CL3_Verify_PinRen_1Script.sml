Theory CL3_Verify_PinRen_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_Kernel_Basis CLT_Kernel_Basis_Names
  CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Level CLT_Kernel_Name CLT_Verify_Denote_Pinned
  CLT_Verify_EnvPreds CLT_Verify_Level CL_T3TeleS CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3Triple
  CL_Kernel_Name_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Verify.subst_go_param_mem  Verify_PinRen.lean:24 *)
Theorem CL_Verify_subst_go_param_mem:
  !(ks:CL_Name list) (ps:CL_Name list) (n:CL_Name).
    LENGTH ks = LENGTH ps ==>
    MEM n ks ==>
    (?(q:CL_Name). MEM q ps /\ CL_Level_subst_go ks (MAP CL_Level_param ps) n = CL_Level_param q)
Proof
  Induct_on `ks` >> Cases_on `ps` >> simp [CL_Level_subst_go_def] >>
  rpt gen_tac >> IF_CASES_TAC >> gvs [] >> metis_tac []
QED
(* Lean: ConLeche.Verify.subst_go_cons_ne  Verify_PinRen.lean:42 *)
Theorem CL_Verify_subst_go_cons_ne:
  !(p:CL_Name) (q:CL_Name).
    p <> q ==>
    (!(ps:CL_Name list) (u:CL_Level) (us:CL_Level list).
       CL_Level_subst_go (p :: ps) (u :: us) q = CL_Level_subst_go ps us q)
Proof
  simp [CL_Level_subst_go_def]
QED
(* Lean: ConLeche.Verify.subst_go_ren  Verify_PinRen.lean:48 *)
Theorem CL_Verify_subst_go_ren:
  !(ks:CL_Name list) (ps:CL_Name list) (us:CL_Level list) (n:CL_Name).
    ALL_DISTINCT ps ==>
    LENGTH ks = LENGTH ps ==>
    LENGTH us = LENGTH ps ==>
    MEM n ks ==>
    CL_Level_subst ps us (CL_Level_subst_go ks (MAP CL_Level_param ps) n) = CL_Level_subst_go ks us n
Proof
  Induct_on `ks` >> simp [] >> Cases_on `ps` >> simp [] >>
  Cases_on `us` >> simp [CL_Level_subst_go_def] >>
  rpt gen_tac >> IF_CASES_TAC >> gvs [CL_Level_subst_def, CL_Level_subst_go_def] >>
  rpt strip_tac >>
  drule_all CL_Verify_subst_go_param_mem >> strip_tac >>
  simp [CL_Level_subst_def] >>
  metis_tac [CL_Verify_subst_go_cons_ne, CL_Level_subst_def]
QED
(* Lean: ConLeche.Verify.level_subst_ren  Verify_PinRen.lean:77 *)
Theorem CL_Verify_level_subst_ren:
  !(ks:CL_Name list) (ps:CL_Name list) (us:CL_Level list).
    ALL_DISTINCT ps ==>
    LENGTH ks = LENGTH ps ==>
    LENGTH us = LENGTH ps ==>
    (!(l:CL_Level).
       CL_Level_allParamsDefined ks l ==>
       CL_Level_subst ps us (CL_Level_subst ks (MAP CL_Level_param ps) l) = CL_Level_subst ks us l)
Proof
  rpt gen_tac >> rpt disch_tac >> Induct_on `l` >>
  simp [CL_Level_subst_def, CL_Level_allParamsDefined_def] >>
  metis_tac [CL_Verify_subst_go_ren]
QED
(* Lean: ConLeche.Verify.inst_ren  Verify_PinRen.lean:98 *)
Theorem CL_Verify_inst_ren:
  !(ks:CL_Name list) (ps:CL_Name list) (us:CL_Level list).
    ALL_DISTINCT ps ==>
    LENGTH ks = LENGTH ps ==>
    LENGTH us = LENGTH ps ==>
    (!(e:CL_Expr).
       CL_Expr_allLevelParamsDefined ks e ==>
       CL_Expr_instantiateLevelParams ps us (CL_Expr_instantiateLevelParams ks (MAP CL_Level_param ps) e) =
         CL_Expr_instantiateLevelParams ks us e)
Proof
  rpt gen_tac >> rpt disch_tac >> Induct_on `e` >>
  simp [CL_Expr_instantiateLevelParams_def, CL_Expr_allLevelParamsDefined_def,
        MAP_MAP_o, combinTheory.o_DEF] >>
  rpt strip_tac >>
  TRY (irule MAP_CONG >> simp [] >> rpt strip_tac) >>
  metis_tac [CL_Verify_level_subst_ren, EVERY_MEM]
QED
(* Lean: ConLeche.Verify.level_defined_ren  Verify_PinRen.lean:137 *)
Theorem CL_Verify_level_defined_ren:
  !(ks:CL_Name list) (ps:CL_Name list).
    LENGTH ks = LENGTH ps ==>
    (!(l:CL_Level).
       CL_Level_allParamsDefined ks l ==>
       CL_Level_allParamsDefined ps (CL_Level_subst ks (MAP CL_Level_param ps) l))
Proof
  rpt gen_tac >> disch_tac >> Induct_on `l` >>
  simp [CL_Level_subst_def, CL_Level_allParamsDefined_def] >>
  rpt strip_tac >> drule_all CL_Verify_subst_go_param_mem >>
  simp [CL_Level_allParamsDefined_def] >> metis_tac [CL_Level_allParamsDefined_def]
QED
(* Lean: ConLeche.Verify.expr_defined_ren  Verify_PinRen.lean:162 *)
Theorem CL_Verify_expr_defined_ren:
  !(ks:CL_Name list) (ps:CL_Name list).
    LENGTH ks = LENGTH ps ==>
    (!(e:CL_Expr).
       CL_Expr_allLevelParamsDefined ks e ==>
       CL_Expr_allLevelParamsDefined ps (CL_Expr_instantiateLevelParams ks (MAP CL_Level_param ps) e))
Proof
  rpt gen_tac >> disch_tac >> Induct_on `e` >>
  simp [CL_Expr_instantiateLevelParams_def, CL_Expr_allLevelParamsDefined_def,
        EVERY_MAP, EVERY_MEM] >>
  metis_tac [CL_Verify_level_defined_ren]
QED
(* Lean: ConLeche.Verify.substFn_ren  Verify_PinRen.lean:200 *)
Theorem CL_Verify_substFn_ren:
  !(ks:CL_Name list) (ps:CL_Name list) (us:CL_Level list) (psi:CL_Name -> num) (X:CL_Name -> num).
    ALL_DISTINCT ps ==>
    LENGTH ks = LENGTH ps ==>
    LENGTH us = LENGTH ps ==>
    (!(q:CL_Name). MEM q ps ==> X q = CL_Level_substFn psi ps us q) ==>
    (!(p:CL_Name).
       MEM p ks ==> CL_Level_substFn X ks (MAP CL_Level_param ps) p = CL_Level_substFn psi ks us p)
Proof
  Induct_on `ks` >> simp [] >> Cases_on `ps` >> simp [] >>
  Cases_on `us` >> simp [CL_Level_substFn_def, CL_Level_eval_def] >>
  rpt gen_tac >> rpt disch_tac >> rpt gen_tac >> strip_tac >>
  IF_CASES_TAC >> gvs [] >>
  `!q. MEM q t ==> X q = CL_Level_substFn psi t t' q` by
    (rpt strip_tac >> `h <> q` by metis_tac [] >>
     qpat_x_assum `!q. q = h \/ MEM q t ==> _` (qspec_then `q` mp_tac) >>
     simp []) >>
  first_x_assum (qspecl_then [`t`, `t'`, `psi`, `X`] mp_tac) >>
  simp []
QED
(* Lean: ConLeche.Verify.ConstRen  Verify_PinRen.lean:232 *)
Definition CL_Verify_ConstRen_def:
  (CL_Verify_ConstRen : CL_ConstantInfo -> CL_ConstantInfo -> bool) (c:CL_ConstantInfo) (c':CL_ConstantInfo) <=>
    c' = c \/
    MEM (CL_ConstantInfo_name c) CL_reservedBasisNames /\
    CL_Verify_PinCopy c (CL_pinnedInfo (CL_ConstantInfo_name c)) /\
    CL_Verify_PinCopy c' (CL_pinnedInfo (CL_ConstantInfo_name c))
End
(* Lean: ConLeche.Verify.ConstsRen  Verify_PinRen.lean:238 *)
Inductive CL_Verify_ConstsRen:
[CL_Verify_ConstsRen_nil:]
  (CL_Verify_ConstsRen [] [])
[CL_Verify_ConstsRen_cons:]
  (!(c:CL_ConstantInfo) (c':CL_ConstantInfo) (cs:CL_ConstantInfo list) (cs':CL_ConstantInfo list).
     CL_Verify_ConstRen c c' /\ CL_Verify_ConstsRen cs cs' ==> CL_Verify_ConstsRen (c :: cs) (c' :: cs'))
End
(* Lean: ConLeche.Verify.RenEnv  Verify_PinRen.lean:244 *)
Definition CL_Verify_RenEnv_def:
  CL_Verify_RenEnv (env:CL_Env) (env':CL_Env) <=>
    CL_Verify_ConstsRen env.consts env'.consts /\ env'.tables = env.tables
End
(* Lean: ConLeche.Verify.atLps_name  Verify_PinRen.lean:249 *)
Theorem CL_Verify_atLps_name:
  !(ci:CL_ConstantInfo) (ps:CL_Name list).
    CL_ConstantInfo_name (CL_ConstantInfo_atLps ci ps) = CL_ConstantInfo_name ci
Proof
  Cases_on `ci` >> simp [CL_ConstantInfo_atLps_def, CL_ConstantInfo_name_def,
                         CL_ConstantInfo_toConstantVal_def, CL_ConstantVal_atLps_def]
QED
(* Lean: ConLeche.Verify.atLps_cv  Verify_PinRen.lean:253 *)
Theorem CL_Verify_atLps_cv:
  !(ci:CL_ConstantInfo) (ps:CL_Name list).
    CL_ConstantInfo_toConstantVal (CL_ConstantInfo_atLps ci ps) =
      CL_ConstantVal_atLps (CL_ConstantInfo_toConstantVal ci) ps
Proof
  Cases_on `ci` >> simp [CL_ConstantInfo_atLps_def, CL_ConstantInfo_toConstantVal_def]
QED

(* On valid code points the abstract character constructor is injective. *)
Theorem pinren_char_eq_compute[local]:
  !m n. (CL_Char_ofNatAux m = CL_Char_ofNatAux n) <=>
        if (m < 55296 \/ 57343 < m /\ m < 1114112) /\
           (n < 55296 \/ 57343 < n /\ n < 1114112) then m = n
        else CL_Char_ofNatAux m = CL_Char_ofNatAux n
Proof
  rpt gen_tac >> IF_CASES_TAC >> simp_tac std_ss [] >>
  pop_assum (fn th => assume_tac (CONJUNCT1 th) >> assume_tac (CONJUNCT2 th)) >>
  eq_tac >> simp [] >> disch_tac >>
  `CL_Char_toNat (CL_Char_ofNatAux m) = m /\ CL_Char_toNat (CL_Char_ofNatAux n) = n` by
    (conj_tac >> irule (iffLR (BETA_RULE (CONJUNCT2 CL_Char_bij))) >> simp []) >>
  metis_tac []
QED

val _ = computeLib.add_funs [pinren_char_eq_compute];
(* Lean: ConLeche.Verify.pinnedInfo_name  Verify_PinRen.lean:258 *)
Theorem CL_Verify_pinnedInfo_name:
  !(n:CL_Name). MEM n CL_reservedBasisNames ==> CL_ConstantInfo_name (CL_pinnedInfo n) = n
Proof
  simp [CL_reservedBasisNames_def] >> rpt strip_tac >> gvs [] >> EVAL_TAC
QED
(* Lean: ConLeche.Verify.pinShapeOk  Verify_PinRen.lean:265 *)
Definition CL_Verify_pinShapeOk_def:
  ((CL_Verify_pinShapeOk : CL_ConstantInfo -> bool) (CL_ConstantInfo_recInfo cv _ _ _ rules) <=>
     EVERY
       (\(r:CL_RecRule).
          CL_Expr_allLevelParamsDefined cv.levelParams r.rhs /\
          (case r.fire of
             CL_RecRuleFire_plain => T
           | CL_RecRuleFire_levels ls =>
                 EVERY (\(x:CL_Level). CL_Level_allParamsDefined cv.levelParams x) ls /\
                 LENGTH ls = LENGTH (CL_ConstantInfo_toConstantVal (CL_pinnedInfo r.ctor)).levelParams
           | _ => F))
       rules) /\
  ((CL_Verify_pinShapeOk : CL_ConstantInfo -> bool) (CL_ConstantInfo_defnInfo _ _ _) <=> F) /\
  ((CL_Verify_pinShapeOk : CL_ConstantInfo -> bool) _ <=> T)
End
(* Lean: ConLeche.Verify.pinnedInfo_wf  Verify_PinRen.lean:279 *)
Theorem CL_Verify_pinnedInfo_wf:
  !(n:CL_Name).
    MEM n CL_reservedBasisNames ==>
    CL_Expr_allLevelParamsDefined (CL_ConstantInfo_toConstantVal (CL_pinnedInfo n)).levelParams
      (CL_ConstantInfo_toConstantVal (CL_pinnedInfo n)).type /\
    CL_Verify_pinShapeOk (CL_pinnedInfo n)
Proof
  simp [CL_reservedBasisNames_def] >> rpt strip_tac >> gvs [] >> EVAL_TAC
QED
(* Lean: ConLeche.Verify.PinCopy.name  Verify_PinRen.lean:287 *)
Theorem CL_Verify_PinCopy_name:
  !(c:CL_ConstantInfo) (pin:CL_ConstantInfo).
    CL_Verify_PinCopy c pin ==> CL_ConstantInfo_name c = CL_ConstantInfo_name pin
Proof
  simp [CL_Verify_PinCopy_def] >> metis_tac [CL_Verify_atLps_name]
QED
