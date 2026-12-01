Theory CL3_Model_Inductives_ContWalk_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_Inductives_Positivity CLT_Kernel_Level CLT_Kernel_ExprOps
  CLT_Kernel_Env CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_Verify_Denote CLT_Semantics_Interp
  CLT_Term_Subst CL_Semantics_WellDenoted_1 CLT_Semantics_WellDenoted CLT_Semantics_Tower_TowerKit
  CLT_SetTheory_Derive_TypeU CLT3_Kernel_Error CLT3_Kernel_Env CLT_Rules_Rel CL_Kernel_Name_1
  CL3_Model_Inductives_NestPosMono_1 CL3_Model_Inductives_NestPosMono_2 CL3_Model_Inductives_NestPosMono_3
  CL3_Kernel_Inductives_Positivity_1 CL3_Semantics_Inductives_HoleMono_1 CL3_Semantics_Inductives_HoleMono_2
  CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3
  CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6
  CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9
  CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12
  CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14 CL3_Model_Inductives_ContFrame_1
  CL3_Model_Inductives_ContFrame_2 CL3_Model_Inductives_ContFrame_3 CL3_Model_Env_BlockLfp_1
  CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5
  CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8
  CL3_Verify_Inductives_NestContInv_1 CL3_Verify_Inductives_NestContInv_2 CL3_Kernel_CheckerBase_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.CtorWalked  Model_Inductives_ContWalk.lean:46 *)
Definition CL_Model_CtorWalked_def:
  (CL_Model_CtorWalked : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> (CL_Name -> num) -> CL_NestCtx -> num -> CL_Level list -> CL_Expr list -> CL_Name list -> CL_Expr list -> ((num -> 'V) -> (num -> 'V) -> bool) -> CL_ConstantVal # num -> bool)
    (L:'V CL_SetTheory_ops)
    (env:CL_Env)
    (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (phi:CL_Name -> num)
    (ctx:CL_NestCtx)
    (hi:num)
    (us:CL_Level list)
    (ds:CL_Expr list)
    (names:CL_Name list)
    (holes:CL_Expr list)
    (R:(num -> 'V) -> (num -> 'V) -> bool)
    (x:CL_ConstantVal # num) <=>
    ALL_DISTINCT (FST x).levelParams /\
    (?(crest:CL_Expr) (ca:CL_Term_Term) (cur:CL_Expr).
       CL_nestCrest names us ds holes (CL_Expr_instantiateLevelParams (FST x).levelParams us (FST x).type) =
         SOME crest /\
       CL_Verify_denote m env phi hi crest = SOME ca /\
       CL_nestResHead cur /\
       EVERY (\(a:CL_Expr). ~CL_Expr_nestOcc ctx.names ctx.nP hi a) (CL_Expr_getAppArgs cur) /\
       CL_Model_PiPosThen L (CL_Model_ResultAt L env m phi ctx.nP hi (hi + SND x) cur) (SND x) R ca)
End

(* Lean: ConLeche.Model.spineFit_of_lifted  Model_Inductives_ContWalk.lean:62 *)
Theorem CL_Model_spineFit_of_lifted:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(Ts:CL_Term_Term list) (vs:'V list) (pre:'V list) (rho:num -> 'V).
       LENGTH Ts = LENGTH vs ==>
       (!(i:num).
          i < LENGTH Ts ==>
          i < LENGTH vs ==>
          (?(t:CL_Term_Term).
             EL i Ts = CL_Term_Term_liftN (LENGTH pre + i) t 0 /\
             L.Mem (EL i vs) (CL_Semantics_interp L rho t))) ==>
       CL_Semantics_SpineFit L (CL_Semantics_consList pre rho) Ts vs)
Proof
  gen_tac >> disch_tac >> Induct_on `Ts` >> gen_tac >> Cases_on `vs` >>
  simp [CL_Semantics_SpineFit_def] >>
  rpt gen_tac >> strip_tac >> disch_tac >> conj_tac
  >- (first_x_assum (qspec_then `0` mp_tac) >>
      simp [] >> strip_tac >>
      fs [CL_Model_interp_liftN_consList])
  >- (qpat_x_assum `!vs pre rho. LENGTH Ts = LENGTH vs ==> _`
        (qspecl_then [`t`, `pre ++ [h']`, `rho`] mp_tac) >>
      simp [CL_Semantics_consList_append, CL_Semantics_consList_def, ADD_CLAUSES] >>
      impl_tac
      >- (rpt strip_tac >>
          `i + (LENGTH pre + 1) = SUC (i + LENGTH pre)` by decide_tac >>
          first_x_assum (qspec_then `SUC i` mp_tac) >>
          simp [ADD_CLAUSES, EL])
      >- simp [])
QED

(* Lean: ConLeche.Model.wellDenoted_mkPisAV_append  Model_Inductives_ContWalk.lean:85 *)
Theorem CL_Model_wellDenoted_mkPisAV_append:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(B:CL_Term_Term) (ab1:CL_Term_Term list) (ab2:CL_Term_Term list) (rho:num -> 'V) (ass:'V list).
       CL_Semantics_SpineFit L rho ab1 ass ==>
       CL_Semantics_WellDenoted L rho (CL_Semantics_mkPisAV (ab1 ++ ab2) B) ==>
       CL_Semantics_WellDenoted L (CL_Semantics_consList ass rho) (CL_Semantics_mkPisAV ab2 B))
Proof
  rpt gen_tac >> disch_tac >> gen_tac >> Induct_on `ab1` >>
  rpt gen_tac >> Cases_on `ass` >>
  simp [CL_Semantics_SpineFit_def, CL_Semantics_consList_def,
        CL_Semantics_mkPisAV_def, CL_Semantics_WellDenoted_pi] >>
  metis_tac []
QED

(* Lean: ConLeche.Model.GrpWf  Model_Inductives_ContWalk.lean:97 *)
Definition CL_Model_GrpWf_def:
  (CL_Model_GrpWf : CL_Env -> CL_NestCtx -> 'V CL_Model_LfpDatum -> num -> CL_Level list -> CL_Expr list -> (CL_Name # CL_Expr) list -> bool)
    (env:CL_Env)
    (ctx:CL_NestCtx)
    (D:'V CL_Model_LfpDatum)
    (hi:num)
    (us:CL_Level list)
    (ds:CL_Expr list)
    (grp:(CL_Name # CL_Expr) list) <=>
    ALL_DISTINCT (MAP (\(x:CL_Name # CL_Expr). FST x) grp) /\
    (!(c:CL_Name). MEM c (MAP (\(x:CL_Name # CL_Expr). FST x) grp) <=> MEM c D.names) /\
    (!(p:CL_Name # CL_Expr).
       MEM p grp ==>
       (?(mm:num). mm < D.k /\ FST p = CL_Model_LfpDatum_member D mm) /\
       (?(mm:num) (cv:CL_ConstantVal) (caps:CL_IndCaps) (nI:num) (ty:CL_Expr).
          mm < D.k /\
          FST p = CL_Model_LfpDatum_member D mm /\
          ctx.findQ (FST p) = SOME (CL_ConstantInfo_indInfo cv caps) /\
          (?(FF:num).
             CL_familyTelescope_CheckM (CL_fueledOps CL_CheckMode_verified FF) env cv caps = CL_Except_ok ty) /\
          CL_NestInstFacts ctx hi (<| cname := FST p ; lvls := us ; ds := ds |> : CL_NestKey) cv.levelParams
            ty
            nI
            (SND p) /\
          CL_Rules_CertsF env hi (CL_Expr_instantiateLevelParams cv.levelParams us ty) ds))
End

(* Lean: ConLeche.Model.GrpOk  Model_Inductives_ContWalk.lean:112 *)
Definition CL_Model_GrpOk_def:
  (CL_Model_GrpOk : CL_Env -> CL_NestCtx -> 'V CL_Model_LfpDatum -> num -> CL_Level list -> CL_Expr list -> (CL_Name # CL_Expr) list -> bool)
    (env:CL_Env)
    (ctx:CL_NestCtx)
    (D:'V CL_Model_LfpDatum)
    (hi:num)
    (us:CL_Level list)
    (ds:CL_Expr list)
    (grp:(CL_Name # CL_Expr) list) <=>
    grp <> [] /\ CL_Model_GrpWf env ctx D hi us ds grp
End

(* Lean: ConLeche.Model.InGrp  Model_Inductives_ContWalk.lean:117 *)
Definition CL_Model_InGrp_def:
  (CL_Model_InGrp : 'V CL_Model_LfpDatum -> (CL_Name # CL_Expr) list -> num -> bool)
    (D:'V CL_Model_LfpDatum)
    (grp:(CL_Name # CL_Expr) list)
    (mm:num) <=>
    mm < D.k /\ MEM (CL_Model_LfpDatum_member D mm) (MAP (\(x:CL_Name # CL_Expr). FST x) grp)
End

(* Lean: ConLeche.Model.inGrp_of_lt  Model_Inductives_ContWalk.lean:123 *)
Theorem CL_Model_inGrp_of_lt:
  !(D:'V CL_Model_LfpDatum) (grp:(CL_Name # CL_Expr) list).
    (!(c:CL_Name). MEM c (MAP (\(x:CL_Name # CL_Expr). FST x) grp) <=> MEM c D.names) ==>
    LENGTH D.names = D.k ==>
    (!(mm:num). mm < D.k ==> CL_Model_InGrp D grp mm)
Proof
  rw [CL_Model_InGrp_def, CL_Model_LfpDatum_member_def] >>
  fs [CLT_PreludeTheory.CL_List_getD_def, CLT_PreludeTheory.CL_Option_getD_def,
      oEL_THM, EL_MEM]
QED

(* Lean: ConLeche.Model.grpVals  Model_Inductives_ContWalk.lean:133 *)
Definition CL_Model_grpVals_def:
  (CL_Model_grpVals : 'V CL_SetTheory_ops -> 'V CL_Model_LfpDatum -> (CL_Name -> num) -> (CL_Name # CL_Expr) list -> (num -> 'V) -> (num -> 'V) -> 'V list)
    (L:'V CL_SetTheory_ops)
    (D:'V CL_Model_LfpDatum)
    (psi:CL_Name -> num)
    (grp:(CL_Name # CL_Expr) list)
    (rhop:num -> 'V)
    (Y:num -> 'V) =
    MAP (\(p:CL_Name # CL_Expr). CL_Model_LfpDatum_holeVal L D psi rhop Y (CL_List_idxOf (FST p) D.names))
      grp
End

(* Lean: ConLeche.Model.grpTys  Model_Inductives_ContWalk.lean:138 *)
Definition CL_Model_grpTys_def:
  (CL_Model_grpTys : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> (CL_Name -> num) -> num -> (CL_Name # CL_Expr) list -> CL_Term_Term list)
    (L:'V CL_SetTheory_ops)
    (env:CL_Env)
    (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (phi:CL_Name -> num)
    (hi:num)
    (grp:(CL_Name # CL_Expr) list) =
    MAPi
      (\(i:num) (p:CL_Name # CL_Expr).
         CL_Option_getD (CL_Verify_denote m env phi (hi + i) (SND p)) CL_Term_Term_prf)
      grp
End
