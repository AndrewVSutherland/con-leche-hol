Theory CL3_Model_Inductives_TargetCallRead_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Semantics_Interp CLT_SetTheory_Core CL_Verify_Subst_1 CL_Kernel_ExprOps_1 CLT_Kernel_Expr
  CLT_Kernel_ExprOps CLT_Verify_Shift CLT_Kernel_Name CL_Verify_Denote_ErasedEq_1 CLT_Kernel_Env
  CLT_Model_Env_EnvModel CL_Verify_Shift_1 CLT_Verify_Denote CL3_Semantics_SubstAV_1 CL3_Semantics_SubstAV_2
  CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3
  CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6
  CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9
  CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12
  CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14 CL3_Model_Inductives_TargetRecRead_1
  CL3_Model_Inductives_TargetRecRead_2 CL3_Model_Inductives_TargetRecRead_3
  CL3_Model_Inductives_TargetNodeRead_1 CL3_Verify_SubstFvars_1 CL3_Verify_SubstFvars_2 CL3_Verify_SubstFvars_3
  CL3_Verify_Subst_1 CL3_Verify_Subst_2 CL3_Verify_Subst_3 CL3_Verify_Subst_4 CL3_Verify_Subst_5
  CL3_Verify_Subst_6 CL3_Model_Inductives_PosFieldLeaf_1 CL3_Model_Inductives_PosFieldLeaf_2
  CL3_Model_Inductives_PosFieldLeaf_3 CL3_Model_Reading_SubstFvars_1 CL3_Verify_Inductives_NestCallSyn_1
  CL3_Verify_Inductives_NestCallSyn_2 CL3_Kernel_Inductives_Positivity_1 CL3_Model_Inductives_NestPosMono_1
  CL3_Model_Inductives_NestPosMono_2 CL3_Model_Inductives_NestPosMono_3 CL3_Semantics_NoBVar_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.substAt  Model_Inductives_TargetCallRead.lean:42 *)
Definition CL_Model_substAt_def:
  (CL_Model_substAt : (num -> CL_Term_Term) -> num -> CL_Term_Term list -> CL_Term_Term list)
    (tau:num -> CL_Term_Term)
    _
    [] =
    [] /\
  (CL_Model_substAt : (num -> CL_Term_Term) -> num -> CL_Term_Term list -> CL_Term_Term list)
    (tau:num -> CL_Term_Term)
    (k:num)
    ((a:CL_Term_Term) :: (ass:CL_Term_Term list)) =
    CL_Term_Term_substAV tau a k :: CL_Model_substAt tau (k + 1) ass
End

(* Lean: ConLeche.Model.spineFit_substAt  Model_Inductives_TargetCallRead.lean:48 *)
Theorem CL_Model_spineFit_substAt:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(tau:num -> CL_Term_Term) (ass:CL_Term_Term list) (k:num) (sigma:num -> 'V) (bs:'V list).
       CL_Semantics_SpineFit L sigma (CL_Model_substAt tau k ass) bs <=>
         CL_Semantics_SpineFit L (CL_Semantics_substE L tau k sigma) ass bs)
Proof
gen_tac >> disch_tac >> gen_tac >> Induct_on ‘ass’ >>
  rpt gen_tac >> Cases_on ‘bs’ >>
  simp [CL_Model_substAt_def, CL_Semantics_SpineFit_def,
        CL_Semantics_interp_substAV, CL_Semantics_cons_substE]
QED

(* Lean: ConLeche.Model.fvarsBelow_instantiateList  Model_Inductives_TargetCallRead.lean:63 *)
Theorem CL_Model_fvarsBelow_instantiateList:
  !(D:num) (os:CL_Expr list).
    (!(x:CL_Expr). MEM x os ==> CL_Expr_fvarsBelow D x) ==>
    (!(e:CL_Expr) (k:num). CL_Expr_fvarsBelow D e ==> CL_Expr_fvarsBelow D (CL_Expr_instantiateList e os k))
Proof
  gen_tac >> Induct_on ‘os’ >>
  simp [CL_Expr_instantiateList_nil, CL_Expr_instantiateList_cons] >>
  metis_tac [CL_Expr_fvarsBelow_instantiate1_gen]
QED

(* Lean: ConLeche.Model.LocList.fvarsBelow  Model_Inductives_TargetCallRead.lean:72 *)
Theorem CL_Model_LocList_fvarsBelow:
  !(B:num) (q:num) (os:CL_Expr list).
    CL_Model_LocList B q os ==> (!(x:CL_Expr). MEM x os ==> CL_Expr_fvarsBelow (B + q) x)
Proof
rpt gen_tac >> REWRITE_TAC [CL_Model_LocList_def] >> strip_tac >>
  rpt gen_tac >> REWRITE_TAC [MEM_EL] >> strip_tac >>
  rename1 ‘j < LENGTH os’ >>
  qpat_x_assum ‘!j. j < q ==> _’ (qspec_then ‘j’ mp_tac) >>
  simp [oEL_EQ_EL] >> strip_tac >>
  qpat_x_assum ‘CL_Expr_fvar _ _ = EL j os’ (SUBST1_TAC o GSYM) >>
  simp [CL_Expr_fvarsBelow_def] >> intLib.ARITH_TAC
QED

(* Lean: ConLeche.Model.teleDoms_substFvars  Model_Inductives_TargetCallRead.lean:86 *)
Theorem CL_Model_teleDoms_substFvars:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(b:num) (B:num) (s:num -> CL_Expr) (x:num -> CL_Term_Term).
          (!(i:num).
             i < b ==>
             CL_Expr_WScoped B (s i) /\
             CL_Expr_looseBVarsBounded 0 (s i) /\
             CL_Verify_denote m env phi B (s i) = SOME (x i)) ==>
          (!(tysR:CL_Expr list) (tysW:CL_Expr list) (q:num) (osR:CL_Expr list) (osW:CL_Expr list).
             CL_Model_LocList B q osR ==>
             CL_Model_LocList b q osW ==>
             LENGTH tysR = LENGTH tysW ==>
             (!(l:num) (tR:CL_Expr) (tW:CL_Expr).
                oEL l tysR = SOME tR ==>
                oEL l tysW = SOME tW ==>
                CL_Expr_ErasedEq tR (CL_Expr_substFvars b B s tW)) ==>
             (!(tW:CL_Expr). MEM tW tysW ==> CL_Expr_fvarsBelow b tW) ==>
             CL_Model_teleDoms m env phi B osR tysR =
               OPTION_MAP (CL_Model_substAt (CL_Model_substTau b B x) q)
                 (CL_Model_teleDoms m env phi b osW tysW))))
Proof
gen_tac >> disch_tac >> ntac 3 gen_tac >> disch_tac >>
  ntac 4 gen_tac >> disch_tac >> Induct_on ‘tysR’ >> Cases_on ‘tysW’ >>
  simp [CL_Model_teleDoms_def, CL_Model_substAt_def] >>
  rpt gen_tac >> rpt disch_tac >>
  ‘LENGTH osR = q /\ LENGTH osW = q’ by metis_tac [CL_Model_LocList_def] >>
  ‘CL_Expr_ErasedEq h' (CL_Expr_substFvars b B s h)’ by
    (first_x_assum (qspecl_then [‘0’, ‘h'’, ‘h’] mp_tac) >> simp [oEL_def]) >>
  ‘CL_Expr_ErasedEq (CL_Expr_instantiateList (CL_Expr_substFvars b B s h) osR 0)
    (CL_Expr_substFvars b B s (CL_Expr_instantiateList h osW 0))’ by
    (irule CL_Expr_substFvars_instantiateList >> conj_tac >- metis_tac [] >> qexists_tac ‘q’ >>
     rpt conj_tac >> metis_tac [CL_Model_LocList_def]) >>
  ‘CL_Expr_ErasedEq (CL_Expr_instantiateList h' osR 0)
    (CL_Expr_substFvars b B s (CL_Expr_instantiateList h osW 0))’ by
    metis_tac [CL_Expr_ErasedEq_trans, CL_Model_erasedEq_instantiateList] >>
  ‘CL_Expr_fvarsBelow (b + q) (CL_Expr_instantiateList h osW 0)’ by
    (irule (MP_CANON CL_Model_fvarsBelow_instantiateList) >>
     conj_tac >- metis_tac [CL_Model_LocList_fvarsBelow] >>
     metis_tac [CL_Expr_fvarsBelow_mono, LESS_EQ_ADD]) >>
  ‘CL_Verify_denote m env phi (B + q) (CL_Expr_instantiateList h' osR 0) =
   OPTION_MAP (\a. CL_Term_Term_substAV (CL_Model_substTau b B x) a q)
      (CL_Verify_denote m env phi (b + q) (CL_Expr_instantiateList h osW 0))’ by
    (‘CL_Verify_denote m env phi (B + q) (CL_Expr_instantiateList h' osR 0) =
      CL_Verify_denote m env phi (B + q)
        (CL_Expr_substFvars b B s (CL_Expr_instantiateList h osW 0))’ by
       metis_tac [CL_Verify_denote_erasedEq] >>
     pop_assum SUBST1_TAC >> metis_tac [CL_Model_denote_substFvars]) >>
  ‘CL_Model_teleDoms m env phi B (CL_Expr_fvar (B + q) (CL_Expr_instantiateList h' osR 0)::osR) tysR =
   OPTION_MAP (CL_Model_substAt (CL_Model_substTau b B x) (q + 1))
    (CL_Model_teleDoms m env phi b (CL_Expr_fvar (b + q) (CL_Expr_instantiateList h osW 0)::osW) t)’ by
    (first_x_assum irule >> rpt conj_tac >> TRY (metis_tac [CL_Model_LocList_cons] >> NO_TAC) >>
     TRY (metis_tac [] >> NO_TAC) >>
     rpt gen_tac >> rpt disch_tac >>
     rename1 ‘oEL l tysR = SOME u’ >> rename1 ‘oEL l t = SOME v’ >>
     qpat_x_assum ‘!l u v. oEL l (h'::tysR) = SOME u ==> _’
       (qspecl_then [‘SUC l’, ‘u’, ‘v’] mp_tac) >> fs [oEL_def]) >>
  simp [] >>
  Cases_on ‘CL_Verify_denote m env phi (b + q) (CL_Expr_instantiateList h osW 0)’ >> simp [] >>
  Cases_on ‘CL_Model_teleDoms m env phi b (CL_Expr_fvar (b + q) (CL_Expr_instantiateList h osW 0)::osW) t’ >>
  simp [CL_Model_substAt_def]
QED

(* Lean: ConLeche.Model.nestOcc_instantiateList_locList  Model_Inductives_TargetCallRead.lean:146 *)
Theorem CL_Model_nestOcc_instantiateList_locList:
  !(names:CL_Name list) (lo:num) (hi:num) (D:num).
    hi <= D ==>
    (!(q:num) (os:CL_Expr list).
       CL_Model_LocList D q os ==>
       (!(e:CL_Expr) (k:num).
          CL_Expr_nestOcc names lo hi (CL_Expr_instantiateList e os k) <=> CL_Expr_nestOcc names lo hi e))
Proof
  rpt gen_tac >> disch_tac >> Induct_on ‘q’
  >- (simp [CL_Model_LocList_def] >> simp [CL_Expr_instantiateList_nil]) >>
  Cases_on ‘os’ >> simp [CL_Model_LocList_def] >>
  strip_tac >>
  ‘?ty. h = CL_Expr_fvar (D + q) ty’ by
    (first_x_assum (qspec_then ‘0’ mp_tac) >> simp [oEL_def] >>
     ‘D + SUC q - 1 = D + q’ by intLib.ARITH_TAC >> simp [] >> metis_tac []) >>
  ‘CL_Model_LocList D q t’ by
    (simp [CL_Model_LocList_def] >> gen_tac >> disch_tac >>
     first_x_assum (qspec_then ‘SUC j’ mp_tac) >>
     simp [oEL_def, ADD_CLAUSES, GSYM ADD1]) >>
  ‘~(lo <= D + q /\ D + q < hi)’ by intLib.ARITH_TAC >>
  metis_tac [CL_Expr_instantiateList_cons, CL_Model_nestOcc_instantiate1_fvar]
QED

(* Lean: ConLeche.Model.interp_holeFree  Model_Inductives_TargetCallRead.lean:172 *)
Theorem CL_Model_interp_holeFree:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(names:CL_Name list) (lo:num) (hi:num) (d:num) (e:CL_Expr) (ea:CL_Term_Term).
          CL_Expr_fvarsBelow d e ==>
          hi <= d ==>
          ~CL_Expr_nestOcc names lo hi e ==>
          CL_Verify_denote m env phi d e = SOME ea ==>
          (!(sigma:num -> 'V) (sigma':num -> 'V).
             CL_Semantics_AgreeOff (CL_Model_holeP d lo hi) sigma sigma' ==>
             CL_Semantics_interp L sigma ea = CL_Semantics_interp L sigma' ea)))
Proof
rpt strip_tac >> irule CL_Semantics_interp_congr_noBVar >>
  metis_tac [CL_Model_denote_noBVar_of_nestOcc']
QED

(* Lean: ConLeche.Model.agreeOff_holeP_cons  Model_Inductives_TargetCallRead.lean:181 *)
Theorem CL_Model_agreeOff_holeP_cons:
  !(d:num) (lo:num) (hi:num) (sigma:num -> 'V) (sigma':num -> 'V).
    CL_Semantics_AgreeOff (CL_Model_holeP d lo hi) sigma sigma' ==>
    (!(x:'V).
       CL_Semantics_AgreeOff (CL_Model_holeP (d + 1) lo hi) (CL_Semantics_cons x sigma)
         (CL_Semantics_cons x sigma'))
Proof
  rpt strip_tac >>
  drule_then (qspec_then ‘x’ mp_tac) CL_Semantics_agreeOff_cons >>
  simp [CL_Semantics_AgreeOff_def] >> metis_tac [CL_Model_holeP_succ]
QED

(* Lean: ConLeche.Model.agreeOff_holeP_consList  Model_Inductives_TargetCallRead.lean:186 *)
Theorem CL_Model_agreeOff_holeP_consList:
  !(lo:num) (hi:num) (ass:'V list) (d:num) (sigma:num -> 'V) (sigma':num -> 'V).
    CL_Semantics_AgreeOff (CL_Model_holeP d lo hi) sigma sigma' ==>
    CL_Semantics_AgreeOff (CL_Model_holeP (d + LENGTH ass) lo hi) (CL_Semantics_consList ass sigma)
      (CL_Semantics_consList ass sigma')
Proof
rpt gen_tac >> qid_spec_tac ‘sigma'’ >> qid_spec_tac ‘sigma’ >>
  qid_spec_tac ‘d’ >> Induct_on ‘ass’ >> simp [CL_Semantics_consList_def] >>
  rpt strip_tac >>
  ‘d + SUC (LENGTH ass) = (d + 1) + LENGTH ass’ by intLib.ARITH_TAC >>
  pop_assum SUBST1_TAC >> first_x_assum irule >>
  irule CL_Model_agreeOff_holeP_cons >> asm_rewrite_tac []
QED

(* Lean: ConLeche.Model.spineFit_teleDoms_holeFree  Model_Inductives_TargetCallRead.lean:195 *)
Theorem CL_Model_spineFit_teleDoms_holeFree:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(names:CL_Name list) (lo:num) (hi:num) (D:num).
          hi <= D ==>
          (!(tys:CL_Expr list) (q:num) (os:CL_Expr list) (ds:CL_Term_Term list).
             CL_Model_LocList D q os ==>
             CL_Model_teleDoms m env phi D os tys = SOME ds ==>
             (!(t:CL_Expr). MEM t tys ==> ~CL_Expr_nestOcc names lo hi t /\ CL_Expr_fvarsBelow D t) ==>
             (!(sigma:num -> 'V) (sigma':num -> 'V).
                CL_Semantics_AgreeOff (CL_Model_holeP (D + q) lo hi) sigma sigma' ==>
                (!(bs:'V list).
                   CL_Semantics_SpineFit L sigma ds bs <=> CL_Semantics_SpineFit L sigma' ds bs)))))
Proof
  gen_tac >> disch_tac >> ntac 3 gen_tac >> disch_tac >>
  ntac 4 gen_tac >> disch_tac >> Induct_on ‘tys’
  >- (simp [CL_Model_teleDoms_def] >> rpt strip_tac >> Cases_on ‘bs’ >>
      simp [CL_Semantics_SpineFit_def]) >>
  rpt gen_tac >> disch_tac >>
  ‘LENGTH os = q’ by metis_tac [CL_Model_LocList_def] >>
  simp [CL_Model_teleDoms_def] >>
  Cases_on ‘CL_Verify_denote m env phi (D + q) (CL_Expr_instantiateList h os 0)’ >> simp [] >>
  Cases_on ‘CL_Model_teleDoms m env phi D (CL_Expr_fvar (D + q) (CL_Expr_instantiateList h os 0)::os) tys’ >>
  simp [] >>
  rpt strip_tac >>
  ‘CL_Expr_fvarsBelow (D + q) (CL_Expr_instantiateList h os 0)’ by
    (irule (MP_CANON CL_Model_fvarsBelow_instantiateList) >>
     conj_tac >- metis_tac [CL_Model_LocList_fvarsBelow] >>
     metis_tac [CL_Expr_fvarsBelow_mono, LESS_EQ_ADD]) >>
  ‘~CL_Expr_nestOcc names lo hi (CL_Expr_instantiateList h os 0)’ by
    metis_tac [CL_Model_nestOcc_instantiateList_locList] >>
  ‘hi <= D + q’ by intLib.ARITH_TAC >>
  ‘CL_Semantics_interp L sigma x = CL_Semantics_interp L sigma' x’ by
    metis_tac [CL_Model_interp_holeFree] >>
  qpat_x_assum ‘x::x' = ds’ (SUBST1_TAC o GSYM) >>
  Cases_on ‘bs’ >> simp [CL_Semantics_SpineFit_def] >>
  ‘CL_Semantics_AgreeOff (CL_Model_holeP (D + (q + 1)) lo hi)
    (CL_Semantics_cons h' sigma) (CL_Semantics_cons h' sigma')’ by
    (ONCE_REWRITE_TAC [ADD_ASSOC] >> irule CL_Model_agreeOff_holeP_cons >> asm_rewrite_tac []) >>
  ‘CL_Model_LocList D (q + 1) (CL_Expr_fvar (D + q) (CL_Expr_instantiateList h os 0)::os)’ by
    metis_tac [CL_Model_LocList_cons] >>
  ‘!t. MEM t tys ==> ~CL_Expr_nestOcc names lo hi t /\ CL_Expr_fvarsBelow D t’ by metis_tac [] >>
  first_x_assum (qspecl_then
    [‘q + 1’, ‘CL_Expr_fvar (D + q) (CL_Expr_instantiateList h os 0)::os’, ‘x'’] mp_tac) >>
  simp [] >>
  disch_then (qspecl_then [‘CL_Semantics_cons h' sigma’, ‘CL_Semantics_cons h' sigma'’] mp_tac) >>
  simp []
QED
