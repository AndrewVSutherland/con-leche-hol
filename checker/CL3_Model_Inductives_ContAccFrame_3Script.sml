Theory CL3_Model_Inductives_ContAccFrame_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Name
  CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Name
  CLT_Model_Env_EnvModel CLT_Semantics_Interp CLT_Semantics_Sat CLT_Semantics_Tower_TowerKit CLT_SetTheory_Core
  CLT_Term_Subst CLT_Term_Syntax CLT_Verify_Denote CLT_Verify_Shift CLT_Model_Rules_Inputs
  CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_LfpTuple CLT_SetTheory_Derive_Tg CLT_Verify_Denote_Lemmas
  CLT_Verify_InferLeaves CLT_Verify_Level CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_SetTheory_Derive_Univ CL_Semantics_Sat_1 CLT_SetModel_TupleTower CL3_Kernel_Inductives_Positivity_1
  CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4
  CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8
  CL3_Model_Inductives_ContN2_1 CL3_Model_Inductives_ContN2_2 CL3_Model_Inductives_ContN2_3
  CL3_Model_Inductives_ContN2_4 CL3_Model_Inductives_ContN2_5 CL3_Model_Inductives_ContN2_6
  CL3_Model_Inductives_ContN2_7 CL3_Model_Inductives_ContN2_8 CL3_Model_Inductives_ContN2_9
  CL3_Model_Inductives_ContN2_10 CL3_Model_Inductives_ContWalk_1 CL3_Model_Inductives_ContWalk_2
  CL3_Model_Inductives_ContWalk_3 CL3_Model_Inductives_ContWalk_4 CL3_Model_Inductives_ContWalk_5
  CL3_Model_Inductives_ContWalk_6 CL3_Model_Inductives_ContWalk_7 CL3_Model_Inductives_ContWalk_8
  CL3_Model_Inductives_ContWalk_9 CL3_Model_Inductives_ContWalk_10 CL3_Model_Inductives_ContWalk_11
  CL3_Model_Inductives_ContWalk_12 CL3_Model_Inductives_ContWalk_13 CL3_Model_Inductives_ContWalk_14
  CL3_Model_Inductives_NestPosAcc_1 CL3_Model_Inductives_NestPosAcc_2 CL3_Model_Inductives_NestPosMono_1
  CL3_Model_Inductives_NestPosMono_2 CL3_Model_Inductives_NestPosMono_3 CL3_Semantics_Inductives_FieldsEqOn_1
  CL3_Semantics_Inductives_HoleAcc_1 CL3_Semantics_Inductives_HoleAcc_2 CL3_Semantics_Inductives_HoleAcc_3
  CL3_Semantics_Inductives_HoleMono_1 CL3_Semantics_Inductives_HoleMono_2 CL3_Semantics_Inductives_TeleAcc_1
  CL3_Semantics_Inductives_TeleAcc_2 CL3_Semantics_Inductives_TeleAcc_3 CL3_Semantics_SubstAV_1
  CL3_Semantics_SubstAV_2 CL3_Semantics_Tower_FixTower_1 CL3_Semantics_Tower_FixTower_2
  CL3_Semantics_Tower_FixTower_3 CL3_Semantics_Tower_FixTower_4 CL3_Semantics_Tower_FixTower_5
  CL3_Semantics_Tower_FixTower_6 CL3_Semantics_Tower_FixTower_7 CL3_Semantics_Tower_FixTower_8
  CL3_Semantics_Tower_FixTower_9 CL3_Semantics_Tower_FixTower_10 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_SetModel_Access_1 CL3_SetModel_Access_2 CL3_SetModel_Access_3
  CL3_SetModel_Access_4 CL3_SetModel_Access_5 CL3_SetModel_Access_6 CL3_SetModel_Access_7 CL3_SetModel_Access_8
  CL3_SetModel_Access_9 CL3_Model_CtxOkP_1 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_Inductives_ContAccRel_1
  CL3_Model_Inductives_ContAccRel_2 CL3_Model_Inductives_ContAccRel_3 CL3_Model_Inductives_ContAccRel_4
  CL3_Model_Inductives_ContAccRel_5 CL3_Model_Inductives_ContAccRel_6 CL3_Model_Inductives_ContAccRel_7
  CL3_Model_Inductives_ContAccRel_8 CL3_Model_Inductives_ContLeaf_1 CL3_Model_Inductives_ContLeaf_2
  CL3_Model_Inductives_ContLeaf_3 CL3_Model_Inductives_ContLeaf_5 CL3_Model_Inductives_ContLeaf_6
  CL3_Semantics_NoBVar_1 CL3_Verify_Inductives_PosDeriv_1 CL3_Verify_Inductives_PosDeriv_2
  CL3_Verify_Inductives_PosDeriv_3 CL3_Model_Inductives_ContCtor_1 CL3_Model_Inductives_ContFrame_1
  CL3_Model_Inductives_ContFrame_2 CL3_Model_Inductives_ContFrame_3 CL3_Model_Inductives_ContAccFrame_1
  CL3_Model_Inductives_ContAccFrame_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.CtorWalkedA  Model_Inductives_ContAccFrame.lean:246 *)
Definition CL_Model_CtorWalkedA_def:
  (CL_Model_CtorWalkedA : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> (CL_Name -> num) -> num -> CL_NestCtx -> CL_NestHole list -> num -> CL_Level list -> CL_Expr list -> CL_Name list -> CL_Expr list -> CL_Term_Term list -> ((num -> 'V) -> (num -> 'V) -> bool) -> CL_ConstantVal # num -> bool)
    (L:'V CL_SetTheory_ops)
    (env:CL_Env)
    (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (phi:CL_Name -> num)
    (w:num)
    (ctx:CL_NestCtx)
    (prog:CL_NestHole list)
    (hi:num)
    (us:CL_Level list)
    (ds:CL_Expr list)
    (names:CL_Name list)
    (holes:CL_Expr list)
    (Delta:CL_Term_Term list)
    (R:(num -> 'V) -> (num -> 'V) -> bool)
    (x:CL_ConstantVal # num) <=>
    ALL_DISTINCT (FST x).levelParams /\
    (?(crest:CL_Expr) (ca:CL_Term_Term) (ks:CL_NestFieldKind list) (nds:CL_Expr list) (cur:CL_Expr).
       CL_nestCrest names us ds holes (CL_Expr_instantiateLevelParams (FST x).levelParams us (FST x).type) =
         SOME crest /\
       CL_Expr_looseBVarsBounded 0 crest /\
       CL_Verify_denote m env phi hi crest = SOME ca /\
       LENGTH nds = SND x /\
       CL_Expr_looseBVarsBounded 0 cur /\
       (!(i:num).
          i < SND x ==>
          CL_List_getD ks i CL_NestFieldKind_ordinary <> CL_NestFieldKind_ordinary ==>
          ~CL_structUsedLater (CL_closeTelescope nds hi cur) 0 i) /\
       CL_nestResHead cur /\
       EVERY (\(a:CL_Expr). ~CL_Expr_nestOcc ctx.names ctx.nP hi a) (CL_Expr_getAppArgs cur) /\
       CL_Model_PiAccThen L w ctx prog (CL_Model_ResultAt L env m phi ctx.nP hi (hi + SND x) cur) (SND x) hi
         nds
         R
         ca /\
       CL_Model_OutTele L env m phi ctx prog ks nds hi Delta ca)
End

(* Lean: ConLeche.Model.FieldsBound.of_eqOn'  Model_Inductives_ContAccFrame.lean:270 *)
Theorem CL_Model_FieldsBound_of_eqOn':
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (Delta:CL_Term_Term list) (As:CL_Term_Term list) (Bs:CL_Term_Term list) (rho:num -> 'V).
       CL_Semantics_FieldsEqOn L Delta As Bs ==>
       CL_Semantics_Sat L Delta rho ==>
       CL_Semantics_FieldsBound L w rho Bs ==>
       CL_Semantics_FieldsBound L w rho As)
Proof
  rpt gen_tac >> disch_tac >> gen_tac >> rpt gen_tac >>
  map_every qid_spec_tac [`rho`, `Bs`, `Delta`, `As`] >>
  Induct_on `As` >> rpt gen_tac >> Cases_on `Bs` >>
  simp [CL_Semantics_FieldsEqOn_def, CL_Semantics_FieldsBound_def] >>
  rpt strip_tac >> metis_tac [CL_Semantics_Sat_cons]
QED

(* Lean: ConLeche.Model.fieldsBound_substTele  Model_Inductives_ContAccFrame.lean:283 *)
Theorem CL_Model_fieldsBound_substTele:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (tau:num -> CL_Term_Term) (ab:CL_Term_Term list) (k:num) (rho:num -> 'V).
       CL_Semantics_FieldsBound L w (CL_Semantics_substE L tau k rho) ab ==>
       CL_Semantics_FieldsBound L w rho (CL_Term_Term_substTele tau k ab))
Proof
  rpt gen_tac >> disch_tac >> rpt gen_tac >> qid_spec_tac `rho` >>
  qid_spec_tac `k` >> Induct_on `ab` >>
  simp [CL_Term_Term_substTele_def, CL_Semantics_FieldsBound_def,
        CL_Semantics_interp_substAV] >>
  rpt strip_tac >> metis_tac [CL_Semantics_cons_substE]
QED

(* Lean: ConLeche.Model.spineFitN_of_hfits  Model_Inductives_ContAccFrame.lean:303 *)
Theorem CL_Model_spineFitN_of_hfits:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(D:'V CL_Model_LfpDatum) (psi:CL_Name -> num) (c:num) (j:num) (ab:CL_Term_Term list) (Delta:CL_Term_Term list) (Delta':CL_Term_Term list) (N:CL_Term_Term list).
       CL_Semantics_FieldsEqOn L Delta ab (D.fields psi c j) ==>
       (!(tau:num -> CL_Term_Term).
          CL_Semantics_FieldsEqOn L Delta' (CL_Term_Term_substTele tau 0 ab) N ==>
          (!(sigma:num -> 'V) (rhop:num -> 'V) (X:num -> 'V).
             CL_Semantics_substE L tau 0 sigma = CL_Model_LfpDatum_frame L D psi rhop X ==>
             CL_Semantics_Sat L Delta (CL_Model_LfpDatum_frame L D psi rhop X) ==>
             CL_Semantics_Sat L Delta' sigma ==>
             (!(t:'V) (fs:'V list).
                CL_Model_LfpDatum_HFits L D psi rhop X t c j fs ==> CL_Semantics_SpineFit L sigma N fs))))
Proof
  rpt strip_tac >>
  qpat_x_assum `CL_Model_LfpDatum_HFits _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [CL_Model_LfpDatum_HFits_def]) >>
  `CL_Semantics_SpineFit L (CL_Model_LfpDatum_frame L D psi rhop X) ab fs`
    by metis_tac [CL_Semantics_FieldsEqOn_spineFit_iff] >>
  `CL_Semantics_SpineFit L sigma (CL_Term_Term_substTele tau 0 ab) fs`
    by metis_tac [CL_Semantics_spineFit_substTele] >>
  metis_tac [CL_Semantics_FieldsEqOn_spineFit_iff]
QED

(* Lean: ConLeche.Model.hfits_of_spineFitN  Model_Inductives_ContAccFrame.lean:316 *)
Theorem CL_Model_hfits_of_spineFitN:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(phi:CL_Name -> num) (D:'V CL_Model_LfpDatum) (psi:CL_Name -> num) (c:num) (j:num) (nF:num) (ctx:CL_NestCtx) (hi':num) (cur:CL_Expr) (ab:CL_Term_Term list) (Delta:CL_Term_Term list) (Delta':CL_Term_Term list) (N:CL_Term_Term list).
          CL_Semantics_FieldsEqOn L Delta ab (D.fields psi c j) ==>
          LENGTH ab = nF ==>
          (!(tau:num -> CL_Term_Term) (p:num).
             CL_Term_Term_liftN nF (tau (D.k - 1 - c)) 0 = CL_Term_Term_bvar p ==>
             CL_Semantics_FieldsEqOn L Delta' (CL_Term_Term_substTele tau 0 ab) N ==>
             (!(R':(num -> 'V) -> (num -> 'V) -> bool).
                CL_Model_ResultAt L env m phi ctx.nP hi' (hi' + nF) cur
                  (CL_Semantics_FrameRel_underBothTele L R' N)
                  (CL_Term_Term_substAV tau
                     (CL_Term_Term_mkAppN (CL_Term_Term_bvar (nF + (D.k - 1 - c))) (D.resIdx psi c j))
                     (LENGTH ab)) ==>
                CL_nestResHead cur ==>
                EVERY (\(x:CL_Expr). ~CL_Expr_nestOcc ctx.names ctx.nP hi' x) (CL_Expr_getAppArgs cur) ==>
                (!(sigmaS:num -> 'V) (sigmaL:num -> 'V) (rhopS:num -> 'V) (rhopL:num -> 'V) (XS:num -> 'V) (XL:num -> 'V).
                   R' sigmaS sigmaL ==>
                   CL_Semantics_substE L tau 0 sigmaS = CL_Model_LfpDatum_frame L D psi rhopS XS ==>
                   CL_Semantics_substE L tau 0 sigmaL = CL_Model_LfpDatum_frame L D psi rhopL XL ==>
                   CL_Semantics_Sat L Delta (CL_Model_LfpDatum_frame L D psi rhopS XS) ==>
                   CL_Semantics_Sat L Delta (CL_Model_LfpDatum_frame L D psi rhopL XL) ==>
                   CL_Semantics_Sat L Delta' sigmaS ==>
                   CL_Semantics_Sat L Delta' sigmaL ==>
                   (!(t:'V) (fs:'V list).
                      CL_Model_LfpDatum_HFits L D psi rhopS XS t c j fs ==>
                      CL_Semantics_SpineFit L sigmaL N fs ==>
                      CL_Model_LfpDatum_HFits L D psi rhopL XL t c j fs))))))
Proof
  rpt strip_tac >>
  `CL_Semantics_SpineFit L sigmaS N fs`
    by metis_tac [CL_Model_spineFitN_of_hfits] >>
  qpat_x_assum `CL_Model_LfpDatum_HFits _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [CL_Model_LfpDatum_HFits_def]) >>
  `LENGTH fs = nF` by
    metis_tac [CL_Semantics_SpineFit_length_eq,
               CL_Semantics_FieldsEqOn_length_eq, CL_Model_substTele_length] >>
  `CL_Semantics_SpineFit L sigmaL (CL_Term_Term_substTele tau 0 ab) fs`
    by metis_tac [CL_Semantics_FieldsEqOn_spineFit_iff] >>
  `CL_Semantics_SpineFit L (CL_Model_LfpDatum_frame L D psi rhopL XL) ab fs`
    by metis_tac [CL_Semantics_spineFit_substTele] >>
  `CL_Semantics_SpineFit L (CL_Model_LfpDatum_frame L D psi rhopL XL) (D.fields psi c j) fs`
    by metis_tac [CL_Semantics_FieldsEqOn_spineFit_iff] >>
  simp [CL_Model_LfpDatum_HFits_def] >> rpt strip_tac >>
  qpat_x_assum `!l. l < LENGTH (D.ids c psi) ==> _`
    (qspec_then `l` mp_tac) >> simp [] >> strip_tac >>
  qexists_tac `e` >> simp [] >>
  `MEM e (D.resIdx psi c j)` by metis_tac [oEL_EQ_EL, EL_MEM] >>
  `CL_Semantics_ConstOn L (CL_Semantics_FrameRel_underBothTele L R' N)
     (CL_Term_Term_substAV tau e nF)` by
    metis_tac [CL_Model_resIdx_constOn] >>
  `CL_Semantics_FrameRel_underBothTele L R' N
      (CL_Semantics_consList fs sigmaS) (CL_Semantics_consList fs sigmaL)`
    by metis_tac [CL_Semantics_FrameRel_underBothTele_consList] >>
  qpat_x_assum `CL_Semantics_ConstOn _ _ _`
    (mp_tac o Q.SPECL [`CL_Semantics_consList fs sigmaS`, `CL_Semantics_consList fs sigmaL`]
            o REWRITE_RULE [CL_Semantics_ConstOn_def]) >>
  simp [CL_Semantics_interp_substAV] >>
  `!sigma. CL_Semantics_substE L tau nF (CL_Semantics_consList fs sigma) =
           CL_Semantics_consList fs (CL_Semantics_substE L tau 0 sigma)` by
    metis_tac [CL_Semantics_substE_consList, ADD_0] >>
  simp []
QED

(* Lean: ConLeche.Model.frameVal  Model_Inductives_ContAccFrame.lean:361 *)
Definition CL_Model_frameVal_def:
  (CL_Model_frameVal : 'V CL_SetTheory_ops -> 'V CL_Model_LfpDatum -> (CL_Name -> num) -> (CL_Name # CL_Expr) list -> CL_Term_Term list -> num -> (num -> 'V) -> (num -> 'V) -> num -> 'V)
    (L:'V CL_SetTheory_ops)
    (D:'V CL_Model_LfpDatum)
    (psi:CL_Name -> num)
    (grp:(CL_Name # CL_Expr) list)
    (dsa:CL_Term_Term list)
    (hi:num)
    (rho:num -> 'V)
    (Y:num -> 'V) =
    CL_Semantics_consList (CL_Model_grpVals L D psi grp (CL_Model_keyFrame L dsa hi rho) Y) rho
End

(* Lean: ConLeche.Model.frameOcc  Model_Inductives_ContAccFrame.lean:366 *)
Definition CL_Model_frameOcc_def:
  (CL_Model_frameOcc : 'V CL_SetTheory_ops -> 'V CL_Model_LfpDatum -> (CL_Name -> num) -> (CL_Name # CL_Expr) list -> num # ('V list # 'V) -> num # ('V # 'V))
    (L:'V CL_SetTheory_ops)
    (D:'V CL_Model_LfpDatum)
    (psi:CL_Name -> num)
    (grp:(CL_Name # CL_Expr) list)
    (oo:num # ('V list # 'V)) =
    (CL_List_idxOf
       (FST (CL_List_getD grp (LENGTH grp - 1 - FST oo) (CL_instInhabitedName, CL_instInhabitedExpr)))
       D.names,
     (CL_Semantics_tupW L
        (D.u
           (CL_List_idxOf
              (FST (CL_List_getD grp (LENGTH grp - 1 - FST oo) (CL_instInhabitedName, CL_instInhabitedExpr)))
              D.names)
           psi)
        (FST (SND oo)),
      SND (SND oo)))
End

(* Lean: ConLeche.Model.frameVal_lt  Model_Inductives_ContAccFrame.lean:373 *)
Theorem CL_Model_frameVal_lt:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(D:'V CL_Model_LfpDatum) (psi:CL_Name -> num) (grp:(CL_Name # CL_Expr) list) (dsa:CL_Term_Term list) (hi:num) (rho:num -> 'V) (Y:num -> 'V) (i:num).
       i < LENGTH grp ==>
       CL_Model_frameVal L D psi grp dsa hi rho Y i =
         CL_Model_LfpDatum_holeVal L D psi (CL_Model_keyFrame L dsa hi rho) Y
           (CL_List_idxOf
              (FST (CL_List_getD grp (LENGTH grp - 1 - i) (CL_instInhabitedName, CL_instInhabitedExpr)))
              D.names))
Proof
  rpt strip_tac >> simp [CL_Model_frameVal_def] >>
  qabbrev_tac `vs = CL_Model_grpVals L D psi grp (CL_Model_keyFrame L dsa hi rho) Y` >>
  `LENGTH vs = LENGTH grp` by simp [Abbr `vs`, CL_Model_grpVals_def] >>
  `i < LENGTH vs` by simp [] >>
  `CL_Semantics_consList vs rho i =
     CL_List_getD vs (LENGTH vs - 1 - i) (CL_SetTheory_pt L)` by
    metis_tac [CL_Semantics_consList_getD_of_lt] >>
  `LENGTH grp - 1 - i < LENGTH grp` by decide_tac >>
  simp [Abbr `vs`, CL_Model_grpVals_def, CL_List_getD_def, oEL_THM,
        CL_Option_getD_def, EL_MAP]
QED

(* Lean: ConLeche.Model.frameVal_ge  Model_Inductives_ContAccFrame.lean:386 *)
Theorem CL_Model_frameVal_ge:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(D:'V CL_Model_LfpDatum) (psi:CL_Name -> num) (grp:(CL_Name # CL_Expr) list) (dsa:CL_Term_Term list) (hi:num) (rho:num -> 'V) (Y:num -> 'V) (i:num).
       CL_Model_frameVal L D psi grp dsa hi rho Y (i + LENGTH grp) = rho i)
Proof
  rpt strip_tac >> simp [CL_Model_frameVal_def] >>
  qspecl_then [`CL_Model_grpVals L D psi grp (CL_Model_keyFrame L dsa hi rho) Y`,
               `rho`, `i`] mp_tac CL_Semantics_consList_apply_add >>
  simp [CL_Model_grpVals_length]
QED

(* Lean: ConLeche.Model.holds_frameVal_ge  Model_Inductives_ContAccFrame.lean:393 *)
Theorem CL_Model_holds_frameVal_ge:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(D:'V CL_Model_LfpDatum) (psi:CL_Name -> num) (grp:(CL_Name # CL_Expr) list) (dsa:CL_Term_Term list) (hi:num) (rho:num -> 'V) (Y:num -> 'V) (oo:num # ('V list # 'V)).
       LENGTH grp <= FST oo ==>
       (CL_Semantics_Holds L (CL_Model_frameVal L D psi grp dsa hi rho Y) oo <=>
          CL_Semantics_Holds L rho (FST oo - LENGTH grp, SND oo)))
Proof
  rpt strip_tac >> simp [CL_Semantics_Holds_def] >>
  `FST oo = (FST oo - LENGTH grp) + LENGTH grp` by decide_tac >>
  `CL_Model_frameVal L D psi grp dsa hi rho Y (FST oo) =
     rho (FST oo - LENGTH grp)` by metis_tac [CL_Model_frameVal_ge] >>
  simp []
QED
