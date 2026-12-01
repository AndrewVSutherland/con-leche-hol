Theory CL3_Model_Inductives_BlockAccRun_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Semantics_Interp CLT_SetTheory_Core CLT_Kernel_Expr CLT_SetTheory_Derive_Univ
  CLT3_Kernel_Inductives_Positivity CL_SetTheory_Derive_Univ_1 CLT_Semantics_Tower_TowerKit CLT_Semantics_Sat
  CLT_SetTheory_Derive_Empty CLT_Kernel_Name CL3_Semantics_Inductives_HoleAcc_1
  CL3_Semantics_Inductives_HoleAcc_2 CL3_Semantics_Inductives_HoleAcc_3 CL3_Semantics_Inductives_HoleMono_1
  CL3_Semantics_Inductives_HoleMono_2 CL3_Semantics_Inductives_TeleAcc_1 CL3_Semantics_Inductives_TeleAcc_2
  CL3_Semantics_Inductives_TeleAcc_3 CL3_Model_Inductives_NestPosAcc_1 CL3_Model_Inductives_NestPosAcc_2
  CL3_Semantics_Inductives_FieldsEqOn_1 CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
  CL3_Model_Inductives_NestPosMono_1 CL3_Model_Inductives_NestPosMono_2 CL3_Model_Inductives_NestPosMono_3
  CL3_Model_Env_LfpAcc_1 CL3_Model_Env_LfpAcc_2 CL3_Model_Env_LfpAcc_3 CL3_Model_Env_LfpAcc_4
  CL3_Model_Env_LfpAcc_5 CL3_Model_Env_LfpAcc_6 CL3_Model_Env_LfpAcc_7 CL3_Model_Env_LfpAcc_8
  CL3_Model_Inductives_BlockRep_1 CL3_Model_Inductives_BlockRep_2 CL3_Model_Inductives_BlockRep_3
  CL3_Model_Inductives_BlockRep_4 CL3_Model_Inductives_BlockRep_5 CL3_Model_Env_BlockLfp_1
  CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5
  CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());
(* Lean: ConLeche.Model.TeleAccP.congr  Model_Inductives_BlockAccRun.lean:45 *)
Theorem CL_Model_TeleAccP_congr:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (Af:num -> (num -> 'V) -> 'V) (Af':num -> (num -> 'V) -> 'V) (Fs:CL_Term_Term list) (l:num) (Q:num -> num -> bool) (R:(num -> 'V) -> (num -> 'V) -> bool).
       (!(l':num). l <= l' ==> l' < l + LENGTH Fs ==> Af l' = Af' l') ==>
       CL_Semantics_TeleAccP L w Af l Q R Fs ==>
       CL_Semantics_TeleAccP L w Af' l Q R Fs)
Proof
  gen_tac >> strip_tac >> ntac 3 gen_tac >>
  Induct >> simp [CL_Semantics_TeleAccP_def] >>
  rpt gen_tac >> disch_tac >> strip_tac >>
  `Af l = Af' l` by
    (qpat_x_assum `!j. l <= j ==> _` (qspec_then `l` mp_tac) >> simp []) >>
  gvs [] >>
  qpat_x_assum `!l Q R. _` irule >> simp [] >>
  rpt strip_tac >> qpat_x_assum `!j. l <= j ==> _` irule >> decide_tac
QED

(* Lean: ConLeche.Model.shiftQ_congr  Model_Inductives_BlockAccRun.lean:57 *)
Theorem CL_Model_shiftQ_congr:
  !(Q:num -> num -> bool) (Q':num -> num -> bool).
    (!(i:num) (n:num). Q i n <=> Q' i n) ==>
    (!(i:num) (n:num). CL_Semantics_shiftQ Q i n <=> CL_Semantics_shiftQ Q' i n)
Proof
  rpt gen_tac >> strip_tac >> Cases_on `i` >> simp [CL_Semantics_shiftQ_def]
QED

(* Lean: ConLeche.Model.teleAccP_of_piAccThen  Model_Inductives_BlockAccRun.lean:62 *)
Theorem CL_Model_teleAccP_of_piAccThen:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (ctx:CL_NestCtx) (prog:CL_NestHole list) (Qf:((num -> 'V) -> (num -> 'V) -> bool) -> CL_Term_Term -> bool) (abD:CL_Term_Term list) (abN:CL_Term_Term list) (B:CL_Term_Term) (d:num) (l:num) (nds:CL_Expr list) (Delta:CL_Term_Term list) (R:(num -> 'V) -> (num -> 'V) -> bool) (Q:num -> num -> bool).
       CL_Semantics_FieldsEqOn L Delta abD abN ==>
       (!(rho:num -> 'V) (rho0:num -> 'V).
          R rho rho0 ==> CL_Semantics_Sat L Delta rho /\ CL_Semantics_Sat L Delta rho0) ==>
       (!(rho:num -> 'V) (rho0:num -> 'V). R rho rho0 ==> w <> 0 ==> CL_Semantics_FieldsBound L w rho abN) ==>
       (!(i:num) (n:num). CL_Model_HoleQ ctx prog d i n <=> Q i n) ==>
       CL_NestCtx_hiAt ctx (LENGTH prog) <= d ==>
       CL_Model_PiAccThen L w ctx prog Qf (LENGTH abD) d nds R (CL_Semantics_mkPisAV abD B) ==>
       (?(Af:num -> (num -> 'V) -> 'V).
          CL_Semantics_TeleAccP L w Af l Q R abN /\
          (!(i:num) (nd:CL_Expr).
             i < LENGTH abD ==>
             oEL i nds = SOME nd ==>
             CL_Semantics_InvOn (CL_Model_MentP ctx.nP (CL_NestCtx_hiAt ctx (LENGTH prog)) (d + i) nd)
               (Af (l + i))) /\
          Qf (CL_Semantics_FrameRel_underBothTele L R abN) B))
Proof
  rpt gen_tac >> strip_tac >> ntac 4 gen_tac >>
  Induct_on `abD` >> Cases_on `abN` >>
  simp [CL_Semantics_FieldsEqOn_def, CL_Semantics_TeleAccP_def,
        CL_Semantics_mkPisAV_def, CL_Model_PiAccThen_def,
        CL_Semantics_FrameRel_underBothTele_def] >>
  rpt gen_tac >>
  rename1 `CL_Semantics_FieldsEqOn L (x::Delta) abD abN` >>
  rename1 `CL_Semantics_FieldsBound L w _ (y::abN)` >>
  Cases_on `nds` >> simp [CL_Model_PiAccThen_def] >>
  rename1 `oEL _ (nd::nds)` >>
  rpt strip_tac >>
  `!sigma sigma0. CL_Semantics_FrameRel_underBoth L R x sigma sigma0 ==>
    CL_Semantics_Sat L (x::Delta) sigma /\ CL_Semantics_Sat L (x::Delta) sigma0` by
    metis_tac [CL_Semantics_underBoth_dom] >>
  `!sigma sigma0. CL_Semantics_FrameRel_underBoth L R x sigma sigma0 ==>
    w <> 0 ==> CL_Semantics_FieldsBound L w sigma abN` by
    (simp [CL_Semantics_FrameRel_underBoth_def] >> rpt strip_tac >>
     qpat_x_assum `!rho rho0. R rho rho0 ==> w <> 0 ==> _` drule_all >>
     simp [CL_Semantics_FieldsBound_def] >> metis_tac []) >>
  `!i n. CL_Model_HoleQ ctx prog (d + 1) i n <=> CL_Semantics_shiftQ Q i n` by
    metis_tac [CL_Model_shiftQ_holeQ, CL_Model_shiftQ_congr] >>
  `CL_NestCtx_hiAt ctx (LENGTH prog) <= d + 1` by decide_tac >>
  qpat_x_assum `!abN B d l nds Delta R Q. _`
    (qspecl_then [`abN`, `B`, `d + 1`, `l + 1`, `nds`, `x::Delta`,
                  `CL_Semantics_FrameRel_underBoth L R x`, `CL_Semantics_shiftQ Q`] mp_tac) >>
  simp [] >> ntac 2 (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
  rename1 `CL_Semantics_TeleAccP L w Af' (l + 1) _ _ abN` >>
  `CL_Semantics_FrameRel_underBoth L R x = CL_Semantics_FrameRel_underBoth L R y` by
    metis_tac [CL_Semantics_underBoth_eq_of_eqOn] >>
  qexists_tac `\j. if j = l then Af else Af' j` >> simp [CL_Semantics_TeleAccP_def] >>
  rpt conj_tac
  >~ [`CL_Semantics_AccOn L w Q R Af y`] >- (`CL_Semantics_AccOn L w Q R Af x` by metis_tac [CL_Model_AccOn_congrQ] >>
      drule CL_Semantics_AccOn_of_eqOn >>
      disch_then (qspecl_then [`w`, `Q`, `R`, `CL_Semantics_Sat L Delta`] mp_tac) >>
      simp [] >> disch_then (qspecl_then [`Af`, `y`, `x`] irule) >> metis_tac [])
  >~ [`CL_Semantics_SmallAt _ _ _`] >- (rw [CL_Semantics_SmallAt_def] >> irule CL_SetTheory_mem_tg_of_mem_univ >>
      simp [] >> qpat_x_assum `!rho rho0. R rho rho0 ==> w <> 0 ==> _` drule_all >>
      simp [CL_Semantics_FieldsBound_def])
  >~ [`CL_Semantics_TeleAccP L w _ (l + 1) _ _ abN`] >-
     (drule CL_Model_TeleAccP_congr >>
      disch_then (qspecl_then [`w`, `Af'`, `\j. if j = l then Af else Af' j`,
        `abN`, `l + 1`, `CL_Semantics_shiftQ Q`,
        `CL_Semantics_FrameRel_underBoth L R y`] irule) >>
      fs [] >> rpt strip_tac >> `l' <> l` by decide_tac >> simp [])
  >~ [`CL_Semantics_InvOn _ _`] >- (rpt gen_tac >> Cases_on `i` >> simp [oEL_def] >> rpt strip_tac
      >- gvs [] >>
      `l + SUC n <> l` by decide_tac >>
      `l + SUC n = n + (l + 1) /\ d + SUC n = d + (n + 1)` by decide_tac >>
      metis_tac []) >>
  fs []
QED

(* Lean: ConLeche.Model.resC_of_resultIdxConst  Model_Inductives_BlockAccRun.lean:134 *)
Theorem CL_Model_resC_of_resultIdxConst:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(R:(num -> 'V) -> (num -> 'V) -> bool) (Fs:CL_Term_Term list) (h:num) (es:CL_Term_Term list).
       CL_Model_ResultIdxConst L (CL_Semantics_FrameRel_underBothTele L R Fs)
         (CL_Term_Term_mkAppN (CL_Term_Term_bvar h) es) ==>
       (!(rho:num -> 'V) (rho':num -> 'V).
          R rho rho' ==>
          (!(fs:'V list).
             CL_Semantics_SpineFit L rho Fs fs ==>
             CL_Semantics_SpineFit L rho' Fs fs ==>
             (!(e:CL_Term_Term).
                MEM e es ==>
                CL_Semantics_interp L (CL_Semantics_consList fs rho) e =
                  CL_Semantics_interp L (CL_Semantics_consList fs rho') e))))
Proof
  rw [CL_Model_ResultIdxConst_def] >>
  drule CL_Model_mkAppN_bvar_inj >> strip_tac >> gvs [] >>
  `CL_Semantics_FrameRel_underBothTele L R Fs (CL_Semantics_consList fs rho)
      (CL_Semantics_consList fs rho')` by
    metis_tac [CL_Semantics_FrameRel_underBothTele_consList] >>
  metis_tac [CL_Semantics_ConstOn_def]
QED

(* Lean: ConLeche.Model.holeQ_top_iff  Model_Inductives_BlockAccRun.lean:149 *)
Theorem CL_Model_holeQ_top_iff:
  !(d:'V CL_Model_BlockData) (psi:CL_Name -> num) (ctx:CL_NestCtx).
    CL_NestCtx_hiAt ctx 0 = d.nP + d.k ==>
    LENGTH ctx.names = d.k ==>
    ctx.nP = d.nP ==>
    (!(t:num). t < d.k ==> LENGTH ((CL_Model_BlockData_toLfp d).ids t psi) = CL_List_getD ctx.nIdxs t 0) ==>
    (!(i:num) (n:num).
       CL_Model_HoleQ ctx [] (CL_NestCtx_hiAt ctx 0) i n <=>
         CL_Model_LfpDatum_MemberQ (CL_Model_BlockData_toLfp d) psi i n)
Proof
  rpt gen_tac >> strip_tac >> strip_tac >> strip_tac >> strip_tac >>
  simp [CL_Model_HoleQ_def, CL_Model_LfpDatum_MemberQ_def, CL_Model_BlockData_toLfp_def] >>
  rpt gen_tac >> eq_tac >> strip_tac >> qexists_tac `t` >>
  fs [CL_Model_BlockData_toLfp_def] >> rpt conj_tac >>
  TRY (first_x_assum (qspec_then `t` mp_tac) >> simp [] >> NO_TAC) >>
  decide_tac
QED
