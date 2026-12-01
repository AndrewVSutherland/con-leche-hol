Theory CL3_Model_Inductives_NestPosAcc_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Kernel_Name CLT_Term_Syntax CLT_Verify_Denote_VClosed CL_Verify_Denote_Shift_2 CLT_Kernel_ExprOps
  CLT_Kernel_Env CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_Verify_Shift CLT_Verify_Denote CL_Kernel_Name_1
  CLT3_Kernel_Inductives_Positivity CLT_Semantics_Interp CLT_Semantics_Sat CL_Semantics_Sat_1
  CL3_Kernel_Inductives_Positivity_1 CL3_Model_Inductives_NestPosMono_1 CL3_Model_Inductives_NestPosMono_2
  CL3_Model_Inductives_NestPosMono_3 CL3_Semantics_NoBVar_1 CL3_Semantics_Inductives_HoleAcc_1
  CL3_Semantics_Inductives_HoleAcc_2 CL3_Semantics_Inductives_HoleAcc_3 CL3_Model_Inductives_NestPosOut_1
  CL3_Semantics_Inductives_HoleMono_1 CL3_Semantics_Inductives_HoleMono_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.MentNH  Model_Inductives_NestPosAcc.lean:47 *)
Definition CL_Model_MentNH_def:
  (CL_Model_MentNH : num -> num -> num -> CL_Expr -> num -> bool) (lo:num) (hi:num) (d:num) (nff:CL_Expr)
    (i:num) <=>
    i < d /\ CL_Expr_nestOcc [] (d - 1 - i) (d - i) nff /\ ~CL_Model_holeP d lo hi i
End

(* Lean: ConLeche.Model.noBVar_exists'  Model_Inductives_NestPosAcc.lean:53 *)
Theorem CL_Model_noBVar_exists':
  !(e:CL_Term_Term) (P:'alpha -> num -> bool).
    (!(a:'alpha). CL_Semantics_NoBVar (P a) e) ==> CL_Semantics_NoBVar (\(i:num). ?(a:'alpha). P a i) e
Proof
  sg `!P:'alpha -> num -> bool.
        CL_Semantics_shiftP (\i. ?a. P a i) = (\i. ?a. CL_Semantics_shiftP (P a) i)`
  >- (simp [FUN_EQ_THM] >> rpt gen_tac >> rename1 `CL_Semantics_shiftP _ i` >>
      Cases_on `i` >> simp [CL_Semantics_shiftP_def]) >>
  Induct >> simp [CL_Semantics_NoBVar_def, FORALL_AND_THM] >>
  rpt strip_tac >> TRY (first_x_assum irule) >>
  rename1 `CL_Semantics_NoBVar (\i. ?a. CL_Semantics_shiftP (P a) i) body` >>
  qpat_x_assum `!PP. _ ==> CL_Semantics_NoBVar _ body`
    (qspec_then `\a:'alpha. CL_Semantics_shiftP (P a)` mp_tac) >> simp []
QED

(* Lean: ConLeche.Model.noBVar_not_mentNH  Model_Inductives_NestPosAcc.lean:88 *)
Theorem CL_Model_noBVar_not_mentNH:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(phi:CL_Name -> num) (lo:num) (hi:num) (d:num) (a:CL_Expr) (nff:CL_Expr) (ta:CL_Term_Term).
          CL_Expr_WScoped d a ==>
          CL_Expr_looseBVarsBounded 0 a ==>
          CL_Semantics_NoBVar (CL_Model_holeP d lo hi) ta ==>
          (!(s:num). s < d ==> ~CL_Expr_nestOcc [] s (s + 1) nff ==> ~CL_Expr_nestOcc [] s (s + 1) a) ==>
          CL_Verify_denote m env phi d a = SOME ta ==>
          CL_Semantics_NoBVar (\(i:num). ~CL_Model_MentNH lo hi d nff i) ta))
Proof
  rpt strip_tac >>
  `CL_Term_Term_bvarsBelow d ta` by
    (`!n psi. CL_Term_Term_Closed (m n psi)` by fs [CL_Model_EnvModel_def] >>
     metis_tac [CL_Verify_denote_bvarsBelow]) >>
  `CL_Semantics_NoBVar (\i. d <= i) ta` by
    (irule CL_Semantics_NoBVar_of_bvarsBelow >> qexists_tac `d` >> simp []) >>
  `!s. CL_Semantics_NoBVar
         (\i. s < d /\ ~CL_Expr_nestOcc [] s (s+1) nff /\ CL_Model_holeP d s (s+1) i) ta` by
    (qx_gen_tac `s` >> Cases_on `s < d /\ ~CL_Expr_nestOcc [] s (s+1) nff` >>
     asm_simp_tac bool_ss [GSYM CONJ_ASSOC] >> CONV_TAC (DEPTH_CONV ETA_CONV) >|
     [qpat_x_assum `s < d /\ _` strip_assume_tac >>
      `s+1 <= d` by decide_tac >> metis_tac [CL_Model_denote_noBVar_of_nestOcc],
      irule CL_Semantics_NoBVar_of_bvarsBelow >> qexists_tac `d` >> simp [] >> metis_tac []]) >>
  Q.ISPECL_THEN [`ta`,
    `\(k:num option option) i. case k of NONE => d <= i
      | SOME NONE => CL_Model_holeP d lo hi i
      | SOME (SOME s) => s < d /\ ~CL_Expr_nestOcc [] s (s+1) nff /\ CL_Model_holeP d s (s+1) i`]
    mp_tac CL_Model_noBVar_exists' >>
  impl_tac >- (qx_gen_tac `k` >> Cases_on `k` >> simp [] >> Cases_on `x` >>
               simp [] >> CONV_TAC (DEPTH_CONV ETA_CONV) >> simp []) >>
  disch_then (fn th => irule CL_Semantics_NoBVar_mono >>
    exists_tac (rand (rator (concl th))) >> assume_tac th) >>
  asm_simp_tac bool_ss [] >> qx_gen_tac `i` >> strip_tac >>
  Cases_on `i < d` >| [ALL_TAC, qexists_tac `NONE` >> simp [] >> decide_tac] >>
  Cases_on `CL_Model_holeP d lo hi i` >- (qexists_tac `SOME NONE` >> simp []) >>
  qexists_tac `SOME (SOME (d - 1 - i))` >> simp [CL_Model_holeP_def] >>
  `d - 1 - i < d /\ d - 1 - i + 1 = d - i` by decide_tac >>
  fs [CL_Model_MentNH_def]
QED

(* Lean: ConLeche.Model.mentNH_body  Model_Inductives_NestPosAcc.lean:126 *)
Theorem CL_Model_mentNH_body:
  !(lo:num) (hi:num) (dep:num) (a:CL_Expr) (nb:CL_Expr) (i:num).
    CL_Model_MentNH lo hi (dep + 1) nb i ==>
    CL_Semantics_liftM (CL_Model_MentNH lo hi dep (CL_Expr_forallE a (CL_Expr_abstract1 nb dep 0))) i
Proof
  rpt gen_tac >> Cases_on `i` >>
  simp [CL_Semantics_liftM_def, CL_Model_MentNH_def,
        CL_Model_holeP_def, CL_Expr_nestOcc_def] >>
  strip_tac >>
  `n < dep /\ dep + 1 - 1 - SUC n = dep - 1 - n /\
   dep + 1 - SUC n = dep - n /\ ~(dep - 1 - n <= dep /\ dep < dep - n)` by decide_tac >>
  fs [CL_Model_nestOcc_abstract1, GSYM ADD1]
QED

(* Lean: ConLeche.Model.nestOcc_nil_of_leaves  Model_Inductives_NestPosAcc.lean:139 *)
Theorem CL_Model_nestOcc_nil_of_leaves:
  !(q:num) (e:CL_Expr).
    (!(z:num # CL_Expr). MEM z (CL_Expr_fvarLeaves e) ==> FST z <> q) ==> ~CL_Expr_nestOcc [] q (q + 1) e
Proof
  gen_tac >> Induct >>
  simp [CL_Expr_fvarLeaves_def, CL_Expr_nestOcc_def, MEM_APPEND, DISJ_IMP_THM, FORALL_AND_THM] >>
  TRY (metis_tac []) >> rpt strip_tac >> decide_tac
QED

(* Lean: ConLeche.Model.leaf_of_nestOcc  Model_Inductives_NestPosAcc.lean:179 *)
Theorem CL_Model_leaf_of_nestOcc:
  !(q:num) (e:CL_Expr).
    CL_Expr_nestOcc [] q (q + 1) e ==> (?(l:num # CL_Expr). MEM l (CL_Expr_fvarLeaves e) /\ FST l = q)
Proof
  metis_tac [CL_Model_nestOcc_nil_of_leaves]
QED

(* Lean: ConLeche.Model.MentP  Model_Inductives_NestPosAcc.lean:186 *)
Definition CL_Model_MentP_def:
  (CL_Model_MentP : num -> num -> num -> CL_Expr -> num -> bool) (lo:num) (hi:num) (d:num) (nff:CL_Expr)
    (i:num) <=>
    CL_Model_MentNH lo hi d nff i \/ i < d /\ d - 1 - i < lo
End

(* Lean: ConLeche.Model.mentP_body  Model_Inductives_NestPosAcc.lean:193 *)
Theorem CL_Model_mentP_body:
  !(lo:num) (hi:num) (dep:num) (a:CL_Expr) (nb:CL_Expr) (i:num).
    CL_Model_MentP lo hi (dep + 1) nb i ==>
    CL_Semantics_liftM (CL_Model_MentP lo hi dep (CL_Expr_forallE a (CL_Expr_abstract1 nb dep 0))) i
Proof
  rpt gen_tac >> Cases_on `i` >> simp [CL_Semantics_liftM_def, CL_Model_MentP_def] >>
  strip_tac
  >- (disj1_tac >>
      mp_tac (Q.SPECL [`lo`,`hi`,`dep`,`a`,`nb`,`SUC n`] CL_Model_mentNH_body) >>
      simp [CL_Semantics_liftM_def]) >>
  disj2_tac >> decide_tac
QED

(* Lean: ConLeche.Model.OutMent  Model_Inductives_NestPosAcc.lean:199 *)
Definition CL_Model_OutMent_def:
  (CL_Model_OutMent : num -> CL_Expr -> CL_Expr -> bool) (dep:num) (e:CL_Expr) (nff:CL_Expr) <=>
    !(q:num).
      q < dep ==>
      CL_Expr_nestOcc [] q (q + 1) nff ==>
      (?(l:num # CL_Expr). MEM l (CL_Expr_fvarLeaves e) /\ FST l = q)
End

(* Lean: ConLeche.Model.outMent_self  Model_Inductives_NestPosAcc.lean:203 *)
Theorem CL_Model_outMent_self:
  !(dep:num) (e:CL_Expr). CL_Model_OutMent dep e e
Proof
  metis_tac [CL_Model_OutMent_def, CL_Model_leaf_of_nestOcc]
QED

(* Lean: ConLeche.Model.OutMent.trans  Model_Inductives_NestPosAcc.lean:206 *)
Theorem CL_Model_OutMent_trans:
  !(dep:num) (e:CL_Expr) (w:CL_Expr) (nff:CL_Expr).
    CL_Model_OutMent dep w nff ==>
    (!(l:num # CL_Expr). MEM l (CL_Expr_fvarLeaves w) ==> MEM l (CL_Expr_fvarLeaves e)) ==>
    CL_Model_OutMent dep e nff
Proof
  simp [CL_Model_OutMent_def] >> metis_tac []
QED

(* Lean: ConLeche.Model.InvOn.mono  Model_Inductives_NestPosAcc.lean:213 *)
Theorem CL_Model_InvOn_mono:
  !(M:num -> bool) (M':num -> bool) (A:(num -> 'V) -> 'V).
    CL_Semantics_InvOn M A ==> (!(i:num). M i ==> M' i) ==> CL_Semantics_InvOn M' A
Proof
  simp [CL_Semantics_InvOn_def] >> metis_tac []
QED

(* Lean: ConLeche.Model.HoleQ  Model_Inductives_NestPosAcc.lean:219 *)
Definition CL_Model_HoleQ_def:
  (CL_Model_HoleQ : CL_NestCtx -> CL_NestHole list -> num -> num -> num -> bool) (ctx:CL_NestCtx)
    (prog:CL_NestHole list)
    (d:num)
    (i:num)
    (n:num) <=>
    (?(t:num).
       t < LENGTH ctx.names /\ ctx.nP + t < d /\ i = d - 1 - (ctx.nP + t) /\ n = CL_List_getD ctx.nIdxs t 0) \/
    (?(j:num) (hk:CL_NestHole).
       oEL j (REVERSE prog) = SOME hk /\
       CL_NestCtx_hiAt ctx 0 + j < d /\
       i = d - 1 - (CL_NestCtx_hiAt ctx 0 + j) /\
       n = hk.nIdx)
End

(* Lean: ConLeche.Model.shiftQ_holeQ  Model_Inductives_NestPosAcc.lean:230 *)
Theorem CL_Model_shiftQ_holeQ:
  !(ctx:CL_NestCtx) (prog:CL_NestHole list) (d:num).
    CL_NestCtx_hiAt ctx (LENGTH prog) <= d ==>
    (!(i:num) (n:num).
       CL_Semantics_shiftQ (CL_Model_HoleQ ctx prog d) i n <=> CL_Model_HoleQ ctx prog (d + 1) i n)
Proof
  rpt gen_tac >> simp [CL_NestCtx_hiAt_def] >> strip_tac >>
  `!t. t < LENGTH ctx.names ==> ctx.nP + t < d` by (rpt strip_tac >> decide_tac) >>
  `!j hk. oEL j (REVERSE prog) = SOME hk ==> ctx.nP + LENGTH ctx.names + j < d` by
    (simp [oEL_EQ_EL] >> rpt strip_tac >> decide_tac) >>
  rpt gen_tac >> Cases_on `i` >> simp [CL_Semantics_shiftQ_def, CL_Model_HoleQ_def, CL_NestCtx_hiAt_def]
  >- (rpt strip_tac >>
      first_x_assum (drule_then assume_tac) >> decide_tac) >>
  eq_tac >> strip_tac
  >| [disj1_tac >> qexists_tac `t`, disj2_tac >> qexistsl_tac [`j`,`hk`],
      disj1_tac >> qexists_tac `t`, disj2_tac >> qexistsl_tac [`j`,`hk`]] >>
  TRY (first_x_assum (drule_then assume_tac)) >> simp [] >> decide_tac
QED

(* Lean: ConLeche.Model.PtFreeOn.congrQ  Model_Inductives_NestPosAcc.lean:256 *)
Theorem CL_Model_PtFreeOn_congrQ:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(Q:num -> num -> bool) (Q':num -> num -> bool).
       (!(i:num) (n:num). Q i n <=> Q' i n) ==>
       (!(R:(num -> 'V) -> (num -> 'V) -> bool).
          CL_Semantics_PtFreeOn L Q R ==> CL_Semantics_PtFreeOn L Q' R))
Proof
  rpt strip_tac >> `Q = Q'` by simp [FUN_EQ_THM] >> fs []
QED

(* Lean: ConLeche.Model.AccOn.congrQ  Model_Inductives_NestPosAcc.lean:260 *)
Theorem CL_Model_AccOn_congrQ:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (Q:num -> num -> bool) (Q':num -> num -> bool).
       (!(i:num) (n:num). Q i n <=> Q' i n) ==>
       (!(R:(num -> 'V) -> (num -> 'V) -> bool) (A:(num -> 'V) -> 'V) (a:CL_Term_Term).
          CL_Semantics_AccOn L w Q R A a ==> CL_Semantics_AccOn L w Q' R A a))
Proof
  rpt strip_tac >> `Q = Q'` by simp [FUN_EQ_THM] >> fs []
QED

(* Lean: ConLeche.Model.HoleRelA  Model_Inductives_NestPosAcc.lean:267 *)
Definition CL_Model_HoleRelA_def:
  CL_Model_HoleRelA (L:'V CL_SetTheory_ops) (env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (phi:CL_Name -> num)
    (w:num)
    (ctx:CL_NestCtx)
    (prog:CL_NestHole list)
    (d:num)
    (Deltaa:CL_Term_Term list)
    (R:(num -> 'V) -> (num -> 'V) -> bool) <=>
    (!(rho:num -> 'V) (rho':num -> 'V).
       R rho rho' ==> CL_Semantics_Sat L Deltaa rho /\ CL_Semantics_Sat L Deltaa rho') /\
    CL_Semantics_FrameRel_AgreesOff R (CL_Model_holeP d ctx.nP (CL_NestCtx_hiAt ctx (LENGTH prog))) /\
    (!(i:num) (hk:CL_NestHole).
       oEL i (REVERSE prog) = SOME hk ==>
       (!(x:CL_Expr). MEM x hk.key.ds ==> CL_Expr_WScoped (CL_NestCtx_hiAt ctx (LENGTH prog)) x)) /\
    CL_Semantics_FrameRel_Symm R /\
    (w <> 0 ==> CL_Semantics_PtFreeOn L (CL_Model_HoleQ ctx prog d) R) /\
    (!(rho:num -> 'V) (rho0:num -> 'V). R rho rho0 ==> R rho rho)
End

(* Lean: ConLeche.Model.HoleRelA.restrict  Model_Inductives_NestPosAcc.lean:285 *)
Theorem CL_Model_HoleRelA_restrict:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(phi:CL_Name -> num) (w:num) (ctx:CL_NestCtx) (prog:CL_NestHole list) (d:num) (Deltaa:CL_Term_Term list) (R:(num -> 'V) -> (num -> 'V) -> bool).
          CL_Model_HoleRelA L env m phi w ctx prog d Deltaa R ==>
          (!(P:(num -> 'V) -> bool).
             CL_Model_HoleRelA L env m phi w ctx prog d Deltaa
               (\(rho:num -> 'V) (rho':num -> 'V). R rho rho' /\ P rho /\ P rho'))))
Proof
  simp [CL_Model_HoleRelA_def, CL_Semantics_FrameRel_AgreesOff_def,
        CL_Semantics_AgreeOff_def, CL_Semantics_FrameRel_Symm_def, CL_Semantics_PtFreeOn_def] >>
  metis_tac []
QED

(* Lean: ConLeche.Model.HoleRelA.underBoth  Model_Inductives_NestPosAcc.lean:298 *)
Theorem CL_Model_HoleRelA_underBoth:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(phi:CL_Name -> num) (w:num) (ctx:CL_NestCtx) (prog:CL_NestHole list) (d:num) (Deltaa:CL_Term_Term list) (R:(num -> 'V) -> (num -> 'V) -> bool).
          CL_Model_HoleRelA L env m phi w ctx prog d Deltaa R ==>
          CL_NestCtx_hiAt ctx (LENGTH prog) <= d ==>
          (!(ta:CL_Term_Term).
             CL_Model_HoleRelA L env m phi w ctx prog (d + 1) (ta :: Deltaa)
               (CL_Semantics_FrameRel_underBoth L R ta))))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  qpat_x_assum `CL_Model_HoleRelA _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [CL_Model_HoleRelA_def]) >>
  PURE_REWRITE_TAC [CL_Model_HoleRelA_def] >> rpt conj_tac
  >- (rw [CL_Semantics_FrameRel_underBoth_def] >> metis_tac [CL_Semantics_Sat_cons])
  >- (`CL_Semantics_FrameRel_AgreesOff (CL_Semantics_FrameRel_underBoth L R ta)
          (CL_Semantics_shiftP (CL_Model_holeP d ctx.nP (CL_NestCtx_hiAt ctx (LENGTH prog))))` by
        metis_tac [CL_Semantics_FrameRel_AgreesOff_underBoth] >>
      fs [CL_Semantics_FrameRel_AgreesOff_def, CL_Semantics_AgreeOff_def] >>
      metis_tac [CL_Model_holeP_succ])
  >- metis_tac []
  >- metis_tac [CL_Semantics_FrameRel_Symm_underBoth]
  >- (strip_tac >>
      `CL_Semantics_PtFreeOn L (CL_Semantics_shiftQ (CL_Model_HoleQ ctx prog d))
         (CL_Semantics_FrameRel_underBoth L R ta)` by
        metis_tac [CL_Semantics_PtFreeOn_underBoth] >>
      `CL_Semantics_shiftQ (CL_Model_HoleQ ctx prog d) = CL_Model_HoleQ ctx prog (d+1)` by
        simp [FUN_EQ_THM, CL_Model_shiftQ_holeQ] >>
      metis_tac [])
  >- (rw [CL_Semantics_FrameRel_underBoth_def] >> metis_tac [])
QED
