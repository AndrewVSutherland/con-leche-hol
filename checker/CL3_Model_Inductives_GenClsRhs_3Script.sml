Theory CL3_Model_Inductives_GenClsRhs_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_Semantics_Interp CLT_Semantics_Tower_TowerKit
  CLT_Semantics_WellDenoted CLT_SetTheory_Core CLT_SetTheory_Derive_TypeU CLT_Term_Syntax
  CLT_Verify_Denote_VClosed CLT3_Kernel_Inductives_RecCheck CLT3_Kernel_Inductives_BlockShape
  CLT3_Kernel_Inductives_ClassRead CLT3_Kernel_Env CLT_Kernel_Env CLT_Kernel_Expr CL_T3FEnvOk
  CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT3_Kernel_Inductives_Positivity
  CLT3_Kernel_Inductives_StructParts CL_Model_Rules_InferSoundKit_1 CLT_SetTheory_Derive_Pt CL_Semantics_Kit_1
  CLT_Kernel_CoreDefs CLT_Model_Env_Laws CLT_Kernel_Name CLT3_Kernel_Inductives_GenRec
  CLT_SetTheory_Derive_Univ CLT_SetTheory_Derive_Graphs CL_SetTheory_Derive_Univ_1 CLT3_Kernel_FEnv
  CL_Semantics_Interp_1 CLT_Kernel_Level CL_Semantics_WellDenoted_1 CLT_Model_Env_EnvModel CLT_Model_Currency
  CLT_Kernel_ExprOps CLT_Verify_Denote CL3_Model_Inductives_ClassGenStep_1 CL3_Model_Inductives_ClassRecKit_3
  CL3_Model_Inductives_ClassRecKit_5 CL3_Semantics_Tower_BlockRecTower_4 CL3_Semantics_Tower_TowerKit_3
  CL3_Semantics_Tower_TowerKit_10 CL3_Model_Inductives_BlockRecPreRun_10 CL3_Model_Inductives_BlockRecMem_2
  CL3_Model_Inductives_ClassGenMinor_1 CL3_Model_Inductives_GenClsFrame_3 CL3_Model_Inductives_GenClsFrame_4
  CL3_Model_Inductives_GenClsFrame_11 CL3_Semantics_Tower_SumTower_1 CL3_Model_Inductives_GenClsSem_2
  CL3_Model_Inductives_GenRecPreRun_1 CL3_Model_Inductives_GenRecPreRun_4 CL3_Model_Inductives_GenRecPreRun_6
  CL3_Model_Inductives_GenClsCall_4 CL3_Model_Inductives_StructFrameKit_8 CL3_Model_Inductives_GenRecPre_9
  CL3_Model_Inductives_BlockDeclRun_2 CL3_Model_Inductives_GenClsRhs_2 CL3_Semantics_Interp_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Specialise the interleaved quantifiers and side conditions of the run lemmas. *)
local
  val run = [‘FF’,‘env1’,‘envC’,‘pp’,‘nb’,‘pos’,‘block’,‘out’,‘R’]
  fun use_h th steps ttac (asms,w) =
    let
      val folds = List.mapPartial
        (fn a => SOME (SYM ((CONV_RULE (REWR_CONV markerTheory.Abbrev_def) (ASSUME a)))) handle HOL_ERR _ => NONE)
        asms
      fun fold th = REWRITE_RULE folds th
      val ctxt = free_varsl (w :: asms)
      fun one ([], th) =
            let val (p,_) = dest_imp (concl th)
                val hp = TAC_PROOF ((asms,p), FIRST [first_assum ACCEPT_TAC, simp [CL_Semantics_WellDenoted_bvar]])
            in MP th hp end
        | one (qs, th) =
            fold (foldl (fn (q,t) => ISPEC (Parse.parse_in_context ctxt q) t) th qs)
    in ttac (fold (foldl one th steps)) (asms,w) end
in
val ih_use = use_h
val ih_run = run
fun ih_bind th names = GENL
  (map (fn n => valOf (List.find (fn v => fst (dest_var v) = n) (free_vars (concl th)))) names) th
end

(* Lean: ConLeche.Model.genIhUnder  Model_Inductives_GenClsRhs.lean:326 *)
Theorem CL_Model_genIhUnder:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(FF:num) (env1:CL_Env) (envC:CL_Env) (pp:CL_BlockShape) (nb:bool) (pos:CL_NestState) (block:CL_ConstantInfo list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (R:CL_ConstantVal list # CL_ClassRead # CL_NestCtx # CL_Expr list # CL_ClassKey list # CL_TargetMajor list # CL_NestState # CL_TargetMajor list # CL_ClassCtor list list # CL_Expr list # CL_Expr list # CL_ConstantVal list).
    CL_GenRecRun CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out (FST R) (FST (SND R)) (FST (SND (SND R))) (FST (SND (SND (SND R)))) (FST (SND (SND (SND (SND R))))) (FST (SND (SND (SND (SND (SND R)))))) (FST (SND (SND (SND (SND (SND (SND R))))))) (FST (SND (SND (SND (SND (SND (SND (SND R)))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND R))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND R)))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) ==>
    CL_ClassGenScoped (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out R) ==>
    CL_RecStageG CL_CheckMode_verified FF envC pp (CL_tgtRs out) ==>
    (!(mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       (!(j:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
          oEL j (CL_tgtRs out) = SOME r ==>
          (!(i:num) (ctor:CL_ConstantVal # num).
             oEL i (SND (SND (SND r))) = SOME ctor ==>
             (?(iT:CL_Name). CL_Env_findQ envC (FST ctor).name = SOME (CL_ConstantInfo_ctorInfo (FST ctor) (CL_tgtMajorsOf out j).nPc (SND ctor) iT)))) ==>
       (!(psi:CL_Name -> num) (rho:num -> 'V) (rs:'V list).
          LENGTH rs = LENGTH (CL_tgtRs out) ==>
          (!(c:num). c < LENGTH (CL_tgtRs out) ==>
             L.Mem (CL_List_getD rs c (CL_SetTheory_pt L)) (CL_Semantics_interp L rho (CL_Model_blockRecTyAV (FST mpC) envC (CL_tgtRs out) psi c))) ==>
          (!(c:num) (j:num).
          c < LENGTH (CL_tgtRs out) ==>
          j < CL_Model_blockRecNCt (CL_tgtRs out) c ==>
          (!(ys:'V list).
             CL_Semantics_SpineFit L rho ((CL_Model_blockRulePdomsAV (FST mpC) envC pp (CL_tgtRs out) psi c) ++ (CL_Model_tgtFdomsAV pp out (FST mpC) envC psi c j)) ys ==>
             (!(q:num # (CL_Term_Term list # (CL_Term_Term list # CL_Term_Term))). MEM q (CL_Model_genIhdAV (FST mpC) envC (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out R) (FST (SND R)) psi c j) ==>
                CL_Semantics_UnderTowerOk L (CL_Semantics_consList ys (CL_Semantics_consList rs rho)) (CL_Term_Term_mkAppN (CL_Term_Term_bvar (LENGTH (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out R).pre + (CL_Model_genCtorAt (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out R) (FST (SND R)) c j).nF + LENGTH (FST (SND q)) + (LENGTH (CL_tgtRs out) - 1 - FST q))) (CL_Semantics_prefVarsAV (LENGTH (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out R).pre) ((CL_Model_genCtorAt (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out R) (FST (SND R)) c j).nF + LENGTH (FST (SND q))) ++ (FST (SND (SND q)) ++ [SND (SND (SND q))]))) (CL_Term_Term_mkAppN (CL_Term_Term_bvar (LENGTH (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out R).pre + (CL_Model_genCtorAt (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out R) (FST (SND R)) c j).nF + LENGTH (FST (SND q)) - 1 - CL_Model_classMotPos (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out R) (CL_Model_genClsOf (FST (SND R)) (FST q)))) (FST (SND (SND q)) ++ [SND (SND (SND q))])) (FST (SND q))))))))
Proof
  rpt strip_tac >>
  ih_use CL_Model_genPdoms_read [[‘L’],[],ih_run,[],[],[],[‘mpC’],[],[‘psi’,‘c’],[]] strip_assume_tac >>
  ih_use CL_Model_genRun_nF [ih_run,[],[],[‘FST mpC’,‘psi’,‘c’],[],[‘j’],[]] assume_tac >>
  ih_use CL_Model_genRun_below [[‘L’],[],ih_run,[],[],[],[‘mpC’],[],[‘psi’,‘c’],[],[‘j’],[],[‘q’],[]] assume_tac >>
  ih_use CL_Model_genRun_fdomsBelow [[‘L’],[],ih_run,[],[],[],[‘mpC’],[],[‘psi’,‘c’],[],[‘j’],[]] assume_tac >>
  (* The proved callee-bound lemma repeats its run premise. *)
  ih_use CL_Model_genRun_cal [ih_run,[],[],[‘FST mpC’,‘envC’,‘psi’,‘c’],[],[‘j’],[],[‘q’],[]] assume_tac >>
  ‘?l. oEL l (CL_Model_genIhdAV (FST mpC) envC
         (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out R)
         (FST (SND R)) psi c j) = SOME q’ by metis_tac [MEM_EL, oEL_EQ_EL] >>
  ih_use CL_Model_genIhFrame [[‘L’],[],ih_run,[],[],[],[‘mpC’],[],[],[‘psi’,‘c’,‘j’],[],[],[‘l’,‘q’],[]] strip_assume_tac >>
  qabbrev_tac ‘gg = CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out R’ >>
  qabbrev_tac ‘pds = CL_Model_blockRulePdomsAV (FST mpC) envC pp (CL_tgtRs out) psi c’ >>
  qabbrev_tac ‘fds = CL_Model_tgtFdomsAV pp out (FST mpC) envC psi c j’ >>
  qabbrev_tac ‘ids = FST (SND q)’ >>
  qabbrev_tac ‘av = FST (SND (SND q))’ >>
  qabbrev_tac ‘arg = SND (SND (SND q))’ >>
  qabbrev_tac ‘nf0 = (CL_Model_genCtorAt gg (FST (SND R)) c j).nF’ >>
  qabbrev_tac ‘sigR = CL_Semantics_consList rs rho’ >>
  ‘?xs fs. ys = xs ++ fs /\ CL_Semantics_SpineFit L rho pds xs /\
        CL_Semantics_SpineFit L (CL_Semantics_consList xs rho) fds fs’ by
    (ih_use CL_Semantics_spineFit_append_inv [[‘L’],[],[‘pds’,‘fds’,‘rho’,‘ys’],[]] ACCEPT_TAC) >>
  qpat_x_assum ‘ys = _’ SUBST_ALL_TAC >>
  ih_use CL_Semantics_SpineFit_length_eq [[‘L’],[],[‘pds’,‘rho’,‘xs’],[]] assume_tac >>
  ih_use CL_Semantics_SpineFit_length_eq [[‘L’],[],[‘fds’,‘CL_Semantics_consList xs rho’,‘fs’],[]] assume_tac >>
  ‘CL_Semantics_DomsBelow 0 pds’ by
    (irule CL_Model_domsBelow_of_getD >> simp [] >> rpt strip_tac >>
     ih_use CL_Model_blockRulePdomsAV_bounded
       [[‘L’],[],[‘envC’,‘pp’,‘CL_tgtRs out’,‘FF’,‘mpC’],[],[],[‘c’,‘EL c (CL_tgtRs out)’]]
       (fn th => mp_tac th >> simp [oEL_THM] >> disch_then (qspecl_then [‘psi’,‘q'’] mp_tac) >> simp [])) >>
  ‘CL_Semantics_DomsBelow 0 (pds ++ fds)’ by
    (ih_use CL_Semantics_domsBelow_append [[‘pds’,‘fds’,‘0’],[]]
      (fn th => match_mp_tac (REWRITE_RULE [ADD_CLAUSES] th) >> first_assum ACCEPT_TAC)) >>
  ‘CL_Semantics_SpineFit L sigR (pds ++ fds) (xs ++ fs)’ by
    (ih_use CL_Model_spineFit_congr_domsBelow [[‘L’],[],[‘pds ++ fds’,‘0’,‘rho’,‘sigR’,‘xs ++ fs’],[],[],[]] ACCEPT_TAC) >>
  (* Each domain is graded in the frame with the recursors inserted. *)
  ih_use CL_Model_underTowerOk_of_spines [[‘L’],[]] (match_mp_tac o REWRITE_RULE [AND_IMP_INTRO]) >> conj_tac
  >- (gen_tac >> disch_tac >> gen_tac >> disch_tac >>
      ‘CL_Semantics_SpineFit L sigR (TAKE (LENGTH (pds ++ fds) + k) ((pds ++ fds) ++ ids)) ((xs ++ fs) ++ zs)’ by
        (ONCE_REWRITE_TAC [TAKE_APPEND] >> simp [TAKE_LENGTH_TOO_LONG] >> irule CL_Semantics_SpineFit_append >> simp []) >>
      qpat_x_assum ‘CL_Model_GradedFrame _ _ _ _ _ _ _’
        (strip_assume_tac o REWRITE_RULE [CL_Model_GradedFrame_def]) >>
      qpat_x_assum ‘!l. l < _ ==> _’ (qspecl_then [‘LENGTH (pds ++ fds) + k’] mp_tac) >>
      impl_tac >- (fs [LENGTH_APPEND] >> intLib.ARITH_TAC) >>
      disch_then (qspecl_then [‘sigR’,‘(xs ++ fs) ++ zs’] mp_tac) >>
      simp [CL_Model_WellDenotedTy_def, CL_Semantics_consList_append,
            CL_Model_list_getD_append_right]) >>
  (* Compare the two frames on the variables read by the call. *)
  gen_tac >> disch_tac >>
  ih_use CL_Semantics_SpineFit_length_eq [[‘L’],[],[‘ids’,‘CL_Semantics_consList (xs ++ fs) sigR’,‘zs’],[]] assume_tac >>
  ‘!i. i < LENGTH (xs ++ fs) ==>
       CL_Semantics_consList (xs ++ fs) sigR i = CL_Semantics_consList (xs ++ fs) rho i’ by
    (ih_use CL_Model_consList_congr_below [[‘xs ++ fs’,‘sigR’,‘rho’,‘0’]]
       (fn th => mp_tac th >> simp [])) >>
  ‘CL_Semantics_SpineFit L (CL_Semantics_consList (xs ++ fs) rho) ids zs’ by
    (‘CL_Semantics_DomsBelow (LENGTH (xs ++ fs)) ids’ by
       (qpat_x_assum ‘CL_Model_IhDatumBelow _ _’ mp_tac >> simp [CL_Model_IhDatumBelow_def]) >>
     ih_use CL_Model_spineFit_congr_domsBelow [[‘L’],[],[‘ids’,‘LENGTH (xs ++ fs)’,
         ‘CL_Semantics_consList (xs ++ fs) sigR’,‘CL_Semantics_consList (xs ++ fs) rho’,‘zs’],[],[],[]] ACCEPT_TAC) >>
  ih_use CL_Model_genCallTy [[‘L’],[],ih_run,[],[],[],[‘mpC’],[],[],[‘psi’,‘rho’,‘c’],[],[‘j’],[],
          [‘xs’,‘fs’],[],[],[‘q’],[],[‘zs’],[]] strip_assume_tac >>
  qabbrev_tac ‘kk = FST q’ >>
  qabbrev_tac ‘D = LENGTH gg.pre + nf0’ >>
  ‘LENGTH (xs ++ fs) = D’ by (qunabbrev_tac ‘D’ >> fs [LENGTH_APPEND] >> intLib.ARITH_TAC) >>
  qabbrev_tac ‘rr = CL_Semantics_consList zs (CL_Semantics_consList (xs ++ fs) sigR)’ >>
  qabbrev_tac ‘rr0 = CL_Semantics_consList zs (CL_Semantics_consList (xs ++ fs) rho)’ >>
  ‘!i. i < D + LENGTH ids ==> rr i = rr0 i’ by
    (ih_use CL_Model_consList_congr_below [[‘zs’,‘CL_Semantics_consList (xs ++ fs) sigR’,
         ‘CL_Semantics_consList (xs ++ fs) rho’,‘LENGTH (xs ++ fs)’],[]]
       (fn th => mp_tac th >> simp [])) >>
  ‘LENGTH pds + LENGTH fds = D’ by (qunabbrev_tac ‘D’ >> simp []) >>
  ‘!e. MEM e (av ++ [arg]) ==> CL_Term_Term_bvarsBelow (D + LENGTH ids) e’ by
    (qpat_x_assum ‘CL_Model_IhDatumBelow _ _’
       (fn th => ih_use (CONJUNCT2 (REWRITE_RULE [CL_Model_IhDatumBelow_def] th)) [] mp_tac) >>
     qpat_x_assum ‘LENGTH pds + LENGTH fds = D’ (fn th => REWRITE_TAC [th])) >>
  ‘MAP (CL_Semantics_interp L rr) (av ++ [arg]) = MAP (CL_Semantics_interp L rr0) (av ++ [arg])’ by
    (match_mp_tac listTheory.MAP_CONG >> conj_tac >- REFL_TAC >>
     qx_gen_tac ‘ee’ >> disch_tac >>
     ih_use CL_Semantics_interp_congr_below
       [[‘L’,‘ee’,‘D + LENGTH ids’,‘rr’,‘rr0’],[],[],[]] ACCEPT_TAC) >>
  ‘oEL kk (CL_tgtRs out) = SOME (EL kk (CL_tgtRs out))’ by simp [oEL_THM] >>
  ih_use CL_Model_recStage_tyPis [[‘L’],[],[‘envC’,‘mpC’],[],[‘pp’,‘CL_tgtRs out’,‘FF’],[],
         [‘kk’,‘EL kk (CL_tgtRs out)’],[],[‘psi’]] strip_assume_tac >>
  qabbrev_tac ‘delta = LENGTH (CL_tgtRs out) - 1 - kk’ >>
  qabbrev_tac ‘ix = LENGTH gg.pre + (nf0 + LENGTH ids + delta)’ >>
  ‘ix = delta + LENGTH (xs ++ fs) + LENGTH zs’ by
    (qunabbrev_tac ‘ix’ >> qunabbrev_tac ‘D’ >> intLib.ARITH_TAC) >>
  ‘CL_Semantics_interp L rr (CL_Term_Term_bvar ix) = CL_List_getD rs kk (CL_SetTheory_pt L)’ by
    (ih_use CL_Semantics_interp_bvar [[‘L’,‘rr’,‘ix’],[]]
       (fn th => PURE_REWRITE_TAC [th]) >>
     qunabbrev_tac ‘rr’ >> qunabbrev_tac ‘sigR’ >>
     qpat_x_assum ‘ix = _’ (fn th => PURE_REWRITE_TAC [th]) >>
     PURE_REWRITE_TAC [CL_Semantics_consList_apply_add] >>
     ‘delta < LENGTH rs /\ LENGTH rs - 1 - delta = kk’ by (qunabbrev_tac ‘delta’ >> intLib.ARITH_TAC) >>
     ih_use CL_Semantics_consList_getD_of_lt [[‘L’],[],[‘rs’,‘rho’,‘delta’],[]]
        (fn th => PURE_REWRITE_TAC [th]) >>
     qpat_x_assum ‘LENGTH rs - 1 - delta = kk’ (fn th => PURE_REWRITE_TAC [th]) >> REFL_TAC) >>
  ‘LENGTH xs = LENGTH gg.pre’ by
    (qpat_x_assum ‘LENGTH xs = LENGTH pds’ (fn th => PURE_REWRITE_TAC [th]) >> first_assum ACCEPT_TAC) >>
  ‘LENGTH fs = nf0’ by
    (qpat_x_assum ‘LENGTH fs = LENGTH fds’ (fn th => PURE_REWRITE_TAC [th]) >>
     first_assum (ACCEPT_TAC o SYM)) >>
  qabbrev_tac ‘pv = CL_Semantics_prefVarsAV (LENGTH gg.pre) (nf0 + LENGTH ids)’ >>
  ‘MAP (CL_Semantics_interp L rr) pv = xs’ by
    (ih_use CL_Semantics_interp_prefVarsAV [[‘L’],[],[‘LENGTH gg.pre’,‘xs’,‘fs ++ zs’,‘sigR’],[]]
        (fn th => mp_tac th >> qunabbrev_tac ‘rr’ >> qunabbrev_tac ‘pv’ >>
                  PURE_REWRITE_TAC [LENGTH_APPEND, APPEND_ASSOC, CL_Semantics_consList_append]) >>
     qpat_x_assum ‘LENGTH fs = nf0’ (fn th => PURE_REWRITE_TAC [th]) >>
     qpat_x_assum ‘LENGTH zs = LENGTH ids’ (fn th => REWRITE_TAC [th])) >>
  qabbrev_tac ‘args = pv ++ (av ++ [arg])’ >>
  qabbrev_tac ‘ats = xs ++ (MAP (CL_Semantics_interp L rr0) av ++ [CL_Semantics_interp L rr0 arg])’ >>
  ‘MAP (CL_Semantics_interp L rr) args = ats’ by
    (qunabbrev_tac ‘args’ >> qunabbrev_tac ‘ats’ >> ONCE_REWRITE_TAC [MAP_APPEND] >> simp [MAP_APPEND]) >>
  ‘CL_Semantics_SpineFit L sigR ((pds ++ fds) ++ ids) ((xs ++ fs) ++ zs)’ by
    (irule CL_Semantics_SpineFit_append >> simp []) >>
  ‘!e. MEM e args ==> CL_Semantics_WellDenoted L rr e’ by
    (qunabbrev_tac ‘args’ >> qx_gen_tac ‘ee’ >> ONCE_REWRITE_TAC [MEM_APPEND] >> strip_tac
     >- (qunabbrev_tac ‘pv’ >> fs [CL_Semantics_prefVarsAV_def, MEM_MAP, CL_Semantics_WellDenoted_bvar])
     >> qpat_x_assum ‘!e. MEM e (av ++ [arg]) ==> !ss ys. _’
          (fn th => ih_use th [[‘ee’],[],[‘sigR’,‘(xs ++ fs) ++ zs’],[]] mp_tac) >>
     qunabbrev_tac ‘rr’ >> REWRITE_TAC [CL_Semantics_consList_append]) >>
  qabbrev_tac ‘Ta = CL_Model_blockRecTyAV (FST mpC) envC (CL_tgtRs out) psi kk’ >>
  qabbrev_tac ‘Bc = CL_Model_blockRecConclAV (FST mpC) envC pp (CL_tgtRs out) psi kk’ >>
  ‘CL_Model_TeleFit L rho Ta (MAP (CL_Semantics_interp L rr) args)
      (CL_Semantics_interp L (CL_Semantics_consList ats rho) Bc)’ by
     (qpat_x_assum ‘MAP (CL_Semantics_interp L rr) args = ats’ (fn th => PURE_REWRITE_TAC [th]) >>
      qpat_x_assum ‘Ta = CL_Semantics_mkPisAV _ Bc’ (fn th => PURE_REWRITE_TAC [th]) >>
      irule CL_Model_teleFit_mkPisAV_of_spineFit >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  ‘L.Mem (CL_Semantics_interp L rr (CL_Term_Term_bvar ix)) (CL_Semantics_interp L rho Ta)’ by
    (qpat_x_assum ‘CL_Semantics_interp L rr (CL_Term_Term_bvar ix) = _’ (fn th => PURE_REWRITE_TAC [th]) >>
     qpat_x_assum ‘!c. c < LENGTH (CL_tgtRs out) ==> L.Mem _ _’
       (fn th => ih_use th [[‘kk’],[]] ACCEPT_TAC)) >>
  ih_use (ih_bind CL_Model_Rules_wellDenoted_mkAppN_of_fit ["L","sigma","Ta","rho","f","vs","rest"])
    [[‘L’,‘rho’,‘Ta’,‘rr’,‘CL_Term_Term_bvar ix’,‘args’,
       ‘CL_Semantics_interp L (CL_Semantics_consList ats rho) Bc’],[],[],[],[],[],[]] strip_assume_tac >>
  (* Identify the codomain of the call with the motive application. *)
  ih_use CL_Model_genRun_binders [[‘L’],[],ih_run,[],[],[],[‘mpC’],[],[‘psi’,‘kk’],[]] strip_assume_tac >>
  ‘LENGTH av = (CL_Model_tgtMajor out kk).nIdx’ by metis_tac [] >>
  qabbrev_tac ‘mp = CL_Model_classMotPos gg (CL_Model_genClsOf (FST (SND R)) kk)’ >>
  ‘mp < LENGTH xs’ by
    (qunabbrev_tac ‘mp’ >> PURE_REWRITE_TAC [CL_Model_classMotPos_def] >>
     qpat_x_assum ‘CL_Model_genClsOf _ kk = t’ (fn th => PURE_REWRITE_TAC [th]) >>
     qpat_x_assum ‘CL_ClassRead_motiveSlot _ t = SOME st’ (fn th => PURE_REWRITE_TAC [th]) >>
     qpat_x_assum ‘LENGTH xs = LENGTH gg.pre’ (fn th => PURE_REWRITE_TAC [th]) >>
     SIMP_TAC bool_ss [CL_Option_getD_def, optionTheory.option_case_def] >> first_assum ACCEPT_TAC) >>
  ‘LENGTH (MAP (CL_Semantics_interp L rr0) av) = (CL_Model_tgtMajor out kk).nIdx’ by
    (PURE_REWRITE_TAC [LENGTH_MAP] >> first_assum ACCEPT_TAC) >>
  ih_use CL_Model_genRun_conclMot [[‘L’],[],ih_run,[],[],[],[‘mpC’],[],[‘psi’,‘rho’,‘kk’],[],
         [‘xs’,‘MAP (CL_Semantics_interp L rr0) av’,‘CL_Semantics_interp L rr0 arg’],[],[]] assume_tac >>
  ‘D + LENGTH ids - 1 - mp = LENGTH (fs ++ zs) + LENGTH xs - 1 - mp’ by
    (qunabbrev_tac ‘D’ >> REWRITE_TAC [LENGTH_APPEND] >> intLib.ARITH_TAC) >>
  ‘CL_Semantics_interp L rr (CL_Term_Term_bvar (D + LENGTH ids - 1 - mp)) =
     CL_List_getD xs mp (CL_SetTheory_pt L)’ by
    (ih_use CL_Semantics_interp_bvar [[‘L’,‘rr’,‘D + LENGTH ids - 1 - mp’],[]]
       (fn th => PURE_REWRITE_TAC [th]) >>
     qpat_x_assum ‘D + LENGTH ids - 1 - mp = _’ (fn th => PURE_REWRITE_TAC [th]) >>
     ih_use CL_Model_consList_prefix_getD [[‘L’],[],[‘xs’,‘fs ++ zs’,‘sigR’,‘mp’],[]]
       (fn th => mp_tac th >> qunabbrev_tac ‘rr’ >>
          REWRITE_TAC [APPEND_ASSOC, CL_Semantics_consList_append])) >>
  ‘CL_Semantics_interp L rr (CL_Term_Term_mkAppN (CL_Term_Term_bvar (D + LENGTH ids - 1 - mp)) (av ++ [arg])) =
    CL_Semantics_interp L (CL_Semantics_consList ats rho) Bc’ by
    (ih_use CL_Semantics_interp_mkAppN_foldl [[‘L’],[],[‘rr’,‘CL_Term_Term_bvar (D + LENGTH ids - 1 - mp)’,‘av ++ [arg]’]]
       (fn th => PURE_REWRITE_TAC [th]) >>
     qpat_x_assum ‘CL_Semantics_interp L rr (CL_Term_Term_bvar (D + LENGTH ids - 1 - mp)) = _’
       (fn th => PURE_REWRITE_TAC [th]) >>
     qpat_x_assum ‘MAP (CL_Semantics_interp L rr) (av ++ [arg]) = _’ (fn th => PURE_REWRITE_TAC [th]) >>
     qpat_x_assum ‘CL_Semantics_interp L (CL_Semantics_consList ats rho) Bc = FOLDL _ _ _’
       (fn th => REWRITE_TAC [th, MAP_APPEND, MAP])) >>
  ih_use CL_Model_genRec_conclTy [[‘L’],[],[‘FF’,‘envC’,‘pp’,‘out’,‘mpC’],[],[],[‘psi’,‘rho’,‘kk’],[],[‘ats’],[]] assume_tac >>
  ih_use (ih_bind CL_SetTheory_IsTy_of_mem_univ ["L","TT","n"])
     [[‘L’,‘CL_Semantics_interp L (CL_Semantics_consList ats rho) Bc’,
        ‘CL_Level_eval psi (CL_structElimLevel pp.elim pp.large)’],[],[]] assume_tac >>
  ‘D + LENGTH ids + delta = ix’ by
     (qunabbrev_tac ‘D’ >> qunabbrev_tac ‘ix’ >> intLib.ARITH_TAC) >>
  qpat_x_assum ‘D + LENGTH ids + delta = ix’ (fn th => PURE_REWRITE_TAC [th]) >>
  qpat_x_assum ‘CL_Semantics_interp L rr (CL_Term_Term_mkAppN (CL_Term_Term_bvar (D + LENGTH ids - 1 - mp)) (av ++ [arg])) = _’
     (fn th => PURE_REWRITE_TAC [th]) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED
