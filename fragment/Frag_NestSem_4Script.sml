Theory Frag_NestSem_4
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Lib_1 Frag_Lib_2 Frag_Lib_3
  Frag_Lib_4 Frag_Lib_5 Frag_Syntax_1 Frag_Syntax_2 Frag_Interp_1 Frag_Interp_2 Frag_Univ_1 Frag_Univ_2
  Frag_IndLib_1 Frag_LfpSet_1 Frag_Spec_1 Frag_WellDenoted_1 Frag_Access_1 Frag_Access_2 Frag_Env_1
  Frag_Hygiene_1 Frag_Hygiene_2 Frag_Hygiene_3 Frag_EnvModel_1 Frag_ScopeOfInfer_1 Frag_Tele_1 Frag_Tele_2
  Frag_Tele_3 Frag_Decl_1 Frag_Ctx_1 Frag_Ctx_2 Frag_Ctx_3 Frag_IndCommon_1 Frag_IndCommon_2 Frag_IndCommon_3
  Frag_IndSem_1 Frag_IndSem_2 Frag_IndSem_3 Frag_IndSem_4 Frag_IndSem_5 Frag_IndSem_6 Frag_IndSem_7
  Frag_IndSem_8 Frag_NestSem_1 Frag_NestSem_2 Frag_NestSem_3

Libs Omega

Theorem nestacc_sep_mem[local]:
  IndLib L ==> (L.Mem z (L.sep A P) <=> L.Mem z A /\ P z)
Proof
  simp[IndLib_def, UnivLib_def, SetLib_def] >> metis_tac[]
QED

Theorem nestacc_idx_nat[local]:
  IndLib L ==> UnivLib_idx L (L.nat k) = k
Proof
  strip_tac >> `UnivLib L` by fs[IndLib_def] >> simp[UnivLib_idx_nat]
QED

Theorem nestacc_repl_self[local]:
  !fields fs. LENGTH fs = LENGTH fields /\
    (!k f. k < LENGTH fields ==> oEL (LENGTH fields - 1 - k) fields = SOME f ==>
      (if NestInfo_isMember N k f then L.Mem (IndSpec_fieldVal L fs k) X
       else if Field_isRec f then L.Mem (IndSpec_fieldVal L fs k) (WW []) else T)) ==>
    IndSpec_Repl L N X WW fields fs fs
Proof
  Induct >> Cases_on `fs` >> simp[IndSpec_Repl_def] >> rpt strip_tac
  >- (first_x_assum irule >> simp[] >> rpt strip_tac >>
      qpat_x_assum `!k f. _` (qspecl_then [`k`, `f`] mp_tac) >>
      `LENGTH fields - k <> 0 /\ k < SUC (LENGTH fields) /\
         LENGTH fields - k - 1 = LENGTH fields - (k + 1)` by Omega.OMEGA_TAC >>
      simp[oEL_def, IndSpec_fieldVal_def, List_getD_def])
  >- (qpat_x_assum `!k f. _` (qspecl_then [`LENGTH fields`, `h'`] mp_tac) >>
      simp[oEL_def, IndSpec_fieldVal_def, List_getD_def, Option_getD_def, GSYM ADD1])
QED

Theorem nestacc_fit_support[local]:
  IndLib L ==> IndSpec_NestFacts L SS M ls N ==>
  IndSpec_FitsFields L (NestInfo_KS N) M (IndSpec_lsK SS ls N) WW
     (IndSpec_psK L SS M ls N ps X) fields fs ==>
  k < LENGTH fields ==> oEL (LENGTH fields - 1 - k) fields = SOME f ==>
  NestInfo_FieldPos N fields (LENGTH fields - 1 - k) f ==>
  NestInfo_isMember N k f \/ Field_isRec f ==>
  (if NestInfo_isMember N k f then L.Mem (IndSpec_fieldVal L fs k) X
   else L.Mem (IndSpec_fieldVal L fs k) (WW []))
Proof
  rpt disch_tac >>
  `LENGTH fs = LENGTH fields` by metis_tac[IndSpec_FitsFields_length] >>
  `LENGTH (IndSpec_earlier fs k) = k` by
    (simp[IndSpec_earlier_def, LENGTH_DROP] >> Omega.OMEGA_TAC) >>
  `LENGTH fields - 1 - (LENGTH fields - 1 - k) = k` by Omega.OMEGA_TAC >>
  drule_then (drule_then (qspecl_then [`k`,`f`] mp_tac)) IndSpec_FitsFields_get >>
  simp[] >> Cases_on `f` >>
  gvs[NestInfo_FieldPos_def, Field_isRec_def, IndSpec_fieldSet_def]
  >- (`SetLib L` by fs[IndLib_def, UnivLib_def] >>
      drule_then (drule_then (qspecl_then [`IndSpec_psi (NestInfo_KS N) (IndSpec_lsK SS ls N)`, `ps`, `X`, `IndSpec_earlier fs k`, `k`] mp_tac)) IndSpec_interp_memberVar >>
      simp[interp_bvar])
  >- metis_tac[NestInfo_isMember_eq_false_of_usesVar]
  >- simp[NestInfo_isMember_def, piCtx_def, IndSpec_reflBody_def, IndSpec_idxVals_def]
QED

(* Lean: Fragment.IndSpec.jointOp_acc  NestSem.lean:555 *)
Theorem IndSpec_jointOp_acc:
  IndLib L ==> IndSpec_NestFacts L SS M ls N ==>
  !ps. AccFam L (IndSpec_u0 SS ls) (IndSpec_jointOp L SS M ls N ps) (IndSpec_natsBelow L (NestInfo_maxFields N))
Proof
  rpt disch_tac >>
  simp[AccFam_def, IndSpec_jointOp_def, IndSpec_mem_famOp, IndSpec_Inst_def] >>
  rpt strip_tac >>
  `MEM c N.K.ctors` by
    (qpat_x_assum `oEL _ _ = SOME c` mp_tac >>
     simp[NestInfo_KS_def, IndBase_spec_def, oEL_EQ_EL, MEM_EL] >> metis_tac[]) >>
  `(!i f. oEL i c.fields = SOME f ==> NestInfo_FieldPos N c.fields i f) /\
     IndSpec_ListNoRecDep c.fields` by metis_tac[IndSpec_fieldPos_of] >>
  `LENGTH fs = LENGTH c.fields` by metis_tac[IndSpec_FitsFields_length] >>
  `!rho. IndSpec_idxVals L (NestInfo_KS N) M (IndSpec_lsK SS ls N) rho c.idx = []` by
    metis_tac[IndSpec_KS_idxVals] >>
  qexistsl_tac [
    `L.sep (IndSpec_natsBelow L (LENGTH c.fields)) (\b.
      ?f. oEL (LENGTH c.fields - 1 - UnivLib_idx L b) c.fields = SOME f /\
          (NestInfo_isMember N (UnivLib_idx L b) f \/ Field_isRec f))`,
    `\b. (if NestInfo_isMember N (UnivLib_idx L b)
          (List_getD c.fields (LENGTH c.fields - 1 - UnivLib_idx L b) Field_container)
         then INL () else INR [], IndSpec_fieldVal L fs (UnivLib_idx L b))`] >>
  rpt conj_tac
  >- (simp[SetLib_Sub_def, nestacc_sep_mem, IndSpec_mem_natsBelow] >>
      rpt strip_tac >> qexists_tac `k` >> simp[] >>
      `LENGTH c.fields <= NestInfo_maxFields N` by metis_tac[NestInfo_length_le_maxFields] >>
      Omega.OMEGA_TAC)
  >- (simp[nestacc_sep_mem, IndSpec_mem_natsBelow] >> rpt strip_tac >>
      gvs[nestacc_idx_nat, List_getD_def, Option_getD_def] >>
      simp[InFam_def, COND_RAND, COND_RATOR] >>
      drule_then (drule_then (drule_then mp_tac)) nestacc_fit_support >> simp[] >>
      disch_then (qspecl_then [`k`, `f`] mp_tac) >> fs[])
  >- (rpt strip_tac >> qexistsl_tac [`j'`, `c`, `fs`] >> simp[] >>
      irule IndSpec_FitsFields_psK_repl >>
      simp[] >> qexistsl_tac [`\iss. WW (INR iss)`, `WW (INL ())`, `fs`] >> simp[] >>
      irule nestacc_repl_self >> simp[] >> rpt strip_tac >>
      Cases_on `NestInfo_isMember N k f` >> Cases_on `Field_isRec f` >> simp[] >>
      qpat_x_assum `!a. L.Mem a (L.sep _ _) ==> _`
        (qspec_then `L.nat k` mp_tac) >>
      simp[nestacc_sep_mem, IndSpec_mem_natsBelow, nestacc_idx_nat, List_getD_def,
           Option_getD_def, InFam_def] >> metis_tac[])
QED
