Theory Frag_NestSem_3
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Lib_1 Frag_Lib_2 Frag_Lib_3
  Frag_Lib_4 Frag_Lib_5 Frag_Syntax_1 Frag_Syntax_2 Frag_Interp_1 Frag_Interp_2 Frag_Univ_1 Frag_Univ_2
  Frag_IndLib_1 Frag_LfpSet_1 Frag_Spec_1 Frag_WellDenoted_1 Frag_Access_1 Frag_Access_2 Frag_Env_1
  Frag_Hygiene_1 Frag_Hygiene_2 Frag_Hygiene_3 Frag_EnvModel_1 Frag_ScopeOfInfer_1 Frag_Tele_1 Frag_Tele_2
  Frag_Tele_3 Frag_Decl_1 Frag_Ctx_1 Frag_Ctx_2 Frag_Ctx_3 Frag_IndCommon_1 Frag_IndCommon_2 Frag_IndCommon_3
  Frag_IndSem_1 Frag_IndSem_2 Frag_IndSem_3 Frag_IndSem_4 Frag_IndSem_5 Frag_IndSem_6 Frag_IndSem_7
  Frag_IndSem_8 Frag_NestSem_1 Frag_NestSem_2

(* Lean: Fragment.IndSpec.NestFacts.domsBoundedK  NestSem.lean:479 *)
Theorem IndSpec_NestFacts_domsBoundedK:
  IndLib L ==> IndSpec_NestFacts L SS M ls N ==>
  !ps. FitsVals L M (IndSpec_psi SS ls) (base L) SS.toIndBase.params ps ==> !X. L.Mem X (L.univv (IndSpec_u0 SS ls)) ==>
  IndSpec_DomsBounded L (NestInfo_KS N) M (IndSpec_lsK SS ls N) (IndSpec_psK L SS M ls N ps X)
Proof
  rpt strip_tac >>
  `IndSpec_DomsBounded L (NestInfo_KS N) M (IndSpec_lsK SS ls N)
     (IndSpec_psK L SS M ls N ps (IndSpec_oneSet L SS ls))`
    by (imp_res_tac IndSpec_oneSet_mem_typeU >> fs[IndSpec_NestFacts_def]) >>
  `IndSpec_NoRecDep (NestInfo_KS N) /\
   IndSpec_u0 (NestInfo_KS N) (IndSpec_lsK SS ls N) = IndSpec_u0 SS ls`
    by fs[IndSpec_NestFacts_def] >>
  qpat_x_assum `IndSpec_DomsBounded _ _ _ _ _`
    (ASSUME_TAC o REWRITE_RULE [IndSpec_DomsBounded_def]) >>
  rw[IndSpec_DomsBounded_def] >>
  `MEM c N.K.ctors` by fs[NestInfo_KS_def, IndBase_spec_def] >>
  `!i f. oEL i c.fields = SOME f ==> NestInfo_FieldPos N c.fields i f`
    by metis_tac[IndSpec_fieldPos_of] >>
  `!i f. oEL i (DROP (LENGTH c.fields - k) c.fields) = SOME f ==>
         NestInfo_FieldPos N (DROP (LENGTH c.fields - k) c.fields) i f`
    by metis_tac[NestInfo_FieldPos_drop] >>
  `IndSpec_ListNoRecDep (DROP (LENGTH c.fields - k) c.fields)`
    by metis_tac[IndSpec_noRecDep_drop] >>
  `?fs'. IndSpec_Repl L N (IndSpec_oneSet L SS ls) WW
               (DROP (LENGTH c.fields - k) c.fields) fs fs'`
    by metis_tac[IndSpec_Repl_exists, IndSpec_oneVal_mem] >>
  `IndSpec_FitsFields L (NestInfo_KS N) M (IndSpec_lsK SS ls N) WW
     (IndSpec_psK L SS M ls N ps (IndSpec_oneSet L SS ls))
     (DROP (LENGTH c.fields - k) c.fields) fs'`
    by metis_tac[IndSpec_FitsFields_psK_repl] >>
  `LENGTH (DROP (LENGTH c.fields - k) c.fields) = k`
    by (simp[LENGTH_DROP] >> numLib.ARITH_TAC) >>
  `LENGTH fs = k /\ LENGTH fs' = k` by metis_tac[IndSpec_Repl_length] >>
  `NestInfo_FieldPos N c.fields (LENGTH c.fields - 1 - k) f`
    by (qpat_x_assum `!i f. oEL i c.fields = SOME f ==> _`
          (qspecl_then [`LENGTH c.fields - 1 - k`, `f`] mp_tac) >> simp[]) >>
  `LENGTH c.fields - 1 - (LENGTH c.fields - 1 - k) = k`
    by (qpat_x_assum `k < LENGTH c.fields` mp_tac >> numLib.ARITH_TAC) >>
  Cases_on `f` >> fs[NestInfo_FieldPos_def, oEL_def]
  >- (drule_then (drule_then
        (qspecl_then [`IndSpec_psi (NestInfo_KS N) (IndSpec_lsK SS ls N)`,
                       `ps`, `X`, `fs`, `k`] mp_tac)) IndSpec_interp_memberVar >> simp[]) >>
  rename1 `interp L M _ _ A` >>
  `interp L M (IndSpec_psi (NestInfo_KS N) (IndSpec_lsK SS ls N))
     (consList fs (envP L (IndSpec_psK L SS M ls N ps X))) A =
   interp L M (IndSpec_psi (NestInfo_KS N) (IndSpec_lsK SS ls N))
     (consList fs' (envP L (IndSpec_psK L SS M ls N ps (IndSpec_oneSet L SS ls)))) A`
    suffices_by
      (disch_then SUBST1_TAC >>
       qpat_x_assum `!W. InUniv _ _ W ==> _` (qspec_then `WW` mp_tac) >>
       simp[] >> disch_then (qspec_then `c` mp_tac) >>
       simp[] >> disch_then (qspecl_then [`k`, `Field_ordinary A`] mp_tac) >>
       simp[] >> disch_then (qspec_then `fs'` mp_tac) >> simp[]) >>
  drule_then (drule_then
    (qspecl_then [`IndSpec_psi (NestInfo_KS N) (IndSpec_lsK SS ls N)`,
                   `ps`, `X`, `IndSpec_oneSet L SS ls`, `A`, `fs`, `fs'`, `k`] irule))
    IndSpec_interp_psK_env_congr >>
  qexists_tac `k` >> simp[] >> rpt strip_tac >>
  `?f'. oEL i (DROP (LENGTH c.fields - k) c.fields) = SOME f'`
    by simp[oEL_THM] >>
  `~NestInfo_isMember N (k - (i + 1)) f'`
    by (`oEL (LENGTH c.fields - k + i) c.fields = SOME f'` by fs[oEL_DROP] >>
        `(LENGTH c.fields < LENGTH c.fields - k + i + (k + 1) /\
          0 < LENGTH c.fields - k + i + k) /\
         0 < LENGTH c.fields - k + i /\
         LENGTH c.fields - (LENGTH c.fields - k + i + 1) = k - (i + 1) /\
         LENGTH c.fields - k + i - (LENGTH c.fields - (k + 1)) - 1 = i`
          by (qpat_x_assum `k < LENGTH c.fields` mp_tac >>
              qpat_x_assum `i < k` mp_tac >> numLib.ARITH_TAC) >>
        qpat_x_assum `!j ff. oEL j c.fields = SOME ff ==> _ ==> NestInfo_isMember N _ ff ==> _`
          (qspecl_then [`LENGTH c.fields - k + i`, `f'`] mp_tac) >> simp[]) >>
  `~Field_isRec f'`
    by (`LENGTH c.fields - (k + 1) + 1 = LENGTH c.fields - k`
          by (qpat_x_assum `k < LENGTH c.fields` mp_tac >> numLib.ARITH_TAC) >>
        qpat_x_assum `IndSpec_NoRecDep (NestInfo_KS N)`
          (qspec_then `c` mp_tac o REWRITE_RULE [IndSpec_NoRecDep_def]) >>
        simp[] >> disch_then (qspecl_then [`LENGTH c.fields - (k + 1)`, `Field_ordinary A`] mp_tac) >>
        simp[IndSpec_fieldNoRecDep_def] >> disch_then (qspecl_then [`i`, `f'`] mp_tac) >> simp[]) >>
  drule_then (drule_then (qspecl_then [`i`, `f'`] mp_tac)) IndSpec_Repl_consList_eq >>
  simp[]
QED

(* Lean: Fragment.IndSpec.jointOp  NestSem.lean:541 *)
Definition IndSpec_jointOp_def:
  IndSpec_jointOp L SS M ls N ps Z =
    IndSpec_famOp L (NestInfo_KS N) M (IndSpec_lsK SS ls N) (IndSpec_psK L SS M ls N ps (Z (INL ()))) (\iss. Z (INR iss))
End

(* Lean: Fragment.IndSpec.lfpP_jointOp  NestSem.lean:547 *)
Theorem IndSpec_lfpP_jointOp:
  IndLib L ==> IndSpec_NestFacts L SS M ls N ==>
  !ps X. lfpP L (IndSpec_u0 SS ls) (IndSpec_jointOp L SS M ls N ps) (\(x:unit). X) = IndSpec_Fam L (NestInfo_KS N) M (IndSpec_lsK SS ls N) (IndSpec_psK L SS M ls N ps X)
Proof
  rpt strip_tac >>
  `IndSpec_u0 (NestInfo_KS N) (IndSpec_lsK SS ls N) = IndSpec_u0 SS ls`
    by fs[IndSpec_NestFacts_def] >>
  simp[Once FUN_EQ_THM, lfpP_def, IndSpec_Fam_def, IndSpec_jointOp_def] >>
  gen_tac >> CONV_TAC (DEPTH_CONV ETA_CONV) >> REFL_TAC
QED
