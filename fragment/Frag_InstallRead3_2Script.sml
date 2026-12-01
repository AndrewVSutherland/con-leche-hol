Theory Frag_InstallRead3_2
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Lib_1 Frag_Lib_2 Frag_Lib_3
  Frag_Lib_4 Frag_Lib_5 Frag_Syntax_1 Frag_Syntax_2 Frag_Interp_1 Frag_Interp_2 Frag_Univ_1 Frag_Univ_2
  Frag_IndLib_1 Frag_LfpSet_1 Frag_Spec_1 Frag_WellDenoted_1 Frag_Access_1 Frag_Access_2 Frag_Env_1
  Frag_Hygiene_1 Frag_Hygiene_2 Frag_Hygiene_3 Frag_EnvModel_1 Frag_ScopeOfInfer_1 Frag_Tele_1 Frag_Tele_2
  Frag_Tele_3 Frag_Decl_1 Frag_Ctx_1 Frag_Ctx_2 Frag_Ctx_3 Frag_GenScope_1 Frag_GenScope_2 Frag_IndCommon_1
  Frag_IndCommon_2 Frag_IndCommon_3 Frag_IndSem_1 Frag_IndSem_2 Frag_IndSem_3 Frag_IndSem_4 Frag_IndSem_5
  Frag_IndSem_6 Frag_IndSem_7 Frag_IndSem_8 Frag_IndRec_1 Frag_Read_1 Frag_Read_2 Frag_Read_3 Frag_Read_4
  Frag_Read_5 Frag_Read_6 Frag_Read_7 Frag_InstallRead2_1 Frag_InstallRead2_2 Frag_InstallRead3_1


(* Lean: Fragment.IndSpec.Reader₂.agree_recCtx  InstallRead3.lean:225 *)
Theorem IndSpec_Reader2_agree_recCtx:
  !L. IndLib L ==> !SS M phi env. IndSpec_Scoped SS env ==>
    !M1 M2 phi1 phi2.
      IndSpec_Reader2 L env SS M phi M1 phi1 ==>
      IndSpec_Reader2 L env SS M phi M2 phi2 ==>
      IndSpec_RecAgree phi1 phi2 SS ==> SS.nest = NONE ==> Env_findQ env SS.toIndBase.name = NONE ==>
      !rho1 rho2.
        (!c. MEM c SS.toIndBase.ctors ==> !ps. LENGTH ps = IndSpec_nP SS ==>
          FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps ==>
          CtxWD L M2 phi2 (consList ps rho2) (IndSpec_fieldCtx SS c.fields)) ==>
        CtxAgree L M1 M2 phi1 phi2 rho1 rho2 (IndSpec_recCtx SS)
Proof
  rpt strip_tac
  >> `SetLib L` by fs[IndLib_def, UnivLib_def]
  >> `IndSpec_Reader L SS env M phi (IndSpec_Fam L SS M) M1 phi1 /\
      IndSpec_Reader L SS env M phi (IndSpec_Fam L SS M) M2 phi2`
       by fs[IndSpec_Reader2_def]
  >> `IndSpec_recCtx SS =
        (((IndSpec_famVars SS (IndSpec_n SS + 1) :: IndSpec_indicesAt SS (IndSpec_n SS + 1)) ++
          IndSpec_minorsCtx SS) ++ [IndSpec_motiveTy SS]) ++ SS.toIndBase.params`
       by rewrite_tac[IndSpec_recCtx_def, APPEND]
  >> asm_rewrite_tac[]
  >> irule CtxAgree_append
  >> conj_tac
  >- (rpt strip_tac
      >> rename1 `FitsVals L M1 phi1 rho1 SS.toIndBase.params ps`
      >> `LENGTH ps = IndSpec_nP SS` by metis_tac[FitsVals_length, IndSpec_nP_def]
      >> `FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (base L)
            SS.toIndBase.params ps` by metis_tac[IndSpec_Reader_fits_params]
      >> irule CtxAgree_append
      >> conj_tac
      >- (rpt strip_tac
          >> rename1 `FitsVals L M1 phi1 (consList ps rho1) [IndSpec_motiveTy SS] ms`
          >> `LENGTH ms = SUC 0` by (drule_all FitsVals_length >> simp[])
          >> fs[LENGTH_EQ_NUM]
          >> rename1 `consList [m] (consList ps rho1)`
          >> rewrite_tac[consList_cons, consList_nil]
          >> qsuff_tac `CtxAgree L M1 M2 phi1 phi2 (cons m (consList ps rho1)) (cons m (consList ps rho2))
                ((IndSpec_famVars SS (IndSpec_n SS + 1) :: IndSpec_indicesAt SS (IndSpec_n SS + 1)) ++
                  IndSpec_minorsCtx SS)`
          >- rewrite_tac[APPEND]
          >> irule CtxAgree_append
          >> conj_tac
          >- (rpt strip_tac
              >> rename1 `FitsVals L M1 phi1 _ (IndSpec_minorsCtx SS) mins`
              >> `LENGTH mins = IndSpec_n SS` by metis_tac[FitsVals_length, IndSpec_length_minorsCtx]
              >> `LENGTH (mins ++ [m]) = IndSpec_n SS + 1` by simp[]
              >> `!rho. consList mins (cons m (consList ps rho)) =
                        consList (mins ++ [m]) (consList ps rho)`
                   by simp[consList_append, consList_cons, consList_nil]
              >> asm_rewrite_tac[]
              >> irule CtxAgree_of_cons
              >> conj_tac
              >- (rpt strip_tac
                  >> rename1 `FitsVals L M1 phi1 _ (IndSpec_indicesAt SS _) isv`
                  >> `FitsVals L M1 phi1 (consList ps rho1) SS.toIndBase.indices isv`
                       by metis_tac[FitsVals_liftCtx_liftN, IndSpec_indicesAt_def]
                  >> `FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (envP L ps)
                        SS.toIndBase.indices isv` by metis_tac[IndSpec_Reader_fits_indices]
                  >> metis_tac[IndSpec_Reader_read_famVars])
              >> simp[CtxAgree_def, IndSpec_indicesAt_def, Expr_liftCtx_getElemQ, AllCaseEqs()]
              >> rpt strip_tac
              >> rename1 `oEL i SS.toIndBase.indices = SOME A0`
              >> rename1 `FitsVals L M1 phi1 _ _ vs`
              >> qpat_x_assum `AA = _` SUBST_ALL_TAC
              >> `LENGTH vs = LENGTH SS.toIndBase.indices - (i + 1)`
                   by (drule_all FitsVals_length >> simp[Expr_length_liftCtx])
              >> `Expr_Scoped env SS.toIndBase.lparams (IndSpec_nP SS + (IndSpec_nI SS - 1 - i)) A0`
                   by metis_tac[IndSpec_Scoped_def]
              >> `IndSpec_nP SS + (IndSpec_nI SS - 1 - i) <= LENGTH vs + LENGTH ps`
                   by simp[IndSpec_nI_def, ADD_COMM]
              >> `interp L M1 phi1 (consList vs (consList ps rho1)) A0 =
                  interp L M2 phi2 (consList vs (consList ps rho2)) A0`
                   by metis_tac[IndSpec_Reader_read2]
              >> pop_assum mp_tac
              >> `!MM ph rho. interp L MM ph (consList vs (consList (mins ++ [m]) (consList ps rho)))
                      (Expr_liftN (IndSpec_n SS + 1) A0 (LENGTH vs)) =
                     interp L MM ph (consList vs (consList ps rho)) A0`
                   by (rpt gen_tac >> irule interp_liftCtx_liftN_entry >> simp[])
              >> pop_assum (fn th =>
                  qpat_x_assum `LENGTH vs = _` (fn h => rewrite_tac[GSYM h, th])))
          >> conj_tac >- first_assum ACCEPT_TAC
          >> `!c. MEM c SS.toIndBase.ctors ==>
                    CtxWD L M2 phi2 (consList ps rho2) (IndSpec_fieldCtx SS c.fields)`
               by metis_tac[]
          >> `CtxAgree L M1 M2 phi1 phi2
                (consList [] (cons m (consList ps rho1))) (consList [] (cons m (consList ps rho2)))
                (IndSpec_minorsFrom SS SS.toIndBase.ctors 0)`
               by (irule IndSpec_Reader2_agree_minorsFrom >> simp[]
                   >> qexistsl_tac [`M`, `env`, `phi`] >> simp[])
          >> fs[IndSpec_minorsCtx_eq, consList_nil])
      >> conj_tac >- first_assum ACCEPT_TAC
      >> simp[CtxAgree_def]
      >> Cases >> simp[oEL_def]
      >> rpt strip_tac
      >> rename1 `FitsVals L M1 phi1 (consList ps rho1) [] vs`
      >> `vs = []` by metis_tac[FitsVals_length, LENGTH_NIL, LENGTH_EQ_NUM]
      >> gvs[consList_nil, IndSpec_RecAgree_def]
      >> metis_tac[IndSpec_Reader_read_motiveTy])
  >> conj_tac >- first_assum ACCEPT_TAC
  >> metis_tac[IndSpec_Reader_agree_params2]
QED
