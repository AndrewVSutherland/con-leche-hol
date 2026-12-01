Theory CL3_Model_Inductives_PosDerivMono_9
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT3_Prelude CLT_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Term_Syntax CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_Inductives_Positivity CLT_SetTheory_Core
  CLT_Model_Env_EnvModel CLT_Verify_Level CLT_SetTheory_Derive_LfpFam CLT_Verify_Denote_Lemmas
  CLT3_Kernel_Level CLT3_Kernel_Error CLT3_Kernel_Name CLT3_Kernel_Env CLT_Kernel_Basis_Names CL_Kernel_Name_1
  CLT_Semantics_Interp CL_Verify_Shift_1 CLT_Kernel_ExprOps CLT_Term_Subst CLT_Semantics_Sat
  CLT_SetTheory_Derive_Empty CLT_Verify_Shift CLT_Model_Currency CLT_Verify_Denote CLT_Verify_InferLeaves
  CL_Model_Rules_IotaSoundKit_1 CL_Verify_Shift_2 CLT3_Kernel_ExprOps CLT_Model_Rules_Motive
  CL_Verify_Denote_Lemmas_1 CL3_Model_CtxOkP_1 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2
  CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6
  CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Model_Inductives_NestPosMono_1
  CL3_Model_Inductives_NestPosMono_2 CL3_Model_Inductives_NestPosMono_3 CL3_Semantics_Inductives_HoleMono_1
  CL3_Semantics_Inductives_HoleMono_2 CL3_Model_Inductives_ContN2_1 CL3_Model_Inductives_ContN2_2
  CL3_Model_Inductives_ContN2_3 CL3_Model_Inductives_ContN2_4 CL3_Model_Inductives_ContN2_5
  CL3_Model_Inductives_ContN2_6 CL3_Model_Inductives_ContN2_7 CL3_Model_Inductives_ContN2_8
  CL3_Model_Inductives_ContN2_9 CL3_Model_Inductives_ContN2_10 CL3_Model_Inductives_ContLeaf_1
  CL3_Model_Inductives_ContLeaf_2 CL3_Model_Inductives_ContLeaf_3 CL3_Model_Inductives_ContLeaf_4
  CL3_Model_Inductives_ContLeaf_5 CL3_Model_Inductives_ContLeaf_6 CL3_Model_Inductives_ContWalk_1
  CL3_Model_Inductives_ContWalk_2 CL3_Model_Inductives_ContWalk_3 CL3_Model_Inductives_ContWalk_4
  CL3_Model_Inductives_ContWalk_5 CL3_Model_Inductives_ContWalk_6 CL3_Model_Inductives_ContWalk_7
  CL3_Model_Inductives_ContWalk_8 CL3_Model_Inductives_ContWalk_9 CL3_Model_Inductives_ContWalk_10
  CL3_Model_Inductives_ContWalk_11 CL3_Model_Inductives_ContWalk_12 CL3_Model_Inductives_ContWalk_13
  CL3_Model_Inductives_ContWalk_14 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_Inductives_ContSem_1
  CL3_Model_Inductives_ContSem_2 CL3_Model_Inductives_ContSem_3 CL3_Model_Inductives_ContSem_4
  CL3_Model_Inductives_ContSem_5 CL3_Verify_Inductives_PosDeriv_1 CL3_Verify_Inductives_PosDeriv_2
  CL3_Verify_Inductives_PosDeriv_3 CL3_Verify_Inductives_NestContInv_1 CL3_Verify_Inductives_NestContInv_2
  CL3_Kernel_Inductives_Positivity_1 CL3_Kernel_CheckerBase_1 CL3_Model_Inductives_ContFrame_1
  CL3_Model_Inductives_ContFrame_2 CL3_Model_Inductives_ContFrame_3 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_Verify_Cached_Erase_1 CL3_Verify_Cached_Erase_2 CL3_Verify_Cached_Erase_3
  CL3_Verify_Inductives_NestScope_1 CL3_Verify_Inductives_NestScope_2 CL3_Model_Inductives_PosDerivMono_1
  CL3_Model_Inductives_PosDerivMono_2 CL3_Model_Inductives_PosDerivMono_3 CL3_Model_Inductives_PosDerivMono_4
  CL3_Model_Inductives_PosDerivMono_5 CL3_Model_Inductives_PosDerivMono_6 CL3_Model_Inductives_PosDerivMono_7
  CL3_Model_Inductives_PosDerivMono_8
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.KeyPos  Model_Inductives_PosDerivMono.lean:452 *)
Definition CL_Model_KeyPos_def:
  (CL_Model_KeyPos : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list -> (CL_Name -> num) -> CL_NestCtx -> CL_NestKey -> bool)
    (L:'V CL_SetTheory_ops)
    (env:CL_Env)
    (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)
    (phi:CL_Name -> num)
    (ctx:CL_NestCtx)
    (key:CL_NestKey) <=>
    ?(D:'V CL_Model_LfpDatum).
      MEM D (SND mp) /\
      (?(mm:num).
         mm < D.k /\
         CL_Model_LfpDatum_member D mm = key.cname /\
         (!(cv:CL_ConstantVal) (caps:CL_IndCaps).
            CL_Env_findQ env key.cname = SOME (CL_ConstantInfo_indInfo cv caps) ==>
            LENGTH key.lvls = LENGTH cv.levelParams ==>
            ALL_DISTINCT cv.levelParams /\
            LENGTH (D.params (CL_Level_substFn phi cv.levelParams key.lvls)) = LENGTH key.ds /\
            (!(Delta0:CL_Term_Term list) (R00:(num -> 'V) -> (num -> 'V) -> bool).
               CL_Model_HoleRel L env (FST mp) phi ctx [] (CL_NestCtx_hiAt ctx 0) Delta0 R00 ==>
               LENGTH Delta0 = CL_NestCtx_hiAt ctx 0 ==>
               (!(x:CL_Expr).
                  MEM x key.ds ==> CL_Model_CtxOkP L env (FST mp) phi (CL_NestCtx_hiAt ctx 0) Delta0 x) ==>
               (!(dsa:CL_Term_Term list).
                  CL_Verify_DenoteSpine (FST mp) env phi (CL_NestCtx_hiAt ctx 0) key.ds dsa ==>
                  (!(rho:num -> 'V) (rho':num -> 'V).
                     R00 rho rho' ==>
                     CL_Model_KeyFit L D (CL_Level_substFn phi cv.levelParams key.lvls) dsa
                       (CL_NestCtx_hiAt ctx 0)
                       rho ==>
                     CL_Model_KeyFit L D (CL_Level_substFn phi cv.levelParams key.lvls) dsa
                       (CL_NestCtx_hiAt ctx 0)
                       rho' ==>
                     CL_SetTheory_FamLe L
                       (CL_Model_LfpDatum_idx L D (CL_Level_substFn phi cv.levelParams key.lvls)
                          (CL_Model_keyFrame L dsa (CL_NestCtx_hiAt ctx 0) rho)
                          mm)
                       (CL_Model_LfpDatum_carrier L D (CL_Level_substFn phi cv.levelParams key.lvls)
                          (CL_Model_keyFrame L dsa (CL_NestCtx_hiAt ctx 0) rho)
                          mm)
                       (CL_Model_LfpDatum_carrier L D (CL_Level_substFn phi cv.levelParams key.lvls)
                          (CL_Model_keyFrame L dsa (CL_NestCtx_hiAt ctx 0) rho')
                          mm) /\
                     (?(grp:(CL_Name # CL_Expr) list).
                        CL_Model_InGrp D grp mm /\
                        (!(g:num).
                           CL_Model_InGrp D grp g ==>
                           (!(t:'V) (j:num) (fs:'V list).
                              CL_Model_LfpDatum_HFits L D (CL_Level_substFn phi cv.levelParams key.lvls)
                                (CL_Model_keyFrame L dsa (CL_NestCtx_hiAt ctx 0) rho)
                                (CL_Model_grpTuple L D (CL_Level_substFn phi cv.levelParams key.lvls) grp
                                   (CL_Model_keyFrame L dsa (CL_NestCtx_hiAt ctx 0) rho)
                                   (CL_Model_keyFrame L dsa (CL_NestCtx_hiAt ctx 0) rho'))
                                t
                                g
                                j
                                fs ==>
                              CL_Model_LfpDatum_HFits L D (CL_Level_substFn phi cv.levelParams key.lvls)
                                (CL_Model_keyFrame L dsa (CL_NestCtx_hiAt ctx 0) rho')
                                (CL_Model_LfpDatum_carrier L D (CL_Level_substFn phi cv.levelParams key.lvls)
                                   (CL_Model_keyFrame L dsa (CL_NestCtx_hiAt ctx 0) rho'))
                                t
                                g
                                j
                                fs))))))))
End

Theorem CL_Model_frame_mem_member:
  !(D:'V CL_Model_LfpDatum) n. MEM n D.names /\ LENGTH D.names = D.k ==> ?mm. mm < D.k /\ CL_Model_LfpDatum_member D mm = n
Proof
  rw[MEM_EL] >> qexists_tac `n'` >> simp[CL_Model_LfpDatum_member_def, CL_List_getD_def, CL_Option_getD_def, oEL_THM]
QED

Theorem CL_Model_frame_member_mem:
  !(D:'V CL_Model_LfpDatum) mm. mm < LENGTH D.names ==> MEM (CL_Model_LfpDatum_member D mm) D.names
Proof
  rw[CL_Model_LfpDatum_member_def, CL_List_getD_def, CL_Option_getD_def, oEL_THM, EL_MEM]
QED

(* Lean: ConLeche.Model.frame_keyBlock  Model_Inductives_PosDerivMono.lean:481 *)
Theorem CL_Model_frame_keyBlock:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(ctx:CL_NestCtx) (FF:num).
          CL_Model_ContCover L env (SND mp) ctx ==>
          (!(key:CL_NestKey) (prog':CL_NestHole list) (grp:(CL_Name # CL_Expr) list).
             MEM key.cname (MAP (\(x:CL_Name # CL_Expr). FST x) grp) ==>
             (!(ts:CL_PosTree list).
                CL_PosD (CL_fueledOps CL_CheckMode_verified FF) env ctx
                  (CL_PosJ_frame prog' key.lvls key.ds grp)
                  ts ==>
                (?(D:'V CL_Model_LfpDatum).
                   MEM D (SND mp) /\
                   (?(mm:num).
                      mm < D.k /\
                      CL_Model_LfpDatum_member D mm = key.cname /\
                      CL_Model_InGrp D grp mm /\
                      (?(mm0:num).
                         mm0 < D.k /\
                         CL_Model_LfpDatum_member D mm0 =
                           FST (CL_List_headD grp (CL_instInhabitedName, CL_instInhabitedExpr)) /\
                         (?(lps:CL_Name list).
                            (!(mm':num).
                               mm' < D.k ==>
                               (?(cv:CL_ConstantVal) (caps:CL_IndCaps).
                                  CL_Env_findQ env (CL_Model_LfpDatum_member D mm') =
                                    SOME (CL_ConstantInfo_indInfo cv caps) /\
                                  cv.levelParams = lps)) /\
                            (!(psi:CL_Name -> num). LENGTH (D.params psi) = LENGTH key.ds) /\
                            ALL_DISTINCT lps /\
                            (!(cv:CL_ConstantVal) (caps:CL_IndCaps).
                               CL_Env_findQ env key.cname = SOME (CL_ConstantInfo_indInfo cv caps) ==>
                               cv.levelParams = lps)))))))))
Proof

  rpt strip_tac >>
  qpat_assum `CL_PosD _ _ _ _ _` (fn th => assume_tac (MATCH_MP CL_Model_posD_frame_inv th) >> assume_tac (MATCH_MP CL_Model_posD_frame_ctors th)) >>
  Cases_on `grp` >- fs[] >>
  qpat_x_assum `MEM key.cname _` mp_tac >>
  fs[CL_List_headD_def] >>
  qpat_x_assum `!p. p = h \/ MEM p t ==> _` (qspec_then `h` mp_tac) >> simp[] >> strip_tac >>
  drule CL_nestInstType_inv >> simp[] >> strip_tac >>
  qpat_assum `CL_Model_ContCover _ _ _ _` (strip_assume_tac o REWRITE_RULE[CL_Model_ContCover_def]) >>
  `CL_Env_findQ env (FST (h:CL_Name # CL_Expr)) = SOME (CL_ConstantInfo_indInfo cvC caps)` by metis_tac[] >>
  first_x_assum (qspecl_then [`FST h`,`cvC`,`caps`] mp_tac) >> simp[] >> strip_tac >>
  rename1 `MEM D0 (SND mp)` >> disch_then assume_tac >> rename1 `CL_Model_LfpDatum_member D0 mm0 = FST h` >>
  `CL_Model_ContBlockOk env ctx (D0:'V CL_Model_LfpDatum)` by metis_tac[] >>
  pop_assum (strip_assume_tac o REWRITE_RULE[CL_Model_ContBlockOk_def]) >>
  `(caps:CL_IndCaps).all = (D0:'V CL_Model_LfpDatum).names` by (
     qpat_x_assum `!mm. mm < D0.k ==> !cv caps. _ ==> (caps:CL_IndCaps).all = D0.names` (qspec_then `mm0` mp_tac) >>
     impl_tac >- simp[] >> disch_then (qspecl_then [`cvC`,`caps`] mp_tac) >> simp[]) >>
  `LENGTH (D0:'V CL_Model_LfpDatum).names = D0.k` by (metis_tac[CL_Model_lfp_namesLen]) >>
  `MEM key.cname (D0:'V CL_Model_LfpDatum).names` by (
     qpat_x_assum `key.cname = _ \/ _` strip_assume_tac
     >- (`mm0 < LENGTH D0.names` by simp[] >> metis_tac[CL_Model_frame_member_mem])
     >- (fs[MEM_MAP] >> rename1 `MEM p0 t` >>
         `MEM (FST (p0:CL_Name # CL_Expr)) (CL_nestBlockOf ctx (FST (h:CL_Name # CL_Expr)))` by metis_tac[] >>
         `CL_nestBlockOf ctx (FST (h:CL_Name # CL_Expr)) = (D0:'V CL_Model_LfpDatum).names` by simp[CL_nestBlockOf_def] >>
         metis_tac[])) >>
  `?mm. mm < (D0:'V CL_Model_LfpDatum).k /\ CL_Model_LfpDatum_member D0 mm = key.cname` by metis_tac[CL_Model_frame_mem_member]
   >>
  mp_tac (Q.SPEC `L` CL_Model_contBlock_facts) >> impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`env`,`mp`] mp_tac) >> impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qspec_then `ctx` mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspec_then `D0` mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspec_then `mm0` mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`cvC`,`caps`] mp_tac) >> impl_tac >- asm_simp_tac std_ss [] >>
  disch_then (qspecl_then [`LENGTH key.ds`,`L'`] mp_tac) >> impl_tac >- asm_simp_tac std_ss [] >>
  strip_tac >> (
  `ALL_DISTINCT (lps:CL_Name list)` by (
    first_assum ACCEPT_TAC ORELSE (
    mp_tac (Q.SPEC `L` CL_Model_frame_lps_nodup) >> impl_tac >- first_assum ACCEPT_TAC >>
    disch_then (qspecl_then [`env`,`mp`] mp_tac) >> impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
    disch_then (qspec_then `ctx` mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >>
    disch_then (qspec_then `D0` mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >>
    disch_then (qspec_then `mm0` mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >>
    disch_then (qspec_then `lps` mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >>
    disch_then (qspecl_then [`LENGTH key.ds`,`h::t`] mp_tac) >> impl_tac >- asm_simp_tac (srw_ss()) [] >>
    disch_then (qspec_then `ctors` mp_tac) >> impl_tac >- asm_simp_tac (srw_ss()) [] >>
    impl_tac >- first_assum ACCEPT_TAC >>
    impl_tac >- metis_tac[] >> simp[])) >>
  qexists_tac `D0` >> conj_tac >- first_assum ACCEPT_TAC >>
  qexists_tac `mm` >> conj_tac >- first_assum ACCEPT_TAC >> conj_tac >- first_assum ACCEPT_TAC >>
  `CL_Model_InGrp (D0:'V CL_Model_LfpDatum) ((h:CL_Name # CL_Expr)::(t:(CL_Name # CL_Expr) list)) mm` by (
     simp[CL_Model_InGrp_def] >> metis_tac[]) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qexists_tac `mm0` >> conj_tac >- first_assum ACCEPT_TAC >> conj_tac >- first_assum ACCEPT_TAC >>
  qexists_tac `lps` >> conj_tac >- first_assum ACCEPT_TAC >> conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  rpt strip_tac >>
  qpat_x_assum `!mm'. mm' < D0.k ==> ?cv caps. _` (qspec_then `mm` mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >>
  strip_tac >> gvs[])
QED

datatype st = V of term frag list | P of tactic;
fun chain_go [] = ALL_TAC
  | chain_go (V q :: r) = disch_then (qspec_then q mp_tac) >> chain_go r
  | chain_go (P t :: r) = impl_tac >- t >> chain_go r;
fun chain th steps k = mp_tac th >> chain_go steps >> disch_then k;
val ACC = first_assum ACCEPT_TAC;
val Lt = ``(L:'V CL_SetTheory_ops)``;
val mpt = ``(mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)``;
val progt = ``(prog':CL_NestHole list)``;
val KP_TAC =
  rpt strip_tac >>
  chain CL_Model_frame_keyBlock [V `L`, P ACC, V `env`, V `mp`, P (conj_tac >> ACC), V `ctx`, V `FF`, P ACC, V `key`, V `prog'`, V `grp`, P ACC, V `ts`, P ACC] strip_assume_tac >>
  REWRITE_TAC [CL_Model_KeyPos_def] >>
  qexists_tac `D` >> conj_tac >- ACC >>
  qexists_tac `mm` >> conj_tac >- ACC >> conj_tac >- ACC >>
  rpt gen_tac >> disch_then assume_tac >> disch_then assume_tac >>
  `(cv:CL_ConstantVal).levelParams = lps` by metis_tac[] >>
  pop_assum (fn th => RULE_ASSUM_TAC (REWRITE_RULE [th]) >> REWRITE_TAC [th]) >>
  conj_tac >- ACC >>
  conj_tac >- (first_assum (qspec_then `CL_Level_substFn phi lps key.lvls` ACCEPT_TAC)) >>
  rpt (gen_tac ORELSE disch_then assume_tac) >>
  `CL_NestCtx_hiAt ctx 0 <= CL_NestCtx_hiAt ctx (LENGTH ^progt)` by simp[CL_NestCtx_hiAt_def] >>
  `CL_NestCtx_hiAt ctx (LENGTH ^progt) = CL_NestCtx_hiAt ctx 0 + LENGTH ^progt` by simp[CL_NestCtx_hiAt_def] >>
  `CL_NestCtx_hiAt ctx (LENGTH ^progt) - CL_NestCtx_hiAt ctx 0 = LENGTH ^progt` by simp[CL_NestCtx_hiAt_def] >>
  chain CL_Model_HoleRel_extendEmpty [V `L`, P ACC, V `env`, V `FST ^mpt`, P ACC, V `phi`, V `ctx`, V `Delta0`, V `R00`, P ACC, V `prog'`, P (metis_tac[CL_ProgScoped_def])] assume_tac
  ;

val KP2a =
  qpat_assum `CL_NestCtx_hiAt ctx (LENGTH _) - CL_NestCtx_hiAt ctx 0 = _` (fn hd =>
    chain CL_Model_DenoteSpine_lift [V `L`, P ACC, V `env`, V `FST ^mpt`, P ACC, V `phi`, V `CL_NestCtx_hiAt ctx 0`, V `CL_NestCtx_hiAt ctx (LENGTH ^progt)`, P ACC, V `key.ds`, V `dsa`, P (metis_tac[]), P ACC]
      (fn th => assume_tac (REWRITE_RULE [hd] th))) >>
  qpat_assum `CL_NestCtx_hiAt ctx (LENGTH _) = CL_NestCtx_hiAt ctx 0 + LENGTH _` (fn hh =>
    chain CL_Model_keyFrame_lift [V `L`, P ACC, V `dsa`, V `CL_NestCtx_hiAt ctx 0`, V `REPLICATE (LENGTH ^progt) (CL_SetTheory_empty L)`, V `rho`]
      (fn th => assume_tac (REWRITE_RULE [LENGTH_REPLICATE, GSYM hh] th)) >>
    chain CL_Model_keyFrame_lift [V `L`, P ACC, V `dsa`, V `CL_NestCtx_hiAt ctx 0`, V `REPLICATE (LENGTH ^progt) (CL_SetTheory_empty L)`, V `rho'`]
      (fn th => assume_tac (REWRITE_RULE [LENGTH_REPLICATE, GSYM hh] th)));

val KP2b =
  sg `!x. MEM x key.ds ==> CL_Model_CtxOkP ^Lt env (FST ^mpt) phi (CL_NestCtx_hiAt ctx (LENGTH ^progt)) (REPLICATE (LENGTH ^progt) (CL_Term_Term_sort 0) ++ Delta0) x` >-
  (qpat_assum `CL_NestCtx_hiAt ctx (LENGTH _) = CL_NestCtx_hiAt ctx 0 + LENGTH _` (fn hh =>
    rpt strip_tac >>
    chain CL_Model_CtxOkP_extend [V `L`, P ACC, V `env`, V `FST ^mpt`, P ACC, V `phi`, V `CL_NestCtx_hiAt ctx 0`, V `LENGTH ^progt`, V `Delta0`, V `REPLICATE (LENGTH ^progt) (CL_Term_Term_sort 0)`, V `x`,
       P (simp[]), P ACC,
       P (rpt strip_tac >> disj1_tac >>
          qpat_x_assum `!x. MEM x key.ds ==> CL_Model_CtxOkP _ _ _ _ _ _ x` (qspec_then `x` mp_tac) >> impl_tac >- ACC >>
          REWRITE_TAC [CL_Model_CtxOkP_def] >> strip_tac >>
          qpat_x_assum `!l. MEM l (CL_Expr_fvarLeaves x) ==> _` (qspec_then `l` mp_tac) >> impl_tac >- ACC >> disch_then ACCEPT_TAC)]
      (fn th => assume_tac (REWRITE_RULE [GSYM hh] th)) >> ACC));

val KP2c =
  qpat_assum `CL_Model_FrameMono _ _ _ _ _ _ _ _ _` (fn ihf =>
   chain (REWRITE_RULE [CL_Model_FrameMono_def] ihf)
     [P ACC, V `D`, P ACC, V `mm0`, P ACC, P ACC, V `lps`, P ACC, P ACC,
      P (rpt strip_tac >> metis_tac[CL_Expr_WScoped_mono]),
      V `MAP (\x. CL_Term_Term_liftN (LENGTH ^progt) x 0) dsa`, P ACC,
      P (first_assum (qspec_then `CL_Level_substFn phi lps key.lvls` ACCEPT_TAC)),
      P (disj2_tac >> ACC),
      V `REPLICATE (LENGTH ^progt) (CL_Term_Term_sort 0) ++ Delta0`,
      V `\sigma sigma'. ?rho rho'. R00 rho rho' /\ sigma = CL_Semantics_consList (REPLICATE (LENGTH ^progt) (CL_SetTheory_empty L)) rho /\ sigma' = CL_Semantics_consList (REPLICATE (LENGTH ^progt) (CL_SetTheory_empty L)) rho'`,
      P ACC,
      P (asm_simp_tac (srw_ss() ++ ARITH_ss) [LENGTH_APPEND, LENGTH_REPLICATE, CL_NestCtx_hiAt_def]),
      P ACC, P ACC]
     (fn th => let val ths = CONJUNCTS th in assume_tac (el 3 ths) >> assume_tac (el 4 ths) end));

val rhot = ``(rho:num -> 'V)``; val rhot' = ``(rho':num -> 'V)``;
fun has v v' fname th = let val c = Thm.concl th val (f,_) = boolSyntax.strip_comb (if boolSyntax.is_eq c then boolSyntax.lhs c else c) in
   Parse.term_to_string f = fname andalso Term.free_in v c andalso not (Term.free_in v' c) end handle _ => false;
fun KFIT v v' = (REWRITE_TAC [CL_Model_KeyFit_def] >>
   first_assum (fn e => if has v v' "CL_Model_keyFrame" e then REWRITE_TAC [e] else NO_TAC) >>
   first_assum (fn k => if has v v' "CL_Model_KeyFit" k then ACCEPT_TAC (REWRITE_RULE [CL_Model_KeyFit_def] k) else NO_TAC));
val WIT = (CONV_TAC (DEPTH_CONV BETA_CONV) >> qexistsl_tac [`rho`,`rho'`] >> asm_simp_tac (srw_ss()) []);
val KP2d =
  first_assum (fn e1 => if has rhot rhot' "CL_Model_keyFrame" e1 then
  first_assum (fn e2 => if has rhot' rhot "CL_Model_keyFrame" e2 then
  qpat_assum `!r r'. _ ==> _ ==> _ ==> !c. _ ==> CL_SetTheory_FamLe _ _ _ _` (fn hle =>
  qpat_assum `!r r'. _ ==> _ ==> _ ==> !g. _ ==> !t j fs. _ ==> _` (fn htr =>
    chain hle [V `CL_Semantics_consList (REPLICATE (LENGTH ^progt) (CL_SetTheory_empty L)) rho`,
               V `CL_Semantics_consList (REPLICATE (LENGTH ^progt) (CL_SetTheory_empty L)) rho'`,
               P WIT, P (KFIT rhot rhot'), P (KFIT rhot' rhot), V `mm`, P ACC]
     (fn th_le =>
      chain htr [V `CL_Semantics_consList (REPLICATE (LENGTH ^progt) (CL_SetTheory_empty L)) rho`,
               V `CL_Semantics_consList (REPLICATE (LENGTH ^progt) (CL_SetTheory_empty L)) rho'`,
               P WIT, P (KFIT rhot rhot'), P (KFIT rhot' rhot)]
       (fn th_tr =>
         conj_tac >- ACCEPT_TAC (REWRITE_RULE [e1,e2] th_le) >>
         qexists_tac `grp` >> conj_tac >- ACC >>
         ACCEPT_TAC (REWRITE_RULE [e1,e2] th_tr)))))
  else NO_TAC) else NO_TAC);

(* Lean: ConLeche.Model.keyPos_of_frame  Model_Inductives_PosDerivMono.lean:539 *)
Theorem CL_Model_keyPos_of_frame:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(ctx:CL_NestCtx) (FF:num).
          CL_Model_ContCover L env (SND mp) ctx ==>
          (!(key:CL_NestKey) (prog':CL_NestHole list) (grp:(CL_Name # CL_Expr) list).
             CL_ProgScoped ctx prog' ==>
             MEM key.cname (MAP (\(x:CL_Name # CL_Expr). FST x) grp) ==>
             (!(ts:CL_PosTree list).
                CL_PosD (CL_fueledOps CL_CheckMode_verified FF) env ctx
                  (CL_PosJ_frame prog' key.lvls key.ds grp)
                  ts ==>
                CL_Model_FrameMono L env mp phi ctx prog' key.lvls key.ds grp ==>
                (!(x:CL_Expr).
                   MEM x key.ds ==>
                   CL_Expr_WScoped (CL_NestCtx_hiAt ctx 0) x /\ CL_Expr_looseBVarsBounded 0 x) ==>
                (!(x:CL_Expr). MEM x key.ds ==> CL_Expr_LeavesBounded x) ==>
                CL_Model_KeyPos L env mp phi ctx key))))
Proof
  KP_TAC >> KP2a >> KP2b >> KP2c >> KP2d
QED

val Dt = ``(D:'V CL_Model_LfpDatum)``;
val CH1 =
  rpt strip_tac >>
  qpat_assum `CL_Model_HoleRel _ _ _ _ _ _ _ _ _` (assume_tac o CONJUNCT1 o REWRITE_RULE [CL_Model_HoleRel_def]) >>
  qpat_assum `CL_Model_CtxOkP _ _ _ _ _ _ _` (assume_tac o CONJUNCT1 o REWRITE_RULE [CL_Model_CtxOkP_def]) >>
  `!x. MEM x ds ==> CL_Expr_WScoped (CL_NestCtx_hiAt ctx 0) x` by (rpt strip_tac >> metis_tac[CL_WScoped_of_fvarsBelow, CL_Expr_fvarB_le]) >>
  `CL_NestCtx_hiAt ctx 0 <= dep` by (qpat_assum `CL_NestCtx_hiAt ctx (LENGTH _) <= dep` (assume_tac o REWRITE_RULE [CL_NestCtx_hiAt_def]) >> asm_simp_tac (srw_ss() ++ ARITH_ss) [CL_NestCtx_hiAt_def]) >>
  chain CL_Model_keyPos_of_frame [V `L`, P ACC, V `env`, V `phi`, V `mp`, P (conj_tac >> ACC), V `ctx`, V `FF`, P ACC,
     V `(<| cname := n; lvls := us; ds := ds |> : CL_NestKey)`, V `prog'`, V `grp`, P ACC,
     P (asm_simp_tac (srw_ss()) []), V `ts`, P (asm_simp_tac (srw_ss()) []), P (asm_simp_tac (srw_ss()) []),
     P (simp[] >> rpt strip_tac >> metis_tac[]), P (asm_simp_tac (srw_ss()) [])]
    (fn th => assume_tac (REWRITE_RULE [CL_NestKey_accessors] th));

val acc_cname = prove(``!a b c. (<| cname := a; lvls := b; ds := c |> : CL_NestKey).cname = a``, simp[]);
val acc_lvls = prove(``!a b c. (<| cname := a; lvls := b; ds := c |> : CL_NestKey).lvls = b``, simp[]);
val acc_ds = prove(``!a b c. (<| cname := a; lvls := b; ds := c |> : CL_NestKey).ds = c``, simp[]);
val CH2a =
  qpat_x_assum `CL_Model_KeyPos _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [CL_Model_KeyPos_def, acc_cname, acc_lvls, acc_ds]) >>
  qpat_x_assum `CL_Model_LfpDatum_member D mm = n` (SUBST_ALL_TAC o SYM) >>
  `?cv caps. CL_Env_findQ env (CL_Model_LfpDatum_member ^Dt mm) = SOME (CL_ConstantInfo_indInfo cv caps)` by (
     qpat_assum `CL_Model_EnvModelM _ _ _ _` (fn th => mp_tac (el 12 (CONJUNCTS (REWRITE_RULE [CL_Model_EnvModelM_def] th)))) >>
     disch_then (qspec_then `D` mp_tac) >> impl_tac >- ACC >>
     REWRITE_TAC [CL_Model_LfpStored_def] >> strip_tac >>
     qpat_x_assum `!mm. mm < D.k ==> ?cv caps. _` (qspec_then `mm` mp_tac) >> impl_tac >- ACC >> disch_then ACCEPT_TAC) >>
  pop_assum strip_assume_tac;
val CH2b =
  qpat_assum `CL_Verify_denote _ _ _ _ (CL_Expr_mkAppN _ _) = SOME wa` (strip_assume_tac o MATCH_MP CL_Verify_denote_mkAppN_inv) >>
  `LENGTH us = LENGTH (cv:CL_ConstantVal).levelParams` by (
     mp_tac CL_Model_Rules_denote_const_arityK >>
     disch_then (qspecl_then [`env`,`phi`,`FST ^mpt`,`dep`,`CL_Model_LfpDatum_member ^Dt mm`,`us`,`CL_ConstantInfo_indInfo cv caps`,`fa`] mp_tac) >>
     impl_tac >- ACC >> impl_tac >- ACC >> simp[CL_ConstantInfo_toConstantVal_def] >> strip_tac);
val CH2c =
  qpat_assum `!cv caps. CL_Env_findQ env _ = SOME _ ==> _` (fn hk =>
    chain hk [V `cv`, V `caps`, P ACC, P ACC]
      (fn th => let val ths = CONJUNCTS th in assume_tac (el 2 ths) >> assume_tac (el 3 ths) end));
val CH2d =
  qpat_assum `CL_Verify_DenoteSpine _ _ _ _ (_ ++ _) _` (strip_assume_tac o MATCH_MP CL_Model_DenoteSpine_split) >>
  chain CL_Model_DenoteSpine_unlift [V `L`, P ACC, V `env`, V `FST ^mpt`, P ACC, V `phi`, V `CL_NestCtx_hiAt ctx 0`, V `dep`, P ACC, V `ds`, V `vs1`, P ACC, P ACC]
    (X_CHOOSE_THEN ``dsa0:CL_Term_Term list`` (assume_tac o CONJUNCT1)) >>
  chain CL_Model_DenoteSpine_unlift [V `L`, P ACC, V `env`, V `FST ^mpt`, P ACC, V `phi`, V `CL_NestCtx_hiAt ctx (LENGTH prog)`, V `dep`, P ACC, V `ds`, V `vs1`, P (rpt strip_tac >> metis_tac[]), P ACC]
    (X_CHOOSE_THEN ``dsa:CL_Term_Term list`` (assume_tac o CONJUNCT1));

val CH2e =
  chain CL_Model_ContCover_idsLen [V `L`, P ACC, V `env`, V `phi`, V `mp`, P (conj_tac >> ACC), V `ctx`, P ACC, V `FF`, V `D`, P ACC, V `mm`, P ACC, V `cv`, V `caps`, P ACC,
     V `CL_NestCtx_hiAt ctx (LENGTH prog)`, V `us`, V `ds`, V `nI`, V `cty`, P ACC, P ACC, P ACC, V `dsa`, P ACC]
    assume_tac;
val CH2f =
  chain CL_Model_HoleRel_dropBase [V `L`, P ACC, V `env`, V `FST ^mpt`, P ACC, V `phi`, V `ctx`, V `prog`, V `dep`, V `Deltaa`, V `R`, P ACC, P ACC]
    assume_tac;
val CH2g =
  sg `!x. MEM x ds ==> CL_Model_CtxOkP ^Lt env (FST ^mpt) phi (CL_NestCtx_hiAt ctx 0) (DROP (dep - CL_NestCtx_hiAt ctx 0) Deltaa) x` >-
  (rpt strip_tac >>
   chain CL_Model_CtxOkP_drop [V `L`, P ACC, V `env`, V `FST ^mpt`, P ACC, V `phi`, V `dep`, V `CL_NestCtx_hiAt ctx 0`, V `Deltaa`,
       V `CL_Expr_mkAppN (CL_Expr_const (CL_Model_LfpDatum_member ^Dt mm) us) (ds ++ is)`, V `x`, P ACC, P ACC,
       P (gen_tac >> disch_then assume_tac >> conj_tac >- metis_tac[CL_Model_leaves_mkAppN_arg, MEM_APPEND] >> metis_tac[CL_Expr_fvarLeaves_lt_of_wscoped])]
     ACCEPT_TAC);
val CH2h =
  chain CL_Model_monoOn_of_famLe [V `L`, P ACC, V `env`, V `phi`, V `mp`, P (conj_tac >> ACC), V `D`, P ACC, V `mm`, P ACC, V `cv`, V `caps`, P ACC, V `us`, V `dep`, V `CL_NestCtx_hiAt ctx 0`, P ACC,
     V `ds`, V `is`, V `wa`, P ACC, P (first_assum (ACCEPT_TAC o SYM)), P (asm_simp_tac (srw_ss()) []), P ACC, V `dsa0`, P ACC, V `Deltaa`, V `R`, P ACC, P ACC, P ACC,
     P (rpt strip_tac >>
        qpat_assum `!Delta0 R00. CL_Model_HoleRel _ _ _ _ _ [] _ _ _ ==> _` (fn hpos =>
          chain hpos [V `DROP (dep - CL_NestCtx_hiAt ctx 0) Deltaa`, V `CL_Semantics_FrameRel_drop R (dep - CL_NestCtx_hiAt ctx 0)`, P ACC,
                      P (asm_simp_tac (srw_ss() ++ ARITH_ss) [LENGTH_DROP]), P ACC, V `dsa0`, P ACC,
                      V `CL_Model_dropV (dep - CL_NestCtx_hiAt ctx 0) rho`, V `CL_Model_dropV (dep - CL_NestCtx_hiAt ctx 0) rho'`,
                      P (REWRITE_TAC [CL_Semantics_FrameRel_drop_def] >> qexistsl_tac [`rho`,`rho'`] >> asm_simp_tac (srw_ss()) [FUN_EQ_THM, CL_Model_dropV_def]),
                      P ACC, P ACC]
            (fn th => ACCEPT_TAC (CONJUNCT1 th))))]
    ACCEPT_TAC;

(* Lean: ConLeche.Model.contHit_mono  Model_Inductives_PosDerivMono.lean:587 *)
Theorem CL_Model_contHit_mono:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(ctx:CL_NestCtx) (FF:num).
          CL_Model_ContCover L env (SND mp) ctx ==>
          (!(prog:CL_NestHole list) (prog':CL_NestHole list) (dep:num).
             CL_NestCtx_hiAt ctx (LENGTH prog) <= dep ==>
             (!(n:CL_Name) (us:CL_Level list) (ds:CL_Expr list) (is:CL_Expr list) (wa:CL_Term_Term).
                CL_Verify_denote (FST mp) env phi dep (CL_Expr_mkAppN (CL_Expr_const n us) (ds ++ is)) =
                  SOME wa ==>
                (!(Deltaa:CL_Term_Term list) (R:(num -> 'V) -> (num -> 'V) -> bool).
                   CL_Model_CtxOkP L env (FST mp) phi dep Deltaa
                     (CL_Expr_mkAppN (CL_Expr_const n us) (ds ++ is)) ==>
                   CL_Model_Rules_GradedTy L Deltaa wa ==>
                   CL_Model_HoleRel L env (FST mp) phi ctx prog dep Deltaa R ==>
                   (!(isa:CL_Term_Term list).
                      CL_Verify_DenoteSpine (FST mp) env phi dep is isa ==>
                      (!(v:CL_Term_Term). MEM v isa ==> CL_Semantics_ConstOn L R v)) ==>
                   (!(x:CL_Expr).
                      MEM x ds ==>
                      CL_Expr_WScoped (CL_NestCtx_hiAt ctx (LENGTH prog)) x /\ CL_Expr_looseBVarsBounded 0 x) ==>
                   (!(x:CL_Expr). MEM x ds ==> CL_Expr_fvarB x <= CL_NestCtx_hiAt ctx 0) ==>
                   (!(x:CL_Expr). MEM x ds ==> CL_Expr_LeavesBounded x) ==>
                   (!(nI:num) (cty:CL_Expr).
                      CL_nestInstType_CheckM ctx (CL_fueledOps CL_CheckMode_verified FF) env
                        (CL_NestCtx_hiAt ctx (LENGTH prog))
                        (<| cname := n ; lvls := us ; ds := ds |> : CL_NestKey) =
                        CL_Except_ok (nI, cty) ==>
                      LENGTH is = nI ==>
                      (!(grp:(CL_Name # CL_Expr) list).
                         CL_ProgScoped ctx prog' ==>
                         MEM n (MAP (\(x:CL_Name # CL_Expr). FST x) grp) ==>
                         (!(ts:CL_PosTree list).
                            CL_PosD (CL_fueledOps CL_CheckMode_verified FF) env ctx
                              (CL_PosJ_frame prog' us ds grp)
                              ts ==>
                            CL_Model_FrameMono L env mp phi ctx prog' us ds grp ==>
                            CL_Semantics_MonoOn L R wa))))))))
Proof
  CH1 >> CH2a >> CH2b >> CH2c >> CH2d >> CH2e >> CH2f >> CH2g >> CH2h
QED
