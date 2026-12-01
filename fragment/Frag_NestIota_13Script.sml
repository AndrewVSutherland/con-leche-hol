Theory Frag_NestIota_13
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Lib_1 Frag_Lib_2 Frag_Lib_3
  Frag_Lib_4 Frag_Lib_5 Frag_Syntax_1 Frag_Syntax_2 Frag_Interp_1 Frag_Interp_2 Frag_Univ_1 Frag_Univ_2
  Frag_IndLib_1 Frag_LfpSet_1 Frag_Spec_1 Frag_WellDenoted_1 Frag_Access_1 Frag_Access_2 Frag_Env_1
  Frag_Hygiene_1 Frag_Hygiene_2 Frag_Hygiene_3 Frag_EnvModel_1 Frag_Motive_1 Frag_ScopeOfInfer_1 Frag_Tele_1
  Frag_Tele_2 Frag_Tele_3 Frag_Decl_1 Frag_Sound_1 Frag_Sound_2 Frag_Sound_3 Frag_Sound_4 Frag_Sound_5
  Frag_Sound_6 Frag_Sound_7 Frag_Sound_8 Frag_Sound_9 Frag_Sound_10 Frag_Sound_11 Frag_Sound_12 Frag_Sound_13
  Frag_Sound_14 Frag_Sound_15 Frag_Ctx_1 Frag_Ctx_2 Frag_Ctx_3 Frag_GenScope_1 Frag_GenScope_2 Frag_IndCommon_1
  Frag_IndCommon_2 Frag_IndCommon_3 Frag_IndSem_1 Frag_IndSem_2 Frag_IndSem_3 Frag_IndSem_4 Frag_IndSem_5
  Frag_IndSem_6 Frag_IndSem_7 Frag_IndSem_8 Frag_InstallDef_1 Frag_InstallDef_2 Frag_InstallDef_3 Frag_IndRec_1
  Frag_NestRec_1 Frag_NestRec_2 Frag_NestRec_3 Frag_NestRec_4 Frag_NestSem_1 Frag_NestSem_2 Frag_NestSem_3
  Frag_NestSem_4 Frag_NestSem_5 Frag_NestClass_1 Frag_NestClass_2 Frag_Read_1 Frag_Read_2 Frag_Read_3
  Frag_Read_4 Frag_Read_5 Frag_Read_6 Frag_Read_7 Frag_Uniq_1 Frag_InstallRead1_1 Frag_InstallRead2_1
  Frag_InstallRead2_2 Frag_InstallScope_1 Frag_InstallScope_2 Frag_InstallScope_3 Frag_InstallScope_4
  Frag_InstallScope_5 Frag_InstallRead3_1 Frag_InstallRead3_2 Frag_NestRead_1 Frag_NestRead_2 Frag_NestRead_3
  Frag_NestRead_4 Frag_NestRead_5 Frag_NestRead_6 Frag_NestRead_7 Frag_NestRead_8 Frag_InstallInd_1
  Frag_InstallInd_2 Frag_InstallInd_3 Frag_InstallInd_4 Frag_InstallInd_5 Frag_InstallInd_6 Frag_NestScope_1
  Frag_NestScope_2 Frag_NestScope_3 Frag_NestScope_4 Frag_InstallIota_1 Frag_InstallIota_2 Frag_InstallIota_3
  Frag_InstallIota_4 Frag_InstallIota_5 Frag_InstallIota_6 Frag_InstallIota_7 Frag_InstallIota_8 Frag_Install_1
  Frag_BlockModel_1 Frag_BlockModel_2 Frag_BlockModel_3 Frag_BlockModel_4 Frag_InstallNest_1 Frag_InstallNest_2
  Frag_InstallNest_3 Frag_InstallNest_4 Frag_InstallNest_5 Frag_InstallNest_6 Frag_InstallNest_7
  Frag_InstallNest_8 Frag_NestIota_1 Frag_NestIota_2 Frag_NestIota_3 Frag_NestIota_4 Frag_NestIota_5
  Frag_NestIota_6 Frag_NestIota_7 Frag_NestIota_8 Frag_NestIota_9 Frag_NestIota_10 Frag_NestIota_11
  Frag_NestIota_12

Libs
  intLib

(* Specialize alternating quantifiers and premises, discharging each premise
   in the current proof context before moving to the next argument. *)
fun feed tac th qs (asl,w) =
  let fun go th qs =
    if boolSyntax.is_imp (concl th) then
        let val (p,_) = boolSyntax.dest_imp (concl th)
            val h = TAC_PROOF ((asl,p), tac)
                handle HOL_ERR _ => raise Fail ("feed premise: " ^ term_to_string p)
        in go (MP th h) qs end
      else case qs of q::rest => go (BETA_RULE (Q.SPEC q th)) rest | [] => th
    val ty = Type.mk_vartype "'V"
    val th = INST_TYPE (map (fn a => a |-> ty) (type_vars_in_term (concl th))) th
  in assume_tac (go th qs handle Fail s =>
         raise mk_HOL_ERR "Frag_NestIota_13" "feed" s) (asl,w) end;
fun arithmetic (asl,w) =
  let fun numeric t = numSyntax.is_less t orelse numSyntax.is_leq t orelse
        (boolSyntax.is_eq t andalso type_of (lhs t) = numSyntax.num)
  in ACCEPT_TAC (TAC_PROOF ((List.filter numeric asl,w),intLib.ARITH_TAC)) (asl,w) end;
fun known (asl,w) =
  (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE
    (SIMP_TAC (srw_ss()) [] >> first_assum ACCEPT_TAC >> NO_TAC) ORELSE
    (arithmetic >> NO_TAC))) (asl,w);
fun derive th qs = feed known th qs;
fun derive_at th bs qs = derive (Q.INST (map (fn (a,b) => a |-> b) bs) th) qs;
val exact = first_assum ACCEPT_TAC;

(* Lean: Fragment.IndSpec.ihValN_ok  NestIota.lean:2027 *)
Theorem IndSpec_ihValN_ok:
  (IndLib (L : 'V lib) /\ LevelOracle lo) ==>
  !env SS N. Env_Scoped env ==>
  !M. BlockModel L env M ==>
  IndSpec_OkN lo SS N env ==>
  !phi rho us. (LENGTH us = LENGTH (IndSpec_recLparams SS)) ==>
  !c. (!i f. (oEL i c.fields = SOME f) ==> IndSpec_fieldScoped SS env ((LENGTH c.fields - 1) - i) f) ==> !kf.
    MEM kf (CtorSpec_recFields c) ==> !fs minsK mins m1 m' ps. (LENGTH fs = LENGTH c.fields) ==> (LENGTH minsK
    = NestInfo_nK N) ==> (LENGTH mins = IndSpec_n SS) ==> (LENGTH ps = IndSpec_nP SS) ==> FitsVals L M
    (IndSpec_psi SS (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams)) (base L)
    SS.toIndBase.params ps ==> L.Mem m' (interp L (IndSpec_M3N L SS M N) (Level_substVal phi
    (IndSpec_recLparams SS) us) (consList ps rho) (IndSpec_motiveTy SS)) ==> L.Mem m1 (interp L (IndSpec_M3N L
    SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) (cons m' (consList ps rho)) (IndSpec_motiveTy1 SS
    N)) ==> FitsVals L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) (consList [m1;
    m'] (consList ps rho)) (IndSpec_minorsCtxN SS) mins ==> FitsVals L (IndSpec_M3N L SS M N) (Level_substVal
    phi (IndSpec_recLparams SS) us) (consList (mins ++ [m1; m']) (consList ps rho)) (IndSpec_minorsCtxK SS N)
    minsK ==> CtxWD L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) (consList ps rho)
    (IndSpec_fieldCtx SS c.fields) ==> IndSpec_FitsFields L SS M (MAP (Level_substVal phi (IndSpec_recLparams
    SS) us) SS.toIndBase.lparams) (IndSpec_Fam L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us)
    SS.toIndBase.lparams) ps) ps c.fields fs ==> (WellDenoted L (IndSpec_M3N L SS M N) (Level_substVal phi
    (IndSpec_recLparams SS) us) (consList fs (consList ((minsK ++ mins) ++ [m1; m']) (consList ps rho)))
    (IndSpec_ihValN SS N (LENGTH c.fields) (FST kf) (SND kf)) /\ (IndSpec_IhTypedN L SS M (MAP (Level_substVal
    phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) ps <| m := m'; m1 := m1; mins := mins; minsK :=
    minsK |> fs kf (interp L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) (consList
    fs (consList ((minsK ++ mins) ++ [m1; m']) (consList ps rho))) (IndSpec_ihValN SS N (LENGTH c.fields) (FST
    kf) (SND kf))) /\ (~(IndSpec_qv SS (Level_substVal phi (IndSpec_recLparams SS) us)) ==> (interp L
    (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) (consList fs (consList ((minsK ++
    mins) ++ [m1; m']) (consList ps rho))) (IndSpec_ihValN SS N (LENGTH c.fields) (FST kf) (SND kf)) =
    IndSpec_ihSemN L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) N ps <| m
    := m'; m1 := m1; mins := mins; minsK := minsK |> fs kf))))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> disch_tac >>
  rpt gen_tac >> rpt disch_tac >>
  rpt gen_tac >> disch_tac >>
  rpt gen_tac >> disch_tac >>
  rpt gen_tac >> disch_tac >>
  rpt gen_tac >> rpt disch_tac >>
  ‘SetLib L’ by fs[IndLib_def, UnivLib_def] >>
  PairCases_on ‘kf’ >>
  derive mem_recFields [‘c’, ‘(kf0,kf1)’] >>
  qpat_x_assum ‘_ /\ FST _ < _ /\ _’ (strip_assume_tac o SIMP_RULE (srw_ss()) []) >>
  derive IndSpec_OkN_nest [] >>
  derive_at IndSpec_FitsFields_get
    [(‘ls’,‘(MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams)’),(‘WW’,‘IndSpec_Fam L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams)
      ps’),(‘fields’,‘c.fields’)]
    [‘kf0’,‘kf1’] >>
  (Cases_on ‘kf1’
  >- fs[Field_isRec_def]
  >- (

    (* Read the field type in the base model. *)
    rename1 ‘Field_reflexive tele es’ >>
    ‘kf0 <= (LENGTH c.fields)’ by arithmetic >>
    ‘IndSpec_fieldScoped SS env kf0 (Field_reflexive tele es)’ by (
          ‘(LENGTH c.fields) - 1 - ((LENGTH c.fields) - 1 - kf0) = kf0’ by arithmetic >>
          qpat_assum ‘!i f. oEL i c.fields = SOME f ==> _’
          (fn th => derive th [‘(LENGTH c.fields) - 1 - kf0’,‘Field_reflexive tele es’]) >>
          qpat_x_assum ‘(LENGTH c.fields) - 1 - ((LENGTH c.fields) - 1 - kf0) = kf0’
            (fn eq => first_assum (fn th => ACCEPT_TAC (PURE_REWRITE_RULE [eq] th)))) >>
    qpat_x_assum ‘IndSpec_fieldScoped SS env kf0 (Field_reflexive _ _)’
      (strip_assume_tac o REWRITE_RULE [IndSpec_fieldScoped_def]) >>
    ‘LENGTH ((minsK ++ mins) ++ [m1;m']) = (IndSpec_oN SS N)’ by (simp[IndSpec_oN_def] >> arithmetic) >>

    ‘DROP ((LENGTH c.fields) - kf0) fs = (IndSpec_earlier fs kf0)’ by (qpat_x_assum ‘LENGTH fs = (LENGTH c.fields)’ (fn th => PURE_REWRITE_TAC [IndSpec_earlier_def,th] >> REFL_TAC)) >>

    ‘LENGTH (IndSpec_earlier fs kf0) = kf0’ by (PURE_REWRITE_TAC [IndSpec_earlier_def,LENGTH_DROP] >> arithmetic) >>

    ‘(consList fs (consList ((minsK ++ mins) ++ [m1;m']) (consList ps rho))) ((LENGTH c.fields) - 1
      - kf0) = (IndSpec_fieldVal L fs kf0)’ by (
      derive_at IndSpec_consList_getD [(‘i’,‘(LENGTH c.fields) - 1 - kf0’),(‘vs’,‘fs’),(‘rho’,‘consList ((minsK ++ mins) ++ [m1;m']) (consList ps rho)’)] [] >>
      fs[IndSpec_fieldVal_def]) >>

    derive IndSpec_reader3N [‘(Level_substVal phi (IndSpec_recLparams SS) us)’] >>
    qpat_x_assum ‘IndSpec_Reader2 _ _ _ _ _ _ _’
      (strip_assume_tac o REWRITE_RULE [IndSpec_Reader2_def]) >>
    derive IndSpec_nestFit [‘(Level_substVal phi (IndSpec_recLparams SS) us)’] >>
    derive IndSpec_OkN_scoped [] >>

    derive_at IndSpec_Reader_fits_fieldCtx
      [(‘M'’,‘(IndSpec_M3N L SS M N)’),(‘phi’,‘(Level_substVal phi (IndSpec_recLparams SS) us)’),(‘phi'’,‘(Level_substVal phi (IndSpec_recLparams SS) us)’),(‘FF’,‘IndSpec_Fam L SS M’),
       (‘fields’,‘c.fields’),(‘vs’,‘fs’)] [] >>
    qpat_x_assum ‘_ /\ (IndSpec_FitsFields _ _ _ _ _ _ _ _ ==> _)’
      (fn th => derive (CONJUNCT2 th) [‘kf0’,‘Field_reflexive tele es’]) >>

    derive IndSpec_wd_fieldDomN
      [‘env’,‘SS’,‘N’,‘M’,‘(Level_substVal phi (IndSpec_recLparams SS) us)’,‘rho’,‘c’,‘ps’,‘fs’,‘kf0’,‘Field_reflexive tele es’] >>
    qpat_x_assum ‘WellDenoted _ _ _ _ (IndSpec_fieldDom _ _ _)’
      (strip_assume_tac o SIMP_RULE (srw_ss()) [ASSUME “SetLib (L:'V lib)”,IndSpec_fieldDom_def, WellDenoted_mkPis]) >>
    derive_at IndSpec_Reader_agree_tele
      [(‘M'’,‘(IndSpec_M3N L SS M N)’),(‘phi’,‘(Level_substVal phi (IndSpec_recLparams SS) us)’),(‘phi'’,‘(Level_substVal phi (IndSpec_recLparams SS) us)’),(‘FF’,‘IndSpec_Fam L SS M’),
       (‘vs’,‘(IndSpec_earlier fs kf0)’),(‘k’,‘kf0’)] [] >>
    (* Transport the telescope to the extended context. *)
    derive_at CtxWD_liftCtx_atCtx []
      [‘L’,‘(IndSpec_M3N L SS M N)’,‘(Level_substVal phi (IndSpec_recLparams SS) us)’,‘(LENGTH c.fields)’,‘kf0’,‘0’,‘(IndSpec_oN SS N)’,‘[]’,‘fs’,‘((minsK ++ mins) ++ [m1;m'])’,‘ps’,‘rho’,‘tele’] >>
    ‘CtxWD L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) (consList fs
      (consList ((minsK ++ mins) ++ [m1;m']) (consList ps rho))) (Expr_liftCtx (\t TT.
      Expr_atCtx (LENGTH c.fields) kf0 0 (IndSpec_oN SS N) t TT) tele)’ by fs[consList_nil] >>
    ‘!ys. FitsVals L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us)
      (consList fs (consList ((minsK ++ mins) ++ [m1;m']) (consList ps rho))) (Expr_liftCtx (\t
      TT. Expr_atCtx (LENGTH c.fields) kf0 0 (IndSpec_oN SS N) t TT) tele) ys <=> FitsVals L M
      (IndSpec_psi SS (MAP (Level_substVal phi (IndSpec_recLparams SS) us)
      SS.toIndBase.lparams)) (consList (IndSpec_earlier fs kf0) (envP L ps)) tele ys’ by (
      gen_tac >> derive FitsVals_liftCtx_atCtx
        [‘(IndSpec_M3N L SS M N)’,‘(Level_substVal phi (IndSpec_recLparams SS) us)’,‘(LENGTH c.fields)’,‘kf0’,‘0’,‘(IndSpec_oN SS N)’,‘[]’,‘fs’,‘((minsK ++ mins) ++ [m1;m'])’,‘ps’,‘rho’,‘tele’,‘ys’] >>
      derive_at FitsVals_congr2
        [(‘M’,‘(IndSpec_M3N L SS M N)’),(‘M'’,‘M’),(‘phi’,‘(Level_substVal phi (IndSpec_recLparams SS) us)’),(‘phi'’,‘(IndSpec_psi SS (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams))’),
         (‘rho’,‘(consList (IndSpec_earlier fs kf0) (consList ps rho))’),(‘rho'’,‘(consList (IndSpec_earlier fs kf0) (envP L ps))’),(‘Gamma’,‘tele’),(‘vs’,‘ys’)] [] >>
      fs[consList_nil]) >>
    derive_at CtxWD_ty [(‘L’,‘L’)] [‘(IndSpec_M3N L SS M N)’,‘(Level_substVal phi (IndSpec_recLparams SS) us)’,‘(consList (IndSpec_earlier fs kf0) (consList ps rho))’,‘tele’] >>
    derive_at CtxAgree_ty
      [(‘M’,‘(IndSpec_M3N L SS M N)’),(‘M'’,‘M’),(‘phi’,‘(Level_substVal phi (IndSpec_recLparams SS) us)’),(‘phi'’,‘(IndSpec_psi SS (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams))’),
       (‘rho’,‘(consList (IndSpec_earlier fs kf0) (consList ps rho))’),(‘rho'’,‘(consList (IndSpec_earlier fs kf0) (envP L ps))’),(‘Gamma’,‘tele’)] [] >>
    (* Pointwise, the lambda body is a well-denoted recursive call. *)
    ‘!ys. FitsVals L M (IndSpec_psi SS (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams)) (consList (IndSpec_earlier fs kf0) (envP L ps)) tele ys ==>
      WellDenoted L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) (consList ys (consList fs (consList ((minsK ++ mins) ++ [m1;m']) (consList ps rho)))) (Expr_mkAppN (Expr_const SS.toIndBase.recName (IndSpec_recLvls SS)) ((Expr_varsAt ((LENGTH (tele:Expr list)) + (LENGTH c.fields) + (IndSpec_oN SS N)) (IndSpec_nP SS) ++ Expr_varsAt ((LENGTH (tele:Expr list)) + (LENGTH c.fields)) (IndSpec_oN SS N)) ++ MAP (Expr_atCtx (LENGTH c.fields) kf0 0 (IndSpec_oN SS N) (LENGTH (tele:Expr list))) es ++ [(Expr_mkAppN (Expr_bvar ((LENGTH (tele:Expr list)) + (LENGTH c.fields) - 1 - kf0)) (Expr_varsAt 0 (LENGTH (tele:Expr list))))])) /\
      L.Mem (interp L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) (consList ys (consList fs (consList ((minsK ++ mins) ++ [m1;m']) (consList ps rho)))) (Expr_mkAppN (Expr_const SS.toIndBase.recName (IndSpec_recLvls SS)) ((Expr_varsAt ((LENGTH (tele:Expr list)) + (LENGTH c.fields) + (IndSpec_oN SS N)) (IndSpec_nP SS) ++ Expr_varsAt ((LENGTH (tele:Expr list)) + (LENGTH c.fields)) (IndSpec_oN SS N)) ++ MAP (Expr_atCtx (LENGTH c.fields) kf0 0 (IndSpec_oN SS N) (LENGTH (tele:Expr list))) es ++ [(Expr_mkAppN (Expr_bvar ((LENGTH (tele:Expr list)) + (LENGTH c.fields) - 1 - kf0)) (Expr_varsAt 0 (LENGTH (tele:Expr list))))])))
        (appList L m' (REVERSE (IndSpec_idxVals L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) (consList ys (consList (IndSpec_earlier fs kf0) (envP L ps))) es) ++ [(appList L (IndSpec_fieldVal L fs kf0) (REVERSE ys))])) /\
      SetLib_IsTy L (appList L m' (REVERSE (IndSpec_idxVals L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) (consList ys (consList (IndSpec_earlier fs kf0) (envP L ps))) es) ++ [(appList L (IndSpec_fieldVal L fs kf0) (REVERSE ys))])) /\
      (~IndSpec_qv SS (Level_substVal phi (IndSpec_recLparams SS) us) ==> interp L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) (consList ys (consList fs (consList ((minsK ++ mins) ++ [m1;m']) (consList ps rho)))) (Expr_mkAppN (Expr_const SS.toIndBase.recName (IndSpec_recLvls SS)) ((Expr_varsAt ((LENGTH (tele:Expr list)) + (LENGTH c.fields) + (IndSpec_oN SS N)) (IndSpec_nP SS) ++ Expr_varsAt ((LENGTH (tele:Expr list)) + (LENGTH c.fields)) (IndSpec_oN SS N)) ++ MAP (Expr_atCtx (LENGTH c.fields) kf0 0 (IndSpec_oN SS N) (LENGTH (tele:Expr list))) es ++ [(Expr_mkAppN (Expr_bvar ((LENGTH (tele:Expr list)) + (LENGTH c.fields) - 1 - kf0)) (Expr_varsAt 0 (LENGTH (tele:Expr list))))])) =
        IndSpec_recSemN L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) N ps <|m := m'; m1 := m1; mins := mins; minsK := minsK|> (IndSpec_idxVals L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) (consList ys (consList (IndSpec_earlier fs kf0) (envP L ps))) es) (appList L (IndSpec_fieldVal L fs kf0) (REVERSE ys)))’ by (
      gen_tac >> disch_tac >>
      derive FitsVals_length [‘M’,‘(IndSpec_psi SS (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams))’,‘(consList (IndSpec_earlier fs kf0) (envP L ps))’,‘tele’,‘ys’] >>

      derive_at readEnv_consList [(‘vs’,‘ys’),(‘n’,‘(LENGTH (tele:Expr list))’)] [‘(consList fs (consList ((minsK ++ mins) ++ [m1;m']) (consList ps rho)))’] >>
      ‘(LENGTH (tele:Expr list)) + (LENGTH c.fields) - 1 - kf0 = ((LENGTH c.fields) - 1 - kf0) +
      LENGTH ys’ by arithmetic >>

      ‘interp L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) (consList ys
      (consList fs (consList ((minsK ++ mins) ++ [m1;m']) (consList ps rho)))) (Expr_bvar
      ((LENGTH (tele:Expr list)) + (LENGTH c.fields) - 1 - kf0)) = (IndSpec_fieldVal L fs kf0)’ by (
        derive interp_bvar [‘L’,‘(IndSpec_M3N L SS M N)’,‘(Level_substVal phi (IndSpec_recLparams SS) us)’,‘consList ys (consList fs (consList ((minsK ++ mins) ++ [m1;m']) (consList ps rho)))’,‘(LENGTH (tele:Expr list)) + (LENGTH c.fields) - 1 - kf0’] >>
        pop_assum (fn th => PURE_REWRITE_TAC [th]) >>
        qpat_x_assum ‘(LENGTH (tele:Expr list)) + (LENGTH c.fields) - 1 - kf0 = ((LENGTH c.fields) - 1 - kf0) +
      LENGTH ys’
          (fn th => PURE_REWRITE_TAC [th,consList_ge]) >> exact) >>

      ‘MAP (interp L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) (consList
      ys (consList fs (consList ((minsK ++ mins) ++ [m1;m']) (consList ps rho))))) (Expr_varsAt
      0 (LENGTH (tele:Expr list))) = REVERSE ys’ by
        simp[interp_varsAt,shiftE_zero_zero] >>

      ‘interp L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) (consList ys
      (consList fs (consList ((minsK ++ mins) ++ [m1;m']) (consList ps rho)))) (Expr_mkAppN
      (Expr_bvar ((LENGTH (tele:Expr list)) + (LENGTH c.fields) - 1 - kf0)) (Expr_varsAt 0
      (LENGTH (tele:Expr list)))) = (appList L (IndSpec_fieldVal L fs kf0) (REVERSE ys))’ by (simp[interp_mkAppN_appList]) >>
      qpat_x_assum ‘L.Mem _ (IndSpec_fieldSet _ _ _ _ _ _ _ _)’
        (assume_tac o REWRITE_RULE [IndSpec_fieldSet_def]) >>

      ‘SpineOk L (IndSpec_fieldVal L fs kf0) (REVERSE ys)’ by (
        derive_at spineOk_of_piCtx [(‘phi’,‘(IndSpec_psi SS (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams))’),(‘rho’,‘(consList (IndSpec_earlier fs kf0) (envP L ps))’),(‘Gamma’,‘tele’),
          (‘GG’,‘(\r. IndSpec_reflBody L SS (MAP (Level_substVal phi (IndSpec_recLparams SS) us)
      SS.toIndBase.lparams) tele (IndSpec_Fam L SS M (MAP (Level_substVal phi
      (IndSpec_recLparams SS) us) SS.toIndBase.lparams) ps (IndSpec_idxVals L SS M (MAP
      (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) r es)))’),(‘f’,‘(IndSpec_fieldVal L fs kf0)’),(‘vs’,‘ys’)] [] >> exact) >>
      ‘WellDenoted L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) (consList
      ys (consList fs (consList ((minsK ++ mins) ++ [m1;m']) (consList ps rho)))) (Expr_mkAppN
      (Expr_bvar ((LENGTH (tele:Expr list)) + (LENGTH c.fields) - 1 - kf0)) (Expr_varsAt 0
      (LENGTH (tele:Expr list))))’ by (
        irule WellDenoted_mkAppN_of_spineOk >> simp[WellDenoted_bvar] >>
        gen_tac >> disch_tac >>
        derive Expr_wd_of_mem_varsAt [‘L’,‘(IndSpec_M3N L SS M N)’,‘(Level_substVal phi (IndSpec_recLparams SS) us)’,‘consList ys (consList fs (consList ((minsK ++ mins) ++ [m1;m']) (consList ps rho)))’,‘0’,‘(LENGTH (tele:Expr list))’,‘a’] >> exact) >>

      ‘L.Mem (appList L (IndSpec_fieldVal L fs kf0) (REVERSE ys)) (IndSpec_Fam L SS M (MAP
      (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) ps (IndSpec_idxVals
      L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams)
      (consList ys (consList (IndSpec_earlier fs kf0) (envP L ps))) es))’ by (
        derive IndSpec_reflBody_sub [‘SS’,‘(MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams)’,‘tele’,‘IndSpec_Fam L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams)
      ps (IndSpec_idxVals L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us)
      SS.toIndBase.lparams) (consList ys (consList (IndSpec_earlier fs kf0) (envP L ps))) es)’] >>
        derive appList_mem_of_piCtx [‘M’,‘(IndSpec_psi SS (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams))’,‘(consList (IndSpec_earlier fs kf0) (envP L ps))’,‘tele’,‘(\r. IndSpec_reflBody L SS (MAP (Level_substVal phi (IndSpec_recLparams SS) us)
      SS.toIndBase.lparams) tele (IndSpec_Fam L SS M (MAP (Level_substVal phi
      (IndSpec_recLparams SS) us) SS.toIndBase.lparams) ps (IndSpec_idxVals L SS M (MAP
      (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) r es)))’,‘(IndSpec_fieldVal L fs kf0)’,‘ys’] >>
        qpat_x_assum ‘SetLib_Sub _ _ _’
          (fn th => derive (REWRITE_RULE [SetLib_Sub_def] th) [‘(appList L (IndSpec_fieldVal L fs kf0) (REVERSE ys))’]) >> exact) >>
      ‘FitsVals L M (IndSpec_psi SS (MAP (Level_substVal phi (IndSpec_recLparams SS) us)
      SS.toIndBase.lparams)) (envP L ps) SS.toIndBase.indices (IndSpec_idxVals L SS M (MAP
      (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams) (consList ys
      (consList (IndSpec_earlier fs kf0) (envP L ps))) es)’ by
        (qpat_assum ‘IndSpec_IdxFitAt _ _ _ _ _ _ _’
          (fn th => derive (REWRITE_RULE [IndSpec_IdxFitAt_def] th) [‘ys’]) >> exact) >>
      ‘FitsVals L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) (consList
      (IndSpec_earlier fs kf0) (consList ps rho)) tele ys’ by (
        derive_at FitsVals_congr2
          [(‘M’,‘(IndSpec_M3N L SS M N)’),(‘M'’,‘M’),(‘phi’,‘(Level_substVal phi (IndSpec_recLparams SS) us)’),(‘phi'’,‘(IndSpec_psi SS (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams))’),
           (‘rho’,‘(consList (IndSpec_earlier fs kf0) (consList ps rho))’),(‘rho'’,‘(consList (IndSpec_earlier fs kf0) (envP L ps))’),(‘Gamma’,‘tele’),(‘vs’,‘ys’)] [] >> fs[]) >>

      ‘!e. MEM e es ==> WellDenoted L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams
      SS) us) (consList ys (consList (IndSpec_earlier fs kf0) (consList ps rho))) e’ by (
        qpat_x_assum ‘!vs. FitsVals _ _ _ _ _ vs ==> _’ (qspecl_then [‘ys’] mp_tac) >>
        simp[IndSpec_famAt_def] >> strip_tac >>
        drule_all WellDenoted_mkAppN' >> simp[MEM_APPEND]) >>
      ‘SetLib_IsTy L (appList L m' (REVERSE (IndSpec_idxVals L SS M (MAP (Level_substVal phi
      (IndSpec_recLparams SS) us) SS.toIndBase.lparams) (consList ys (consList (IndSpec_earlier
      fs kf0) (envP L ps))) es) ++ [(appList L (IndSpec_fieldVal L fs kf0) (REVERSE ys))]))’ by (
        derive_at IndSpec_Reader_motiveOk_of_mem
          [(‘M'’,‘(IndSpec_M3N L SS M N)’),(‘phi’,‘(Level_substVal phi (IndSpec_recLparams SS) us)’),(‘phi'’,‘(Level_substVal phi (IndSpec_recLparams SS) us)’),(‘FF’,‘IndSpec_Fam L SS M’),(‘m’,‘m'’)]
          [‘(IndSpec_idxVals L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS) us)
      SS.toIndBase.lparams) (consList ys (consList (IndSpec_earlier fs kf0) (envP L ps))) es)’,‘(appList L (IndSpec_fieldVal L fs kf0) (REVERSE ys))’] >>
        derive SetLib_IsTy_of_mem_typeU [‘L’,‘Level_eval (Level_substVal phi (IndSpec_recLparams SS) us) (IndSpec_ell SS)’,‘appList L m' (REVERSE (IndSpec_idxVals L SS M (MAP (Level_substVal phi (IndSpec_recLparams SS)
      us) SS.toIndBase.lparams) (consList ys (consList (IndSpec_earlier fs kf0) (envP L ps)))
      es) ++ [(appList L (IndSpec_fieldVal L fs kf0) (REVERSE ys))])’] >> exact) >>

      derive IndSpec_recCall_okN
        [‘env’,‘SS’,‘N’,‘M’,‘phi’,‘rho’,‘us’,‘c’,‘kf0’,‘(LENGTH (tele:Expr list))’,‘es’,‘ys’,‘fs’,‘minsK’,‘mins’,‘m1’,‘m'’,‘ps’,‘(Expr_mkAppN (Expr_bvar ((LENGTH (tele:Expr list)) + (LENGTH c.fields) - 1 - kf0)) (Expr_varsAt
      0 (LENGTH (tele:Expr list))))’,‘(appList L (IndSpec_fieldVal L fs kf0) (REVERSE ys))’] >>
      pop_assum strip_assume_tac >> rpt conj_tac >> exact) >>

    (* Lift the pointwise facts back to the lambda. *)
    SIMP_TAC bool_ss [FST,SND,LET_THM,IndSpec_ihValN_def, IndSpec_IhTypedN_def, IndSpec_ihSemN_def] >>
    conj_tac
    >- (irule WellDenoted_mkLams >> rpt conj_tac >> TRY exact >>
        gen_tac >> disch_tac >> rename1 ‘FitsVals L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) (consList fs
      (consList ((minsK ++ mins) ++ [m1;m']) (consList ps rho))) (Expr_liftCtx (\t TT.
      Expr_atCtx (LENGTH c.fields) kf0 0 (IndSpec_oN SS N) t TT) tele) ys’ >>
        qpat_assum ‘!ys. FitsVals _ _ _ _ _ ys <=> FitsVals _ _ _ _ _ ys’
          (qspec_then ‘ys’ (fn eq => first_assum (fn th => assume_tac (EQ_MP eq th)))) >>
        qpat_x_assum ‘!ys. FitsVals _ M _ _ _ ys ==> WellDenoted _ _ _ _ _ /\ _’
          (fn th => derive th [‘ys’]) >> pop_assum strip_assume_tac >> exact) >>

    derive interp_mkLams [‘(IndSpec_M3N L SS M N)’,‘(Level_substVal phi (IndSpec_recLparams SS) us)’,‘(Expr_liftCtx (\t TT. Expr_atCtx (LENGTH c.fields) kf0 0 (IndSpec_oN SS N) t TT) tele)’,‘(Expr_mkAppN (Expr_const SS.toIndBase.recName (IndSpec_recLvls SS)) ((Expr_varsAt ((LENGTH
      (tele:Expr list)) + (LENGTH c.fields) + (IndSpec_oN SS N)) (IndSpec_nP SS) ++ Expr_varsAt
      ((LENGTH (tele:Expr list)) + (LENGTH c.fields)) (IndSpec_oN SS N)) ++ MAP (Expr_atCtx
      (LENGTH c.fields) kf0 0 (IndSpec_oN SS N) (LENGTH (tele:Expr list))) es ++ [(Expr_mkAppN
      (Expr_bvar ((LENGTH (tele:Expr list)) + (LENGTH c.fields) - 1 - kf0)) (Expr_varsAt 0
      (LENGTH (tele:Expr list))))]))’,‘(consList fs (consList ((minsK ++ mins) ++ [m1;m']) (consList ps rho)))’] >>
    pop_assum (fn th => PURE_REWRITE_TAC [th]) >>
    derive_at IndSpec_Reader_lamCtx_liftCtx_atCtx
      [(‘M'’,‘(IndSpec_M3N L SS M N)’),(‘phi’,‘(Level_substVal phi (IndSpec_recLparams SS) us)’),(‘phi'’,‘(Level_substVal phi (IndSpec_recLparams SS) us)’),(‘FF’,‘IndSpec_Fam L SS M’)]
      [‘(LENGTH c.fields)’,‘kf0’,‘0’,‘(IndSpec_oN SS N)’,‘[]’,‘fs’,‘((minsK ++ mins) ++ [m1;m'])’,‘ps’,‘rho’,‘tele’,
       ‘\r. interp L (IndSpec_M3N L SS M N) (Level_substVal phi (IndSpec_recLparams SS) us) r
      (Expr_mkAppN (Expr_const SS.toIndBase.recName (IndSpec_recLvls SS)) ((Expr_varsAt ((LENGTH
      (tele:Expr list)) + (LENGTH c.fields) + (IndSpec_oN SS N)) (IndSpec_nP SS) ++ Expr_varsAt
      ((LENGTH (tele:Expr list)) + (LENGTH c.fields)) (IndSpec_oN SS N)) ++ MAP (Expr_atCtx
      (LENGTH c.fields) kf0 0 (IndSpec_oN SS N) (LENGTH (tele:Expr list))) es ++ [(Expr_mkAppN
      (Expr_bvar ((LENGTH (tele:Expr list)) + (LENGTH c.fields) - 1 - kf0)) (Expr_varsAt 0
      (LENGTH (tele:Expr list))))]))’] >>
    qpat_assum ‘DROP ((LENGTH c.fields) - kf0) fs = (IndSpec_earlier fs kf0)’
      (fn eq => pop_assum (fn th => PURE_REWRITE_TAC [PURE_REWRITE_RULE [consList_nil,eq] th])) >>
    SIMP_TAC (srw_ss()) [] >>

    conj_tac
    >- ((irule lamCtx_mem_piCtx) >> rpt conj_tac >> TRY exact >> gen_tac >> disch_tac >>
        BETA_TAC >>
        rename1 ‘FitsVals L M (IndSpec_psi SS (MAP (Level_substVal phi (IndSpec_recLparams SS) us)
      SS.toIndBase.lparams)) (consList (IndSpec_earlier fs kf0) (envP L ps)) tele ys’ >>
        derive FitsVals_length [‘M’,‘(IndSpec_psi SS (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams))’,‘(consList (IndSpec_earlier fs kf0) (envP L ps))’,‘tele’,‘ys’] >>
        derive_at readEnv_consList [(‘vs’,‘ys’),(‘n’,‘(LENGTH (tele:Expr list))’)] [‘(consList (IndSpec_earlier fs kf0) (envP L ps))’] >>
        pop_assum (fn th => PURE_REWRITE_TAC [th]) >>
        qpat_x_assum ‘!ys. FitsVals _ M _ _ _ ys ==> WellDenoted _ _ _ _ _ /\ _’
          (fn th => derive th [‘ys’]) >> pop_assum strip_assume_tac >> exact) >>

    disch_tac >> (irule lamCtx_congr) >> rpt conj_tac >> TRY exact >> gen_tac >> disch_tac >>
    BETA_TAC >>
    rename1 ‘FitsVals L M (IndSpec_psi SS (MAP (Level_substVal phi (IndSpec_recLparams SS) us)
      SS.toIndBase.lparams)) (consList (IndSpec_earlier fs kf0) (envP L ps)) tele ys’ >>
    derive FitsVals_length [‘M’,‘(IndSpec_psi SS (MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams))’,‘(consList (IndSpec_earlier fs kf0) (envP L ps))’,‘tele’,‘ys’] >>
    derive_at readEnv_consList [(‘vs’,‘ys’),(‘n’,‘(LENGTH (tele:Expr list))’)] [‘(consList (IndSpec_earlier fs kf0) (envP L ps))’] >>
    pop_assum (fn th => PURE_REWRITE_TAC [th]) >>
    qpat_x_assum ‘!ys. FitsVals _ M _ _ _ ys ==> WellDenoted _ _ _ _ _ /\ _’
      (fn th => derive th [‘ys’]) >> pop_assum strip_assume_tac >> (first_assum match_mp_tac) >> exact)
  >- (
    derive_at IndSpec_fieldSet_container_Fam [(‘ls’,‘(MAP (Level_substVal phi (IndSpec_recLparams SS) us) SS.toIndBase.lparams)’)] [‘ps’,‘(IndSpec_earlier fs kf0)’] >>
    pop_assum (fn eq =>
      qpat_x_assum ‘L.Mem _ (IndSpec_fieldSet _ _ _ _ _ _ _ Field_container)’
        (assume_tac o PURE_REWRITE_RULE [eq])) >>
    derive IndSpec_rec1Call_ok [‘env’,‘SS’,‘N’,‘M’,‘phi’,‘rho’,‘us’,‘(LENGTH c.fields)’,‘kf0’,‘fs’,‘minsK’,‘mins’,‘m1’,‘m'’,‘ps’] >>
    SIMP_TAC (srw_ss()) [IndSpec_ihValN_def, IndSpec_IhTypedN_def, IndSpec_ihSemN_def] >>
    pop_assum (ACCEPT_TAC o SIMP_RULE (srw_ss()) [])))
QED
