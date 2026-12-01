Theory Frag_InstallDef_1
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Lib_1 Frag_Lib_2 Frag_Lib_3
  Frag_Lib_4 Frag_Lib_5 Frag_Syntax_1 Frag_Syntax_2 Frag_Interp_1 Frag_Interp_2 Frag_Univ_1 Frag_Univ_2
  Frag_IndLib_1 Frag_Spec_1 Frag_WellDenoted_1 Frag_Env_1 Frag_Hygiene_1 Frag_Hygiene_2 Frag_Hygiene_3
  Frag_EnvModel_1 Frag_Motive_1 Frag_ScopeOfInfer_1 Frag_Tele_1 Frag_Tele_2 Frag_Tele_3 Frag_Decl_1
  Frag_Sound_1 Frag_Sound_2 Frag_Sound_3 Frag_Sound_4 Frag_Sound_5 Frag_Sound_6 Frag_Sound_7 Frag_Sound_8
  Frag_Sound_9 Frag_Sound_10 Frag_Sound_11 Frag_Sound_12 Frag_Sound_13 Frag_Sound_14 Frag_Sound_15
  Frag_IndCommon_1 Frag_IndCommon_2 Frag_IndCommon_3

(* Lean: Fragment.Env.find?_add_self  InstallDef.lean:48 *)
Theorem Env_findQ_add_self:
  !env c ci. Env_findQ (Env_add env c ci) c = SOME ci
Proof
  simp[Env_findQ_def,Env_add_def,ALOOKUP_def]
QED

(* Lean: Fragment.Env.find?_add_of_ne  InstallDef.lean:53 *)
Theorem Env_findQ_add_of_ne:
  !env n c ci. n <> c ==> Env_findQ (Env_add env c ci) n = Env_findQ env n
Proof
  rw[Env_findQ_def,Env_add_def,ALOOKUP_def]
QED

(* Lean: Fragment.Env.isSome_find?_add  InstallDef.lean:58 *)
Theorem Env_isSome_findQ_add:
  !env n. IS_SOME (Env_findQ env n) ==>
    !c ci. IS_SOME (Env_findQ (Env_add env c ci) n)
Proof
  rpt strip_tac >> Cases_on `n = c` >>
  fs[Env_findQ_add_self,Env_findQ_add_of_ne]
QED

(* Lean: Fragment.Env.ne_of_isSome_find?  InstallDef.lean:66 *)
Theorem Env_ne_of_isSome_findQ:
  !env n c. IS_SOME (Env_findQ env n) ==> Env_findQ env c = NONE ==> n <> c
Proof
  rpt strip_tac >> fs[]
QED

(* Lean: Fragment.Expr.Scoped.add  InstallDef.lean:77 *)
Theorem Expr_Scoped_add:
  !env ps k e. Expr_Scoped env ps k e ==>
    !c ci. Expr_Scoped (Env_add env c ci) ps k e
Proof
  rw[Expr_Scoped_def] >> metis_tac[Env_isSome_findQ_add]
QED

(* Lean: Fragment.Env.Scoped  InstallDef.lean:84 *)
Definition Env_Scoped_def:
  Env_Scoped env <=>
    !c ci. Env_findQ env c = SOME ci ==>
      Expr_Scoped env ci.lparams 0 ci.type /\
      (!v. ConstInfo_valueQ ci = SOME v ==> Expr_Scoped env ci.lparams 0 v) /\
      (!nP nM nMin nI rules. ci.kind = ConstKind_recursor nP nM nMin nI rules ==>
        !rl. MEM rl rules ==>
          Expr_Scoped env ci.lparams 0 rl.rhs /\ IS_SOME (Env_findQ env rl.ctor))
End

(* Lean: Fragment.Env.Scoped.empty  InstallDef.lean:95 *)
Theorem Env_Scoped_empty:
  Env_Scoped Env_empty
Proof
  simp[Env_Scoped_def,Env_findQ_def,Env_empty_def,ALOOKUP_def]
QED

(* Lean: Fragment.Env.Scoped.add  InstallDef.lean:98 *)
Theorem Env_Scoped_add:
  !env c ci. Env_Scoped env ==> Env_findQ env c = NONE ==>
    Expr_Scoped env ci.lparams 0 ci.type ==>
    (!v. ConstInfo_valueQ ci = SOME v ==> Expr_Scoped env ci.lparams 0 v) ==>
    (!nP nM nMin nI rules. ci.kind = ConstKind_recursor nP nM nMin nI rules ==>
      !rl. MEM rl rules ==>
        Expr_Scoped (Env_add env c ci) ci.lparams 0 rl.rhs /\
        IS_SOME (Env_findQ (Env_add env c ci) rl.ctor)) ==>
    Env_Scoped (Env_add env c ci)
Proof
  simp[Env_Scoped_def] >> rpt (GEN_TAC ORELSE DISCH_TAC) >>
  rename1 `Env_findQ (Env_add env c ci) n = SOME cj` >>
  Cases_on `n = c` >> fs[Env_findQ_add_self,Env_findQ_add_of_ne]
  >- metis_tac[Expr_Scoped_add] >>
  qpat_x_assum `!x y. Env_findQ env x = SOME y ==> _`
    (qspecl_then [`n`,`cj`] mp_tac) >>
  simp[] >> rpt strip_tac >> metis_tac[Expr_Scoped_add,Env_isSome_findQ_add]
QED

(* Lean: Fragment.TeleFitV_congr_model  InstallDef.lean:125 *)
Theorem TeleFitV_congr_model:
  !(L : 'V lib) M M' phi rho TT vs. IndLib L ==>
    (!c. MEM c (Expr_consts TT) ==> !ls. M c ls = M' c ls) ==>
    (TeleFitV L M phi rho TT vs <=> TeleFitV L M' phi rho TT vs)
Proof
  rpt gen_tac >> disch_tac >> qid_spec_tac `TT` >> qid_spec_tac `rho` >>
  Induct_on `vs` >> simp[TeleFitV_def] >>
  rpt gen_tac >> Cases_on `TT` >> simp[TeleFitV_def,Expr_consts_def] >>
  strip_tac >>
  `SetLib L` by fs[IndLib_def,UnivLib_def] >>
  metis_tac[interp_consts]
QED

(* Lean: Fragment.piBodyV_consts  InstallDef.lean:141 *)
Theorem piBodyV_consts:
  !(rho : num -> 'V) TT vs B rho'. piBodyV rho TT vs = SOME (B,rho') ==>
    !c. MEM c (Expr_consts B) ==> MEM c (Expr_consts TT)
Proof
  rpt gen_tac >> qid_spec_tac `TT` >> qid_spec_tac `rho` >>
  Induct_on `vs` >> simp[piBodyV_def] >>
  rpt gen_tac >> Cases_on `TT` >> simp[piBodyV_def,Expr_consts_def] >>
  metis_tac[]
QED

Theorem Install_index_map:
  !(L : 'V lib) M M' phi rho TT vs II lsI rps ridx rho'.
    SetLib L ==>
    (!d. MEM d (Expr_consts TT) ==> !ls. M d ls = M' d ls) ==>
    piBodyV rho TT vs = SOME (Expr_mkAppN (Expr_const II lsI) (rps ++ ridx),rho') ==>
    MAP (interp L M phi rho') ridx = MAP (interp L M' phi rho') ridx
Proof
  rpt gen_tac >> rpt disch_tac >> simp[MAP_EQ_f] >> rpt strip_tac >>
  irule interp_consts >> simp[] >> rpt strip_tac >>
  first_x_assum irule >> drule_then irule piBodyV_consts >>
  simp[Expr_consts_mkAppN,MEM_FLAT,MEM_MAP] >> metis_tac[]
QED


fun install_fit ty args =
  qspecl_then [`L`,`M`,`M'`,`phi`,`rho`,ty,args] mp_tac TeleFitV_congr_model >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- metis_tac[] >> simp[];

fun install_rhs th =
  qspecl_then [`L`,`M`,`M'`,`phi`,`Expr_instL ci.lparams us rl.rhs`] mp_tac th >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- metis_tac[] >> disch_then (qspec_then `rho` assume_tac);

(* Lean: Fragment.RecRuleLaw.congr  InstallDef.lean:163 *)
Theorem RecRuleLaw_congr:
  !(L : 'V lib) M M' c ci cij rl nP nB nI. IndLib L ==>
    (!us d. MEM d (Expr_consts (Expr_instL ci.lparams us ci.type)) ==>
      !ls. M d ls = M' d ls) ==>
    (!us d. MEM d (Expr_consts (Expr_instL cij.lparams us cij.type)) ==>
      !ls. M d ls = M' d ls) ==>
    (!us d. MEM d (Expr_consts (Expr_instL ci.lparams us rl.rhs)) ==>
      !ls. M d ls = M' d ls) ==>
    (!ls. M c ls = M' c ls) ==>
    (!ls. M rl.ctor ls = M' rl.ctor ls) ==>
    RecRuleLaw L M c ci nP nB nI rl cij ==> RecRuleLaw L M' c ci nP nB nI rl cij
Proof
  simp[RecRuleLaw_def] >> rpt (GEN_TAC ORELSE DISCH_TAC) >>
  `SetLib L` by fs[IndLib_def,UnivLib_def] >>
  `TeleFitV L M phi rho (Expr_instL ci.lparams us ci.type)
     (xs ++ [appList L (M' rl.ctor (MAP (Level_eval phi) usj)) ys])` by
    (install_fit `Expr_instL ci.lparams us ci.type`
      `xs ++ [appList L (M' rl.ctor (MAP (Level_eval phi) usj)) ys]`) >>
  `TeleFitV L M phi rho (Expr_instL cij.lparams usj cij.type) ys` by
    (install_fit `Expr_instL cij.lparams usj cij.type` `ys`) >>
  `!rho' II lsI rps ridx.
     piBodyV rho (Expr_instL cij.lparams usj cij.type) ys =
       SOME (Expr_mkAppN (Expr_const II lsI) (rps ++ ridx),rho') ==> LENGTH rps = nP ==>
     !p. MEM p (ZIP (MAP (interp L M phi rho') ridx, DROP nB xs)) ==>
         FST p <> L.pt ==> SND p <> L.pt ==> FST p = SND p` by
   (rpt (GEN_TAC ORELSE DISCH_TAC) >>
    `MAP (interp L M phi rho') ridx = MAP (interp L M' phi rho') ridx` by
      (qspecl_then [`L`,`M`,`M'`,`phi`,`rho`,`Expr_instL cij.lparams usj cij.type`,
                    `ys`,`II`,`lsI`,`rps`,`ridx`,`rho'`] mp_tac Install_index_map >>
       impl_tac >- first_assum ACCEPT_TAC >>
       impl_tac >- metis_tac[] >> simp[]) >>
    qpat_x_assum `!r i l p q. piBodyV _ _ _ = SOME (Expr_mkAppN (Expr_const i l) (p ++ q),r) ==> _`
      (qspecl_then [`rho'`,`II`,`lsI`,`rps`,`ridx`] mp_tac) >> simp[] >>
    disch_then (qspec_then `p` mp_tac) >> fs[]) >>
  install_rhs interp_consts >> install_rhs WellDenoted_consts >>
  qpat_x_assum `!a b u j x y. LENGTH u = _ ==> _`
    (qspecl_then [`phi`,`rho`,`us`,`usj`,`xs`,`ys`] mp_tac) >> fs[] >>
  disch_then (fn th => first_assum (fn h => ACCEPT_TAC (MP th h)))
QED

(* Lean: Fragment.RecRuleLawN.congr  InstallDef.lean:195 *)
Theorem RecRuleLawN_congr:
  !(L : 'V lib) M M' c ci cij rl nPc nB nI. IndLib L ==>
    (!us d. MEM d (Expr_consts (Expr_instL ci.lparams us ci.type)) ==>
      !ls. M d ls = M' d ls) ==>
    (!us d. MEM d (Expr_consts (Expr_instL cij.lparams us cij.type)) ==>
      !ls. M d ls = M' d ls) ==>
    (!us d. MEM d (Expr_consts (Expr_instL ci.lparams us rl.rhs)) ==>
      !ls. M d ls = M' d ls) ==>
    (!ls. M c ls = M' c ls) ==>
    (!ls. M rl.ctor ls = M' rl.ctor ls) ==>
    RecRuleLawN L M c ci nPc nB nI rl cij ==> RecRuleLawN L M' c ci nPc nB nI rl cij
Proof
  simp[RecRuleLawN_def] >> rpt (GEN_TAC ORELSE DISCH_TAC) >>
  `SetLib L` by fs[IndLib_def,UnivLib_def] >>
  `TeleFitV L M phi rho (Expr_instL ci.lparams us ci.type)
     (xs ++ [appList L (M' rl.ctor (MAP (Level_eval phi) usj)) ys])` by
    (install_fit `Expr_instL ci.lparams us ci.type`
      `xs ++ [appList L (M' rl.ctor (MAP (Level_eval phi) usj)) ys]`) >>
  `TeleFitV L M phi rho (Expr_instL cij.lparams usj cij.type) ys` by
    (install_fit `Expr_instL cij.lparams usj cij.type` `ys`) >>
  `!rho' II lsI rps ridx.
     piBodyV rho (Expr_instL cij.lparams usj cij.type) ys =
       SOME (Expr_mkAppN (Expr_const II lsI) (rps ++ ridx),rho') ==> LENGTH rps = nPc ==>
     !p. MEM p (ZIP (MAP (interp L M phi rho') ridx, DROP nB xs)) ==>
         FST p <> L.pt ==> SND p <> L.pt ==> FST p = SND p` by
   (rpt (GEN_TAC ORELSE DISCH_TAC) >>
    `MAP (interp L M phi rho') ridx = MAP (interp L M' phi rho') ridx` by
      (qspecl_then [`L`,`M`,`M'`,`phi`,`rho`,`Expr_instL cij.lparams usj cij.type`,
                    `ys`,`II`,`lsI`,`rps`,`ridx`,`rho'`] mp_tac Install_index_map >>
       impl_tac >- first_assum ACCEPT_TAC >>
       impl_tac >- metis_tac[] >> simp[]) >>
    qpat_x_assum `!r i l p q. piBodyV _ _ _ = SOME (Expr_mkAppN (Expr_const i l) (p ++ q),r) ==> _`
      (qspecl_then [`rho'`,`II`,`lsI`,`rps`,`ridx`] mp_tac) >> simp[] >>
    disch_then (qspec_then `p` mp_tac) >> fs[]) >>
  install_rhs interp_consts >> install_rhs WellDenoted_consts >>
  qpat_x_assum `!a b u j x y. LENGTH u = _ ==> _`
    (qspecl_then [`phi`,`rho`,`us`,`usj`,`xs`,`ys`] mp_tac) >> fs[] >>
  disch_then (fn th => first_assum (fn h => ACCEPT_TAC (MP th h)))
QED

(* Lean: Fragment.IndFibLaw.congr  InstallDef.lean:225 *)
Theorem IndFibLaw_congr:
  !(L : 'V lib) M M' ci II nP nI SS. IndLib L ==>
    (!us d. MEM d (Expr_consts (Expr_instL ci.lparams us ci.type)) ==>
      !ls. M d ls = M' d ls) ==>
    (!ls. M II ls = M' II ls) ==>
    IndFibLaw L M II ci nP nI SS ==> IndFibLaw L M' II ci nP nI SS
Proof
  simp[IndFibLaw_def] >> rpt (GEN_TAC ORELSE DISCH_TAC) >>
  `TeleFitV L M phi rho (Expr_instL ci.lparams ls ci.type) vs` by
    (install_fit `Expr_instL ci.lparams ls ci.type` `vs`) >>
  qpat_x_assum `!a b l v. LENGTH l = _ ==> _`
    (qspecl_then [`phi`,`rho`,`ls`,`vs`] mp_tac) >> simp[]
QED

(* Lean: Fragment.RecRuleSlotLaw.congr  InstallDef.lean:235 *)
Theorem RecRuleSlotLaw_congr:
  !(L : 'V lib) M M' c ci cij rl nI. IndLib L ==>
    (!us d. MEM d (Expr_consts (Expr_instL ci.lparams us ci.type)) ==>
      !ls. M d ls = M' d ls) ==>
    (!ls. M c ls = M' c ls) ==>
    (!ls. M rl.ctor ls = M' rl.ctor ls) ==>
    RecRuleSlotLaw L M c ci nI rl cij ==> RecRuleSlotLaw L M' c ci nI rl cij
Proof
  simp[RecRuleSlotLaw_def] >> rpt (GEN_TAC ORELSE DISCH_TAC) >>
  `TeleFitV L M phi rho (Expr_instL ci.lparams us ci.type) (xs ++ [L.pt])` by
    (install_fit `Expr_instL ci.lparams us ci.type` `xs ++ [L.pt]`) >>
  qpat_x_assum `!a b u j x y. LENGTH u = _ ==> _`
    (qspecl_then [`phi`,`rho`,`us`,`usj`,`xs`,`ys`] mp_tac) >> simp[]
QED

(* Lean: Fragment.RecRuleLawK.congr  InstallDef.lean:246 *)
Theorem RecRuleLawK_congr:
  !(L : 'V lib) M M' c ci rl nB nI. IndLib L ==>
    (!us d. MEM d (Expr_consts (Expr_instL ci.lparams us ci.type)) ==>
      !ls. M d ls = M' d ls) ==>
    (!us d. MEM d (Expr_consts (Expr_instL ci.lparams us rl.rhs)) ==>
      !ls. M d ls = M' d ls) ==>
    (!ls. M c ls = M' c ls) ==>
    RecRuleLawK L M c ci nB nI rl ==> RecRuleLawK L M' c ci nB nI rl
Proof
  simp[RecRuleLawK_def] >> rpt (GEN_TAC ORELSE DISCH_TAC) >>
  `SetLib L` by fs[IndLib_def,UnivLib_def] >>
  `TeleFitV L M phi rho (Expr_instL ci.lparams us ci.type) vs` by
    (install_fit `Expr_instL ci.lparams us ci.type` `vs`) >>
  install_rhs interp_consts >> install_rhs WellDenoted_consts >>
  qpat_x_assum `!a b u v. LENGTH u = _ ==> _`
    (qspecl_then [`phi`,`rho`,`us`,`vs`] mp_tac) >> simp[]
QED
