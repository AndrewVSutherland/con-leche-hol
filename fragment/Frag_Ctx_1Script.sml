Theory Frag_Ctx_1
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Lib_1 Frag_Lib_2 Frag_Lib_3
  Frag_Lib_4 Frag_Lib_5 Frag_Syntax_1 Frag_Syntax_2 Frag_Interp_1 Frag_Interp_2 Frag_Spec_1 Frag_WellDenoted_1
  Frag_Env_1 Frag_Hygiene_1 Frag_Hygiene_2 Frag_Hygiene_3 Frag_EnvModel_1 Frag_ScopeOfInfer_1 Frag_Tele_1
  Frag_Tele_2 Frag_Tele_3 Frag_Decl_1

(* Lean: Fragment.readEnv  Ctx.lean:39 *)
Definition readEnv_def:
  readEnv n (rho : num -> 'V) = MAP rho (COUNT_LIST n)
End

(* Lean: Fragment.readEnv_consList  Ctx.lean:47 *)
Theorem readEnv_consList:
  LENGTH vs = n ==> !rho. readEnv n (consList vs rho) = vs
Proof
  strip_tac >> gvs[] >>
  simp[readEnv_def, LIST_EQ_REWRITE, LENGTH_COUNT_LIST, EL_MAP,
       EL_COUNT_LIST, consList_lt]
QED

(* Lean: Fragment.shiftE_consList_mid  Ctx.lean:54 *)
Theorem shiftE_consList_mid:
  LENGTH vs = k ==> LENGTH ws = n ==>
  !rho. shiftE n k (consList vs (consList ws rho)) = consList vs rho
Proof
  rpt (disch_then (SUBST1_TAC o SYM)) >>
  Induct_on `vs` >>
  simp[consList_def, shiftE_consList, ADD1, GSYM cons_shiftE]
QED

(* Lean: Fragment.piBodyV_append  Ctx.lean:65 *)
Theorem piBodyV_append:
  piBodyV rho TT (vs ++ ws) =
    OPTION_BIND (piBodyV rho TT vs) (\p. piBodyV (SND p) (FST p) ws)
Proof
  qid_spec_tac `TT` >> qid_spec_tac `rho` >> Induct_on `vs` >-
    simp[piBodyV_nil] >>
  rpt gen_tac >> Cases_on `TT` >> simp[piBodyV_def]
QED

(* Lean: List.mem_zip_reverse  Ctx.lean:85 *)
Theorem List_mem_zip_reverse:
  LENGTH l1 = LENGTH l2 ==> !p. MEM p (ZIP (l1,l2)) ==>
  MEM p (ZIP (REVERSE l1,REVERSE l2))
Proof
  simp[GSYM REVERSE_ZIP]
QED

(* Lean: Fragment.piCtx  Ctx.lean:98 *)
Definition piCtx_def:
  (piCtx (L : 'V lib) M phi rho [] FF = FF rho) /\
  (piCtx L M phi rho (A :: Gamma) FF =
    piCtx L M phi rho Gamma (\rho'.
      SetLib_piV L (interp L M phi rho' A) (\x. FF (cons x rho'))))
Termination
  WF_REL_TAC `measure (\(_,_,_,_,Gamma,_). LENGTH Gamma)` >> simp[]
End

(* Lean: Fragment.lamCtx  Ctx.lean:104 *)
Definition lamCtx_def:
  (lamCtx (L : 'V lib) M phi rho [] FF = FF rho) /\
  (lamCtx L M phi rho (A :: Gamma) FF =
    lamCtx L M phi rho Gamma (\rho'.
      SetLib_lamV L (interp L M phi rho' A) (\x. FF (cons x rho'))))
Termination
  WF_REL_TAC `measure (\(_,_,_,_,Gamma,_). LENGTH Gamma)` >> simp[]
End

(* Lean: Fragment.FitsVals  Ctx.lean:109 *)
Definition FitsVals_def:
  (FitsVals (L : 'V lib) M phi rho [] [] <=> T) /\
  (FitsVals L M phi rho (A :: Gamma) (v :: vs) <=>
    FitsVals L M phi rho Gamma vs /\ L.Mem v (interp L M phi (consList vs rho) A)) /\
  (FitsVals L M phi rho _ _ <=> F)
End

(* Lean: Fragment.CtxWD  Ctx.lean:116 *)
Definition CtxWD_def:
  (CtxWD (L : 'V lib) M phi rho [] <=> T) /\
  (CtxWD L M phi rho (A :: Gamma) <=>
    CtxWD L M phi rho Gamma /\ !vs. FitsVals L M phi rho Gamma vs ==>
      WellDenoted L M phi (consList vs rho) A /\
      SetLib_IsTy L (interp L M phi (consList vs rho) A))
End

(* Lean: Fragment.piCtx_nil  Ctx.lean:123 *)
Theorem piCtx_nil:
  SetLib L ==> !M phi rho FF. piCtx L M phi rho [] FF = FF rho
Proof
  simp[piCtx_def]
QED

(* Lean: Fragment.piCtx_cons  Ctx.lean:124 *)
Theorem piCtx_cons:
  SetLib L ==> !M phi rho A Gamma FF.
  piCtx L M phi rho (A :: Gamma) FF =
    piCtx L M phi rho Gamma (\rho'.
      SetLib_piV L (interp L M phi rho' A) (\x. FF (cons x rho')))
Proof
  simp[piCtx_def]
QED

(* Lean: Fragment.lamCtx_nil  Ctx.lean:127 *)
Theorem lamCtx_nil:
  SetLib L ==> !M phi rho FF. lamCtx L M phi rho [] FF = FF rho
Proof
  simp[lamCtx_def]
QED

(* Lean: Fragment.lamCtx_cons  Ctx.lean:128 *)
Theorem lamCtx_cons:
  SetLib L ==> !M phi rho A Gamma FF.
  lamCtx L M phi rho (A :: Gamma) FF =
    lamCtx L M phi rho Gamma (\rho'.
      SetLib_lamV L (interp L M phi rho' A) (\x. FF (cons x rho')))
Proof
  simp[lamCtx_def]
QED

(* Lean: Fragment.FitsVals_cons  Ctx.lean:137 *)
Theorem FitsVals_cons:
  SetLib L ==> !M phi rho A Gamma v vs.
  (FitsVals L M phi rho (A :: Gamma) (v :: vs) <=>
    FitsVals L M phi rho Gamma vs /\ L.Mem v (interp L M phi (consList vs rho) A))
Proof
  simp[FitsVals_def]
QED

(* Lean: Fragment.CtxWD_cons  Ctx.lean:141 *)
Theorem CtxWD_cons:
  SetLib L ==> !M phi rho A Gamma.
  (CtxWD L M phi rho (A :: Gamma) <=>
    CtxWD L M phi rho Gamma /\ !vs. FitsVals L M phi rho Gamma vs ==>
      WellDenoted L M phi (consList vs rho) A /\
      SetLib_IsTy L (interp L M phi (consList vs rho) A))
Proof
  simp[CtxWD_def]
QED

(* Lean: Fragment.CtxTy  Ctx.lean:146 *)
Definition CtxTy_def:
  (CtxTy (L : 'V lib) M phi rho [] <=> T) /\
  (CtxTy L M phi rho (A :: Gamma) <=>
    CtxTy L M phi rho Gamma /\ !vs. FitsVals L M phi rho Gamma vs ==>
      SetLib_IsTy L (interp L M phi (consList vs rho) A))
End

(* Lean: Fragment.CtxWD.ty  Ctx.lean:157 *)
Theorem CtxWD_ty:
  SetLib L ==> !M phi rho Gamma. CtxWD L M phi rho Gamma ==> CtxTy L M phi rho Gamma
Proof
  strip_tac >> rpt gen_tac >> Induct_on `Gamma` >>
  simp[CtxWD_def, CtxTy_def] >> metis_tac[]
QED

(* Lean: Fragment.FitsVals_eq_of_cond  Ctx.lean:161 *)
Theorem FitsVals_eq_of_cond:
  SetLib L ==> !M phi rho Gamma vs ws.
  CtxTy L M phi rho Gamma ==>
  FitsVals L M phi rho Gamma vs ==> FitsVals L M phi rho Gamma ws ==>
  (!p. MEM p (ZIP (vs,ws)) ==> FST p <> L.pt ==> SND p <> L.pt ==> FST p = SND p) ==>
  vs = ws
Proof
  strip_tac >> ntac 4 gen_tac >> Induct_on `Gamma` >>
  rpt gen_tac >> Cases_on `vs` >> Cases_on `ws` >>
  simp[FitsVals_def, CtxTy_def, ZIP_def, DISJ_IMP_THM, FORALL_AND_THM] >>
  rpt strip_tac >-
    (rename1 `v = w` >>
     qpat_x_assum `!a b. _` (qspecl_then [`t`, `t'`] mp_tac) >>
     simp[] >> strip_tac >> gvs[] >> metis_tac[SetLib_IsTy_eq_of_ne_pt]) >>
  metis_tac[]
QED

(* Lean: Fragment.FitsVals_length  Ctx.lean:178 *)
Theorem FitsVals_length:
  SetLib L ==> !M phi rho Gamma vs. FitsVals L M phi rho Gamma vs ==> LENGTH vs = LENGTH Gamma
Proof
  strip_tac >> ntac 4 gen_tac >> Induct_on `Gamma` >>
  gen_tac >> Cases_on `vs` >> simp[FitsVals_def] >> metis_tac[]
QED

(* Lean: Fragment.FitsVals_append  Ctx.lean:191 *)
Theorem FitsVals_append:
  SetLib L ==> !M phi rho Gamma Delta vs ws. LENGTH vs = LENGTH Gamma ==>
  (FitsVals L M phi rho (Gamma ++ Delta) (vs ++ ws) <=>
    FitsVals L M phi rho Delta ws /\ FitsVals L M phi (consList ws rho) Gamma vs)
Proof
  strip_tac >> ntac 4 gen_tac >> Induct_on `Gamma` >>
  rpt gen_tac >> Cases_on `vs` >>
  simp[FitsVals_def, consList_def, consList_append, CONJ_ASSOC]
QED
