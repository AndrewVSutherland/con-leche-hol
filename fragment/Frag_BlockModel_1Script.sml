Theory Frag_BlockModel_1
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
  Frag_Read_1 Frag_Read_2 Frag_Read_3 Frag_Read_4 Frag_Read_5 Frag_Read_6 Frag_Read_7 Frag_Uniq_1
  Frag_InstallRead1_1 Frag_InstallRead2_1 Frag_InstallRead2_2 Frag_InstallScope_1 Frag_InstallScope_2
  Frag_InstallScope_3 Frag_InstallScope_4 Frag_InstallScope_5 Frag_InstallRead3_1 Frag_InstallRead3_2
  Frag_InstallInd_1 Frag_InstallInd_2 Frag_InstallInd_3 Frag_InstallInd_4 Frag_InstallInd_5 Frag_InstallInd_6
  Frag_InstallIota_1 Frag_InstallIota_2 Frag_InstallIota_3 Frag_InstallIota_4 Frag_InstallIota_5
  Frag_InstallIota_6 Frag_InstallIota_7 Frag_InstallIota_8 Frag_Install_1

(* Lean: Fragment.IndSpec.BlockLaw  BlockModel.lean:46 *)
Definition IndSpec_BlockLaw_def:
  IndSpec_BlockLaw L (SS : IndSpec) env M <=>
    (SS.nest = NONE ==>
      IndSpec_Scoped SS env /\ IndSpec_NoCont SS /\
      Env_findQ env SS.toIndBase.name = SOME (IndSpec_indInfo SS) /\
      (!j c. oEL j SS.toIndBase.ctors = SOME c ==>
        Env_findQ env c.name = SOME (IndSpec_ctorInfo SS c)) /\
      (!ls. M SS.toIndBase.name ls = IndSpec_famSet L SS M ls) /\
      (!j c. oEL j SS.toIndBase.ctors = SOME c ==>
        !ls. M c.name ls = IndSpec_ctorSet L SS M ls j c) /\
      (!ls ps. FitsVals L M (IndSpec_psi SS ls) (base L) SS.toIndBase.params ps ==>
        IndSpec_DomsBounded L SS M ls ps))
End

(* Lean: Fragment.BlockModel  BlockModel.lean:61 *)
Definition BlockModel_def:
  BlockModel L env M <=>
    EnvModel L env M /\
    (!KK ci nP nI cs spec. Env_findQ env KK = SOME ci ==>
      ci.kind = ConstKind_induct nP nI cs spec ==> IndSpec_BlockLaw L spec env M)
End

(* Lean: Fragment.BlockModel.empty  BlockModel.lean:68 *)
Theorem BlockModel_empty:
  IndLib L ==> BlockModel L Env_empty M
Proof
  simp[BlockModel_def, EnvModel_def, Env_findQ_def, Env_empty_def]
QED

(* Lean: Fragment.IndSpec.ContScoped  BlockModel.lean:89 *)
Definition IndSpec_ContScoped_def:
  IndSpec_ContScoped (SS : IndSpec) env <=>
    !NN. SS.nest = SOME NN ==> IndSpec_Scoped (NestInfo_KS NN) env
End

(* Lean: Fragment.IndSpec.contScoped_of_plain  BlockModel.lean:93 *)
Theorem IndSpec_contScoped_of_plain:
  SS.nest = NONE ==> IndSpec_ContScoped SS env
Proof
  simp[IndSpec_ContScoped_def]
QED

(* Lean: Fragment.IndSpec.Agree  BlockModel.lean:97 *)
Definition IndSpec_Agree_def:
  IndSpec_Agree SS env M M' ls ls' <=>
    IndSpec_Scoped SS env /\ IndSpec_ContScoped SS env /\
    AgreeOn env M M' /\ IndSpec_psi SS ls = IndSpec_psi SS ls' 
End

(* Lean: Fragment.IndSpec.Agree.symm  BlockModel.lean:113 *)
Theorem IndSpec_Agree_symm:
  IndSpec_Agree SS env M M' ls ls' ==>
  IndSpec_Agree SS env M' M ls' ls
Proof
  rw[IndSpec_Agree_def, AgreeOn_def] >> metis_tac[]
QED

(* Lean: Fragment.IndSpec.Agree.same  BlockModel.lean:117 *)
Theorem IndSpec_Agree_same:
  IndSpec_Agree SS env M M' ls ls' ==>
  !l. IndSpec_Agree SS env M M' l l
Proof
  simp[IndSpec_Agree_def]
QED

(* Lean: Fragment.IndSpec.Scoped.params_in  BlockModel.lean:123 *)
Theorem IndSpec_Scoped_params_in:
  IndSpec_Scoped SS env ==> !AA. MEM AA SS.toIndBase.params ==>
    ?k. Expr_Scoped env SS.toIndBase.lparams k AA
Proof
  rw[IndSpec_Scoped_def] >> metis_tac[MEM_EL, oEL_EQ_EL]
QED

(* Lean: Fragment.IndSpec.Scoped.indices_in  BlockModel.lean:128 *)
Theorem IndSpec_Scoped_indices_in:
  IndSpec_Scoped SS env ==> !TT. MEM TT SS.toIndBase.indices ==>
    ?k. Expr_Scoped env SS.toIndBase.lparams k TT
Proof
  rw[IndSpec_Scoped_def] >> metis_tac[MEM_EL, oEL_EQ_EL]
QED

(* Lean: Fragment.IndSpec.Scoped.fields_in  BlockModel.lean:133 *)
Theorem IndSpec_Scoped_fields_in:
  IndSpec_Scoped SS env ==> !c. MEM c SS.toIndBase.ctors ==>
    !f. MEM f c.fields ==> ?k. IndSpec_fieldScoped SS env k f
Proof
  rw[IndSpec_Scoped_def] >> metis_tac[MEM_EL, oEL_EQ_EL]
QED

(* Lean: Fragment.IndSpec.Scoped.idx_in  BlockModel.lean:142 *)
Theorem IndSpec_Scoped_idx_in:
  IndSpec_Scoped SS env ==> !c. MEM c SS.toIndBase.ctors ==>
    !e. MEM e c.idx ==> Expr_Scoped env SS.toIndBase.lparams (IndSpec_nP SS + LENGTH c.fields) e
Proof
  rw[IndSpec_Scoped_def] >> metis_tac[]
QED

(* Lean: Fragment.Expr.Scoped.mono  BlockModel.lean:154 *)
Theorem Expr_Scoped_mono:
  Expr_Scoped env ps k e ==>
  (!n. IS_SOME (Env_findQ env n) ==> IS_SOME (Env_findQ env' n)) ==>
  Expr_Scoped env' ps k e
Proof
  rw[Expr_Scoped_def] >> metis_tac[]
QED

(* Lean: Fragment.IndSpec.fieldScoped.mono  BlockModel.lean:159 *)
Theorem IndSpec_fieldScoped_mono:
  IndSpec_fieldScoped SS env k f ==>
  (!n. IS_SOME (Env_findQ env n) ==> IS_SOME (Env_findQ env' n)) ==>
  IndSpec_fieldScoped SS env' k f
Proof
  Cases_on `f` >> rw[IndSpec_fieldScoped_def] >> metis_tac[Expr_Scoped_mono]
QED

(* Lean: Fragment.IndSpec.NestScoped.mono  BlockModel.lean:167 *)
Theorem IndSpec_NestScoped_mono:
  IndSpec_NestScoped SS env ==>
  (!n. IS_SOME (Env_findQ env n) ==> IS_SOME (Env_findQ env' n)) ==>
  IndSpec_NestScoped SS env'
Proof
  rw[IndSpec_NestScoped_def] >> metis_tac[Expr_Scoped_mono, IndSpec_fieldScoped_mono]
QED

(* Lean: Fragment.IndSpec.Scoped.mono  BlockModel.lean:175 *)
Theorem IndSpec_Scoped_mono:
  IndSpec_Scoped SS env ==>
  (!n. IS_SOME (Env_findQ env n) ==> IS_SOME (Env_findQ env' n)) ==>
  IndSpec_Scoped SS env'
Proof
  rw[IndSpec_Scoped_def] >> metis_tac[Expr_Scoped_mono, IndSpec_fieldScoped_mono, IndSpec_NestScoped_mono]
QED

(* Lean: Fragment.IndSpec.Agree.read'  BlockModel.lean:187 *)
Theorem IndSpec_Agree_read':
  IndLib L ==> IndSpec_Agree SS env M M' ls ls' ==>
  !ps k e. Expr_Scoped env ps k e ==>
    !phi rho. interp L M phi rho e = interp L M' phi rho e
Proof
  rw[IndSpec_Agree_def, AgreeOn_def, Expr_Scoped_def] >>
  `SetLib L` by fs[IndLib_def, UnivLib_def] >>
  irule interp_consts >> metis_tac[]
QED

(* Lean: Fragment.IndSpec.Agree.read  BlockModel.lean:194 *)
Theorem IndSpec_Agree_read:
  IndLib L ==> IndSpec_Agree SS env M M' ls ls' ==>
  !ps k e. Expr_Scoped env ps k e ==>
    !rho. interp L M (IndSpec_psi SS ls) rho e = interp L M' (IndSpec_psi SS ls') rho e
Proof
  metis_tac[IndSpec_Agree_def, IndSpec_Agree_read']
QED

(* Lean: Fragment.IndSpec.Agree.ctxAgree  BlockModel.lean:202 *)
Theorem IndSpec_Agree_ctxAgree:
  IndLib L ==> IndSpec_Agree SS env M M' ls ls' ==>
  !Gamma. (!AA. MEM AA Gamma ==> ?k. Expr_Scoped env SS.toIndBase.lparams k AA) ==>
    !rho. CtxAgree L M M' (IndSpec_psi SS ls) (IndSpec_psi SS ls') rho rho Gamma
Proof
  rw[CtxAgree_def] >> metis_tac[IndSpec_Agree_read, MEM_EL, oEL_EQ_EL]
QED
