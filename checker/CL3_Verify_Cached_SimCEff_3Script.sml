Theory CL3_Verify_Cached_SimCEff_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Cached_ExprOpsC CLT3_Cached_StateC CLT3_Kernel_Env
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Name CLT3_Kernel_FEnv
  CLT_Kernel_CoreDefs CL_T3Triple CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CLT3_Kernel_Error
  CLT3_Kernel_Expr CL3_Verify_Cached_SimC_1 CL3_Verify_Cached_SimC_2 CL3_Verify_Cached_SimC_3
  CL3_Verify_Cached_SimC_4 CL3_Verify_Cached_SimC_5 CL3_Verify_Cached_SimC_6 CL3_Kernel_ExprOps_1
  CL3_Kernel_ExprOps_2 CL3_Verify_Cached_SimCEff_1 CL3_Verify_Cached_SimCEff_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.isEquivLM_eq  Verify_Cached_SimCEff.lean:141 *)
Theorem CL_Cached_isEquivLM_eq:
  !(l:CL_Level) (r:CL_Level).
    CL_Cached_isEquivLM l r =
      (if l = r then CL_StateT_pure (SOME T)
       else
         CL_StateT_bind CL_StateT_get
           (\(s:CL_Cached_CState).
              case FLOOKUP s.eqvC (l, r) of
                SOME (b:bool) => CL_StateT_pure (SOME b)
              | NONE =>
                  (case CL_Cached_simplifyMemo s.lsimpC l of
                     (ls, mp1) =>
                       (case CL_Cached_simplifyMemo mp1 r of
                          (rs, mp2) =>
                            if ls = rs then
                              CL_StateT_bind (CL_StateT_modifyGet (\(u:CL_Cached_CState). ((), (<| constTyAt := s.constTyAt ; constValAt := s.constValAt ; ruleBodyAt := s.ruleBodyAt ; whnfCoreC := s.whnfCoreC ; whnfCoreCheapC := s.whnfCoreCheapC ; whnfC := s.whnfC ; inferC := s.inferC ; inferIOC := s.inferIOC ; defeqC := s.defeqC ; lsimpC := mp2 ; lnzC := s.lnzC ; eqvC := (s.eqvC |+ ((l, r), T)) ; instC := s.instC ; eagerMemos := s.eagerMemos ; maxNatSize := s.maxNatSize |> : CL_Cached_CState)))) (\(u0:unit). CL_StateT_pure (SOME T))
                            else
                              (case CL_Level_leqCore CL_Level_defaultFuel ls rs 0 of
                                 SOME F =>
                                   CL_StateT_bind (CL_StateT_modifyGet (\(u:CL_Cached_CState). ((), (<| constTyAt := s.constTyAt ; constValAt := s.constValAt ; ruleBodyAt := s.ruleBodyAt ; whnfCoreC := s.whnfCoreC ; whnfCoreCheapC := s.whnfCoreCheapC ; whnfC := s.whnfC ; inferC := s.inferC ; inferIOC := s.inferIOC ; defeqC := s.defeqC ; lsimpC := mp2 ; lnzC := s.lnzC ; eqvC := (s.eqvC |+ ((l, r), F)) ; instC := s.instC ; eagerMemos := s.eagerMemos ; maxNatSize := s.maxNatSize |> : CL_Cached_CState)))) (\(u0:unit). CL_StateT_pure (SOME F))
                               | SOME T =>
                                   (case CL_Level_leqCore CL_Level_defaultFuel rs ls 0 of
                                      SOME (b:bool) =>
                                        CL_StateT_bind (CL_StateT_modifyGet (\(u:CL_Cached_CState). ((), (<| constTyAt := s.constTyAt ; constValAt := s.constValAt ; ruleBodyAt := s.ruleBodyAt ; whnfCoreC := s.whnfCoreC ; whnfCoreCheapC := s.whnfCoreCheapC ; whnfC := s.whnfC ; inferC := s.inferC ; inferIOC := s.inferIOC ; defeqC := s.defeqC ; lsimpC := mp2 ; lnzC := s.lnzC ; eqvC := (s.eqvC |+ ((l, r), b)) ; instC := s.instC ; eagerMemos := s.eagerMemos ; maxNatSize := s.maxNatSize |> : CL_Cached_CState)))) (\(u0:unit). CL_StateT_pure (SOME b))
                                    | NONE =>
                                        CL_StateT_bind (CL_StateT_modifyGet (\(u:CL_Cached_CState). ((), (<| constTyAt := s.constTyAt ; constValAt := s.constValAt ; ruleBodyAt := s.ruleBodyAt ; whnfCoreC := s.whnfCoreC ; whnfCoreCheapC := s.whnfCoreCheapC ; whnfC := s.whnfC ; inferC := s.inferC ; inferIOC := s.inferIOC ; defeqC := s.defeqC ; lsimpC := mp2 ; lnzC := s.lnzC ; eqvC := s.eqvC ; instC := s.instC ; eagerMemos := s.eagerMemos ; maxNatSize := s.maxNatSize |> : CL_Cached_CState)))) (\(u0:unit). CL_StateT_pure NONE))
                               | NONE =>
                                   CL_StateT_bind (CL_StateT_modifyGet (\(u:CL_Cached_CState). ((), (<| constTyAt := s.constTyAt ; constValAt := s.constValAt ; ruleBodyAt := s.ruleBodyAt ; whnfCoreC := s.whnfCoreC ; whnfCoreCheapC := s.whnfCoreCheapC ; whnfC := s.whnfC ; inferC := s.inferC ; inferIOC := s.inferIOC ; defeqC := s.defeqC ; lsimpC := mp2 ; lnzC := s.lnzC ; eqvC := s.eqvC ; instC := s.instC ; eagerMemos := s.eagerMemos ; maxNatSize := s.maxNatSize |> : CL_Cached_CState)))) (\(u0:unit). CL_StateT_pure NONE))))))
Proof
  rpt gen_tac >> Cases_on `l = r` >>
  simp [CL_Cached_isEquivLM_def, FUN_EQ_THM] >>
  Q.X_GEN_TAC `st` >>
  simp [CL_StateT_bind_apply, CL_StateT_get_apply,
        CL_StateT_modifyGet_apply, CL_StateT_pure_apply, LET_THM] >>
  simp [GSYM (SIMP_RULE (srw_ss ()) [LET_THM] CL_Cached_simplifyMemo_def)] >>
  let
    val run = simp [CL_StateT_bind_apply, CL_StateT_modifyGet_apply,
                    CL_StateT_pure_apply]
  in
    Cases_on `FLOOKUP (st:CL_Cached_CState).eqvC (l,r)` >> run >>
    namedCases_on `CL_Cached_simplifyMemo st.lsimpC l` ["ls mp1"] >> simp [] >>
    namedCases_on `CL_Cached_simplifyMemo mp1 r` ["rs mp2"] >> simp [] >>
    Cases_on `ls = rs` >> run >>
    namedCases_on `CL_Level_leqCore CL_Level_defaultFuel ls rs 0` ["", "b1"] >> run >>
    Cases_on `b1` >> run >>
    Cases_on `CL_Level_leqCore CL_Level_defaultFuel rs ls 0` >> run
  end
QED
