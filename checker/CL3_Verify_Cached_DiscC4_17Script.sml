Theory CL3_Verify_Cached_DiscC4_17
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CL_Kernel_Expr_2 CLT3_Kernel_Error CLT3_Kernel_Env CLT_Kernel_Env CLT_Kernel_ExprOps CLT_Verify_EnvWF
  CLT_Verify_Shift CLT3_Cached_CoreC CLT3_Cached_StateC CL3_Verify_Cached_SimC_1 CL3_Verify_Cached_SimC_2
  CL3_Verify_Cached_SimC_3 CL3_Verify_Cached_SimC_4 CL3_Verify_Cached_SimC_5 CL3_Verify_Cached_SimC_6
  CL3_Verify_Fueled_1 CL3_Verify_Fueled_2 CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5
  CL3_Verify_Deep_1 CL3_Verify_Deep_2 CL3_Verify_Deep_3 CL3_Verify_Deep_4 CL3_Verify_Deep_5 CL3_Verify_Deep_6
  CL3_Verify_Deep_7 CL3_Verify_Deep_8 CL3_Verify_Deep_9 CL3_Verify_Deep_10 CL3_Verify_Deep_11
  CL3_Verify_Deep_12 CL3_Verify_Deep_13 CL3_Verify_Deep_14 CL3_Verify_Deep_15 CL3_Verify_Deep_16
  CL3_Verify_Deep_17 CL3_Verify_Deep_18 CL3_Verify_Deep_19 CL3_Verify_Deep_20 CL3_Verify_Shift_1
  CL3_Verify_Shift_2 CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Kernel_TypeChecker_1 CL3_Verify_Cached_Grind_1
  CL3_Verify_Cached_Grind_2 CL3_Verify_Cached_Grind_3 CL3_Verify_Cached_Grind_4 CL3_Verify_Cached_Grind_5
  CL3_Verify_Cached_Grind_6 CL3_Verify_Cached_Grind_7 CL3_Verify_Cached_Grind_8 CL3_Verify_Cached_DiscC4_1
  CL3_Verify_Cached_DiscC4_2 CL3_Verify_Cached_DiscC4_3 CL3_Verify_Cached_DiscC4_5 CL3_Verify_Cached_DiscC4_6
  CL3_Verify_Cached_DiscC4_7 CL3_Verify_Cached_DiscC4_9 CL3_Verify_Cached_DiscC4_10 CL3_Verify_Cached_DiscC4_11
  CL3_Verify_Cached_DiscC4_12 CL3_Verify_Cached_DiscC4_13 CL3_Verify_Cached_DiscC4_14
  CL3_Verify_Cached_DiscC4_15 CL3_Verify_Cached_DiscC4_16
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.foldl_insert_backed  Verify_Cached_DiscC4.lean:584 *)
Theorem CL_Cached_foldl_insert_backed:
  !(P:CL_Expr -> CL_Expr -> bool) (v:CL_Expr) (pend:CL_Expr list) (m:(CL_Expr |-> CL_Expr)).
    (!(k:CL_Expr) (w:CL_Expr). FLOOKUP m k = SOME w ==> P k w) ==>
    (!(k:CL_Expr). MEM k pend ==> P k v) ==>
    (!(k:CL_Expr) (w:CL_Expr).
       FLOOKUP (FOLDL (\(m1:(CL_Expr |-> CL_Expr)) (k1:CL_Expr). m1 |+ (k1, v)) m pend) k = SOME w ==> P k w)
Proof
  rpt gen_tac >> qid_spec_tac `m` >> Induct_on `pend`
  >- simp []
  >> simp [] >> rpt gen_tac >> disch_tac >> disch_tac
  >> qpat_x_assum `!m. (!k w. FLOOKUP m k = SOME w ==> _) ==> _`
       (qspec_then `m |+ (h,v)` mp_tac)
  >> impl_tac >- (rpt gen_tac >> simp [FLOOKUP_UPDATE] >> IF_CASES_TAC >> fs [] >> metis_tac [])
  >> impl_tac >- metis_tac []
  >> simp []
QED

(* Lean: ConLeche.Cached.PendOK.backed  Verify_Cached_DiscC4.lean:595 *)
Theorem CL_Cached_PendOK_backed:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env).
    CL_EnvWF env ==>
    (!(c:bool) (d:num) (pend:CL_Expr list) (e:CL_Expr) (v:CL_Expr).
       CL_Cached_PendOK mode eager env c d pend e ==>
       CL_Cached_Runs ((CL_fueledFns mode eager env).whnfCore c d e) v ==>
       (!(k:CL_Expr).
          MEM k pend ==>
          (?(FF:num).
             !(d':num). CL_Expr_wscopedB d' k ==> CL_whnfCore mode eager env FF d' k c = CL_Except_ok v)))
Proof
  rw [CL_Cached_PendOK_def]
  >> qpat_x_assum `!k. MEM k pend ==> _` (drule_then strip_assume_tac)
  >> qpat_x_assum `!v. CL_Cached_Runs _ v ==> _` (drule_then mp_tac)
  >> simp [CL_Cached_Runs_def, CL_fueledFns_def]
  >> disch_then (qx_choose_then `fuel` assume_tac)
  >> qexists_tac `fuel` >> rw []
  >> metis_tac [CL_Expr_WScoped_to_wscopedB, CL_whnfCore_depth_inv]
QED

fun fold_backed_tac cheap pending memo =
  mp_tac (BETA_RULE (Q.SPECL
    [`\k w. ?fuel. !depth. CL_Expr_wscopedB depth k ==>
         CL_whnfCore mode eager env fuel depth k ^cheap = CL_Except_ok w`,
     `v`, pending, memo] CL_Cached_foldl_insert_backed))
  >> impl_tac >- first_assum ACCEPT_TAC
  >> impl_tac >-
     (mp_tac (Q.SPECL [`mode`, `eager`, `env`] CL_Cached_PendOK_backed)
      >> impl_tac >- first_assum ACCEPT_TAC
      >> disch_then (qspecl_then [`^cheap`, `d`, pending, `e`, `v`] mp_tac)
      >> impl_tac >- first_assum ACCEPT_TAC
      >> impl_tac >- first_assum ACCEPT_TAC
      >> simp [])
  >> simp [];

(* Lean: ConLeche.Cached.CSOK.chainStored  Verify_Cached_DiscC4.lean:606 *)
Theorem CL_Cached_CSOK_chainStored:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env).
    CL_EnvWF env ==>
    (!(s:CL_Cached_CState) (d:num) (pend:CL_Expr list) (pendC:CL_Expr list) (e:CL_Expr) (v:CL_Expr).
       CL_Cached_CSOK mode eager env s ==>
       CL_Cached_PendOK mode eager env F d pend e ==>
       CL_Cached_Runs ((CL_fueledFns mode eager env).whnfCore F d e) v ==>
       CL_Cached_PendOK mode eager env T d pendC e ==>
       CL_Cached_Runs ((CL_fueledFns mode eager env).whnfCore T d e) v ==>
       CL_Cached_CSOK mode eager env (CL_Cached_storeChain s pend pendC v))
Proof
  rpt (gen_tac ORELSE disch_tac)
  >> qpat_x_assum `CL_Cached_CSOK _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [CL_Cached_CSOK_def])
  >> simp [CL_Cached_CSOK_def, CL_Cached_storeChain_def]
  >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >- fold_backed_tac ``F`` `pend` `(s:CL_Cached_CState).whnfCoreC`
  >> fold_backed_tac ``T`` `pendC` `(s:CL_Cached_CState).whnfCoreCheapC`
QED

(* Lean: ConLeche.Cached.CSOK.chainStored_nil  Verify_Cached_DiscC4.lean:622 *)
Theorem CL_Cached_CSOK_chainStored_nil:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env).
    CL_EnvWF env ==>
    (!(s:CL_Cached_CState) (d:num) (pend:CL_Expr list) (e:CL_Expr) (v:CL_Expr).
       CL_Cached_CSOK mode eager env s ==>
       CL_Cached_PendOK mode eager env F d pend e ==>
       CL_Cached_Runs ((CL_fueledFns mode eager env).whnfCore F d e) v ==>
       CL_Cached_CSOK mode eager env (CL_Cached_storeChain s pend [] v))
Proof
  rpt (gen_tac ORELSE disch_tac)
  >> qpat_x_assum `CL_Cached_CSOK _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [CL_Cached_CSOK_def])
  >> simp [CL_Cached_CSOK_def, CL_Cached_storeChain_def]
  >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >> fold_backed_tac ``F`` `pend` `(s:CL_Cached_CState).whnfCoreC`
QED
