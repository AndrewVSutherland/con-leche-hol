Theory CL3_Verify_Cached_SimCEff_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT3_Kernel_Expr CLT_Kernel_Level CLT3_Kernel_Env CLT_Kernel_Env CLT3_Cached_StateC CL_Kernel_Expr_1
  CL3_Verify_Cached_SimC_1 CL3_Verify_Cached_SimC_3 CL3_Verify_Cached_SimC_5 CL3_Verify_Cached_SimC_6
  CL3_Verify_Cached_SimCEff_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.simplifyMemo  Verify_Cached_SimCEff.lean:91 *)
Definition CL_Cached_simplifyMemo_def:
  (CL_Cached_simplifyMemo : (CL_Level |-> CL_Level) -> CL_Level -> CL_Level # (CL_Level |-> CL_Level))
    (mp:(CL_Level |-> CL_Level))
    (u:CL_Level) =
    case FLOOKUP mp u of
      SOME (x:CL_Level) => (x, mp)
    | NONE => (let x = CL_Level_simplify u in (x, mp |+ (u, x)))
End

(* Lean: ConLeche.Cached.LsimpOK  Verify_Cached_SimCEff.lean:98 *)
Definition CL_Cached_LsimpOK_def:
  (CL_Cached_LsimpOK : (CL_Level |-> CL_Level) -> bool) (mp:(CL_Level |-> CL_Level)) <=>
    !(u:CL_Level) (v:CL_Level). FLOOKUP mp u = SOME v ==> v = CL_Level_simplify u
End

(* Lean: ConLeche.Cached.CSOK.lsimpOK  Verify_Cached_SimCEff.lean:102 *)
Theorem CL_Cached_CSOK_lsimpOK:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (s:CL_Cached_CState).
    CL_Cached_CSOK mode eager env s ==> CL_Cached_LsimpOK s.lsimpC
Proof
  simp [CL_Cached_CSOK_def, CL_Cached_LsimpOK_def]
QED

(* Lean: ConLeche.Cached.LsimpOK.simplifyMemo_fst  Verify_Cached_SimCEff.lean:105 *)
Theorem CL_Cached_LsimpOK_simplifyMemo_fst:
  !(mp:(CL_Level |-> CL_Level)).
    CL_Cached_LsimpOK mp ==> (!(u:CL_Level). FST (CL_Cached_simplifyMemo mp u) = CL_Level_simplify u)
Proof
  rw [CL_Cached_simplifyMemo_def, CL_Cached_LsimpOK_def] >>
  Cases_on `FLOOKUP mp u` >> fs []
QED

(* Lean: ConLeche.Cached.LsimpOK.simplifyMemo_snd  Verify_Cached_SimCEff.lean:113 *)
Theorem CL_Cached_LsimpOK_simplifyMemo_snd:
  !(mp:(CL_Level |-> CL_Level)).
    CL_Cached_LsimpOK mp ==> (!(u:CL_Level). CL_Cached_LsimpOK (SND (CL_Cached_simplifyMemo mp u)))
Proof
  rw [CL_Cached_simplifyMemo_def] >>
  Cases_on `FLOOKUP mp u` >> fs [CL_Cached_LsimpOK_def] >>
  rw [FLOOKUP_UPDATE] >> metis_tac []
QED

(* Lean: ConLeche.Cached.CSOK.withLsimp  Verify_Cached_SimCEff.lean:121 *)
Theorem CL_Cached_CSOK_withLsimp:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (s:CL_Cached_CState).
    CL_Cached_CSOK mode eager env s ==>
    (!(mp:(CL_Level |-> CL_Level)).
       CL_Cached_LsimpOK mp ==>
       CL_Cached_CSOK mode eager env
         (<| constTyAt := s.constTyAt ; constValAt := s.constValAt ; ruleBodyAt := s.ruleBodyAt ; whnfCoreC := s.whnfCoreC ; whnfCoreCheapC := s.whnfCoreCheapC ; whnfC := s.whnfC ; inferC := s.inferC ; inferIOC := s.inferIOC ; defeqC := s.defeqC ; lsimpC := mp ; lnzC := s.lnzC ; eqvC := s.eqvC ; instC := s.instC ; eagerMemos := s.eagerMemos ; maxNatSize := s.maxNatSize |> : CL_Cached_CState))
Proof
  simp [CL_Cached_CSOK_def, CL_Cached_LsimpOK_def]
QED

(* Lean: ConLeche.Cached.CSOK.withLsimpEqv  Verify_Cached_SimCEff.lean:125 *)
Theorem CL_Cached_CSOK_withLsimpEqv:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (s:CL_Cached_CState).
    CL_Cached_CSOK mode eager env s ==>
    (!(mp:(CL_Level |-> CL_Level)).
       CL_Cached_LsimpOK mp ==>
       (!(l:CL_Level) (r:CL_Level) (b:bool).
          CL_Level_isEquiv l r = SOME b ==>
          CL_Cached_CSOK mode eager env
            (<| constTyAt := s.constTyAt ; constValAt := s.constValAt ; ruleBodyAt := s.ruleBodyAt ; whnfCoreC := s.whnfCoreC ; whnfCoreCheapC := s.whnfCoreCheapC ; whnfC := s.whnfC ; inferC := s.inferC ; inferIOC := s.inferIOC ; defeqC := s.defeqC ; lsimpC := mp ; lnzC := s.lnzC ; eqvC := (s.eqvC |+ ((l, r), b)) ; instC := s.instC ; eagerMemos := s.eagerMemos ; maxNatSize := s.maxNatSize |> : CL_Cached_CState)))
Proof
  rw [CL_Cached_CSOK_def, CL_Cached_LsimpOK_def] >>
  fs [FLOOKUP_UPDATE] >> BasicProvers.EVERY_CASE_TAC >> fs [] >> res_tac
QED

(* Lean: ConLeche.Cached.CSOK.eqv_hit  Verify_Cached_SimCEff.lean:134 *)
Theorem CL_Cached_CSOK_eqv_hit:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (s:CL_Cached_CState).
    CL_Cached_CSOK mode eager env s ==>
    (!(l:CL_Level) (r:CL_Level).
       FLOOKUP s.eqvC (l, r) <> NONE ==> FLOOKUP s.eqvC (l, r) = CL_Level_isEquiv l r)
Proof
  rw [CL_Cached_CSOK_def] >>
  Cases_on `FLOOKUP s.eqvC (l,r)` >> fs [] >> res_tac
QED
