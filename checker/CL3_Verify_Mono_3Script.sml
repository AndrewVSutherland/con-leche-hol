Theory CL3_Verify_Mono_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Env CLT3_Kernel_Error CLT_Kernel_Env
  CLT_Kernel_Expr CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CL3_Kernel_Core_1
  CL3_Kernel_Core_2 CL3_Kernel_TypeChecker_1 CL3_Verify_PairM_1 CL3_Verify_PairM_2 CL3_Verify_PairM_3
  CL3_Verify_PairM_4 CL3_Verify_PairM_5 CL3_Verify_PairM_6 CL3_Verify_PairM_7 CL3_Verify_PairM_8
  CL3_Verify_PairM_9 CL3_Verify_Knot_1 CL3_Verify_Knot_2 CL3_Verify_Mono_1 CL3_Verify_Mono_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* helpers: componentwise reading of CL_pureFns_mono *)
Theorem pureFns_wc:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num) (f':num).
    f <= f' ==>
    (!c d e v. (CL_pureFns mode eager env f).whnfCore c d e = CL_Except_ok v ==>
            (CL_pureFns mode eager env f').whnfCore c d e = CL_Except_ok v)
Proof
  rpt strip_tac >> drule CL_pureFns_mono >>
  disch_then (qspecl_then [`mode`,`eager`,`env`] mp_tac) >>
  simp[CL_FnsRefines_def, CL_FnsRel_PairM_def, CL_PairM_ok_def]
QED

Theorem pureFns_w:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num) (f':num).
    f <= f' ==>
    (!d e v. (CL_pureFns mode eager env f).whnf d e = CL_Except_ok v ==>
            (CL_pureFns mode eager env f').whnf d e = CL_Except_ok v)
Proof
  rpt strip_tac >> drule CL_pureFns_mono >>
  disch_then (qspecl_then [`mode`,`eager`,`env`] mp_tac) >>
  simp[CL_FnsRefines_def, CL_FnsRel_PairM_def, CL_PairM_ok_def]
QED

Theorem pureFns_inf:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num) (f':num).
    f <= f' ==>
    (!d e v. (CL_pureFns mode eager env f).infer d e = CL_Except_ok v ==>
            (CL_pureFns mode eager env f').infer d e = CL_Except_ok v)
Proof
  rpt strip_tac >> drule CL_pureFns_mono >>
  disch_then (qspecl_then [`mode`,`eager`,`env`] mp_tac) >>
  simp[CL_FnsRefines_def, CL_FnsRel_PairM_def, CL_PairM_ok_def]
QED

Theorem pureFns_de:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num) (f':num).
    f <= f' ==>
    (!d a b v. (CL_pureFns mode eager env f).defeq d a b = CL_Except_ok v ==>
            (CL_pureFns mode eager env f').defeq d a b = CL_Except_ok v)
Proof
  rpt strip_tac >> drule CL_pureFns_mono >>
  disch_then (qspecl_then [`mode`,`eager`,`env`] mp_tac) >>
  simp[CL_FnsRefines_def, CL_FnsRel_PairM_def, CL_PairM_ok_def]
QED

Theorem pureFns_io:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num) (f':num).
    f <= f' ==>
    (!d e v. (CL_pureFns mode eager env f).inferIO d e = CL_Except_ok v ==>
            (CL_pureFns mode eager env f').inferIO d e = CL_Except_ok v)
Proof
  rpt strip_tac >> drule CL_pureFns_mono >>
  disch_then (qspecl_then [`mode`,`eager`,`env`] mp_tac) >>
  simp[CL_FnsRefines_def, CL_FnsRel_PairM_def, CL_PairM_ok_def]
QED

(* Lean: ConLeche.whnfCore_mono  Verify_Mono.lean:132 *)
Theorem CL_whnfCore_mono:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num) (f':num).
    f <= f' ==>
    (!(d:num) (e:CL_Expr) (r:CL_Expr) (c:bool).
       CL_whnfCore mode eager env f d e c = CL_Except_ok r ==>
       CL_whnfCore mode eager env f' d e c = CL_Except_ok r)
Proof
  rpt strip_tac >> gvs[CL3_Kernel_TypeChecker_1Theory.CL_whnfCore_def] >> drule pureFns_wc >> disch_then (qspecl_then [`mode`,`eager`,`env`] mp_tac) >> strip_tac >> res_tac
QED

(* Lean: ConLeche.whnf_mono  Verify_Mono.lean:137 *)
Theorem CL_whnf_mono:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num) (f':num).
    f <= f' ==>
    (!(d:num) (e:CL_Expr) (r:CL_Expr).
       CL_whnf mode eager env f d e = CL_Except_ok r ==> CL_whnf mode eager env f' d e = CL_Except_ok r)
Proof
  rpt strip_tac >> gvs[CL3_Kernel_TypeChecker_1Theory.CL_whnf_def] >> drule pureFns_w >> disch_then (qspecl_then [`mode`,`eager`,`env`] mp_tac) >> strip_tac >> res_tac
QED

(* Lean: ConLeche.inferTypeCore_mono  Verify_Mono.lean:142 *)
Theorem CL_inferTypeCore_mono:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num) (f':num).
    f <= f' ==>
    (!(d:num) (e:CL_Expr) (r:CL_Expr).
       CL_inferTypeCore mode eager env f d e = CL_Except_ok r ==>
       CL_inferTypeCore mode eager env f' d e = CL_Except_ok r)
Proof
  rpt strip_tac >> gvs[CL_inferTypeCore_def] >> drule pureFns_inf >> disch_then (qspecl_then [`mode`,`eager`,`env`] mp_tac) >> strip_tac >> res_tac
QED

(* Lean: ConLeche.isDefEqCore_mono  Verify_Mono.lean:147 *)
Theorem CL_isDefEqCore_mono:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num) (f':num).
    f <= f' ==>
    (!(d:num) (a:CL_Expr) (b:CL_Expr) (r:bool).
       CL_isDefEqCore mode eager env f d a b = CL_Except_ok r ==>
       CL_isDefEqCore mode eager env f' d a b = CL_Except_ok r)
Proof
  rpt strip_tac >> gvs[CL_isDefEqCore_def] >> drule pureFns_de >> disch_then (qspecl_then [`mode`,`eager`,`env`] mp_tac) >> strip_tac >> res_tac
QED

(* Lean: ConLeche.defeqArg_mono  Verify_Mono.lean:152 *)
Theorem CL_defeqArg_mono:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num) (f':num).
    f <= f' ==>
    (!(d:num) (a:CL_Expr) (ta:CL_Expr) (ty:CL_Expr) (r:bool).
       CL_defeqArg_CheckM (CL_pureFns mode eager env f) d a ta ty = CL_Except_ok r ==>
       CL_defeqArg_CheckM (CL_pureFns mode eager env f') d a ta ty = CL_Except_ok r)
Proof
  rpt strip_tac >> gvs[CL_defeqArg_def, CL_isDefEqCore_def] >> drule pureFns_de >> disch_then (qspecl_then [`mode`,`CL_argEager eager a`,`env`] mp_tac) >> strip_tac >> res_tac
QED

(* Lean: ConLeche.inferTypeIO_mono  Verify_Mono.lean:161 *)
Theorem CL_inferTypeIO_mono:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num) (f':num).
    f <= f' ==>
    (!(d:num) (e:CL_Expr) (r:CL_Expr).
       CL_inferTypeIO mode eager env f d e = CL_Except_ok r ==>
       CL_inferTypeIO mode eager env f' d e = CL_Except_ok r)
Proof
  rpt strip_tac >> gvs[CL_inferTypeIO_def] >> drule pureFns_io >> disch_then (qspecl_then [`mode`,`eager`,`env`] mp_tac) >> strip_tac >> res_tac
QED

(* Lean: ConLeche.ensureSortCore_mono  Verify_Mono.lean:166 *)
Theorem CL_ensureSortCore_mono:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num) (f':num).
    f <= f' ==>
    (!(d:num) (e:CL_Expr) (u:CL_Level).
       CL_ensureSortCore mode eager env f d e = CL_Except_ok u ==>
       CL_ensureSortCore mode eager env f' d e = CL_Except_ok u)
Proof
  rpt strip_tac >> gvs[CL_ensureSortCore_def] >> drule_then (qspecl_then [`mode`,`eager`,`env`] assume_tac) CL_pureFns_mono >> imp_res_tac CL_ensureSort_mono >> gvs[CL_MRefines_def]
QED
