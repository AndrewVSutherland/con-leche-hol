Theory CL3_Verify_PairM_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Core CLT3_Kernel_Env CLT3_Kernel_Error
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name CL_T3InstancesPairM CL_T3PairM CL_T3FEnvOk CL_T3TeleS
  CL_T3Triple CLT_Kernel_ExprOps CL3_Kernel_Core_1 CL3_Kernel_Core_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.MonadRel  Verify_PairM.lean:25 *)
(* erased: structure with the polymorphic field R; its only instance refinesRel is rel.R x y = CL_PairM_ok (x, y), laws CL_PairM_ok_pure/_bind/_throw (CL_T3PairM) *)

(* Lean: ConLeche.PairM  Verify_PairM.lean:42 *)
(* erased: type abbreviation: unfolded at each use *)

(* Lean: ConLeche.PairM.instMonad  Verify_PairM.lean:50 *)
(* erased: no instance constants; pure/bind = CL_PairM_pure/CL_PairM_bind (CL_T3PairM) *)

(* Lean: ConLeche.PairM.instMonadExceptOfCheckError  Verify_PairM.lean:56 *)
(* erased: throw = CL_PairM_throw (CL_T3PairM); the tryCatch stub is never used (bodies never catch), no constant *)

(* Lean: ConLeche.PairM.fst_bind  Verify_PairM.lean:64 *)
Theorem CL_PairM_fst_bind_PairM:
  !(x:(CL_CheckError, 'alpha) CL_Except # (CL_CheckError, 'alpha) CL_Except).
    CL_PairM_ok x ==>
    (!(f:'alpha -> (CL_CheckError, 'beta) CL_Except # (CL_CheckError, 'beta) CL_Except).
       (!(a0:'alpha). CL_PairM_ok (f a0)) ==>
       FST (CL_PairM_bind x f) = CL_Except_bind (FST x) (\(a:'alpha). FST (f a)))
Proof
  simp [CL_PairM_bind_def]
QED

(* Lean: ConLeche.PairM.snd_bind  Verify_PairM.lean:68 *)
Theorem CL_PairM_snd_bind_PairM:
  !(x:(CL_CheckError, 'alpha) CL_Except # (CL_CheckError, 'alpha) CL_Except).
    CL_PairM_ok x ==>
    (!(f:'alpha -> (CL_CheckError, 'beta) CL_Except # (CL_CheckError, 'beta) CL_Except).
       (!(a0:'alpha). CL_PairM_ok (f a0)) ==>
       SND (CL_PairM_bind x f) = CL_Except_bind (SND x) (\(a:'alpha). SND (f a)))
Proof
  simp [CL_PairM_bind_def]
QED

(* Lean: ConLeche.PairM.fst_ite  Verify_PairM.lean:78 *)
Theorem CL_PairM_fst_ite_PairM:
  !(c:bool) (x:(CL_CheckError, 'alpha) CL_Except # (CL_CheckError, 'alpha) CL_Except).
    CL_PairM_ok x ==>
    (!(y:(CL_CheckError, 'alpha) CL_Except # (CL_CheckError, 'alpha) CL_Except).
       CL_PairM_ok y ==> FST (if c then x else y) = (if c then FST x else FST y))
Proof
  Cases >> simp []
QED

(* Lean: ConLeche.PairM.snd_ite  Verify_PairM.lean:83 *)
Theorem CL_PairM_snd_ite_PairM:
  !(c:bool) (x:(CL_CheckError, 'alpha) CL_Except # (CL_CheckError, 'alpha) CL_Except).
    CL_PairM_ok x ==>
    (!(y:(CL_CheckError, 'alpha) CL_Except # (CL_CheckError, 'alpha) CL_Except).
       CL_PairM_ok y ==> SND (if c then x else y) = (if c then SND x else SND y))
Proof
  Cases >> simp []
QED

(* Lean: ConLeche.FnsRel  Verify_PairM.lean:90 *)
Definition CL_FnsRel_PairM_def:
  (CL_FnsRel_PairM : CL_CoreFns_CheckM -> CL_CoreFns_CheckM -> bool) (r1:CL_CoreFns_CheckM)
    (r2:CL_CoreFns_CheckM) <=>
    (!(c:bool) (d:num) (e:CL_Expr). CL_PairM_ok (r1.whnfCore c d e, r2.whnfCore c d e)) /\
    (!(d:num) (e:CL_Expr). CL_PairM_ok (r1.whnf d e, r2.whnf d e)) /\
    (!(d:num) (e:CL_Expr). CL_PairM_ok (r1.infer d e, r2.infer d e)) /\
    (!(d:num) (a:CL_Expr) (b:CL_Expr). CL_PairM_ok (r1.defeq d a b, r2.defeq d a b)) /\
    (!(d:num) (a:CL_Expr) (b:CL_Expr). CL_PairM_ok (r1.defeqE d a b, r2.defeqE d a b)) /\
    (!(d:num) (e:CL_Expr). CL_PairM_ok (r1.inferIO d e, r2.inferIO d e))
End

(* Lean: ConLeche.FnsRel.ioView  Verify_PairM.lean:101 *)
Theorem CL_FnsRel_ioView_PairM:
  !(r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==> CL_FnsRel_PairM (CL_CoreFns_ioView_CheckM r1) (CL_CoreFns_ioView_CheckM r2)
Proof
  simp [CL_FnsRel_PairM_def, CL_CoreFns_ioView_CheckM_def]
QED

(* Lean: ConLeche.pairFns  Verify_PairM.lean:108 *)
Definition CL_pairFns_PairM_def:
  (CL_pairFns_PairM : CL_CoreFns_CheckM -> CL_CoreFns_CheckM -> CL_CoreFns_PairM) (r1:CL_CoreFns_CheckM)
    (r2:CL_CoreFns_CheckM) =
    <| whnfCore := (\(c:bool) (d:num) (e:CL_Expr). (r1.whnfCore c d e, r2.whnfCore c d e)) ;
       whnf := (\(d:num) (e:CL_Expr). (r1.whnf d e, r2.whnf d e)) ;
       infer := (\(d:num) (e:CL_Expr). (r1.infer d e, r2.infer d e)) ;
       defeq := (\(d:num) (a:CL_Expr) (b:CL_Expr). (r1.defeq d a b, r2.defeq d a b)) ;
       defeqE := (\(d:num) (a:CL_Expr) (b:CL_Expr). (r1.defeqE d a b, r2.defeqE d a b)) ;
       inferIO := (\(d:num) (e:CL_Expr). (r1.inferIO d e, r2.inferIO d e)) |>
End

Theorem PairM_projection_if[local]:
  (FST (if c then x else y) = (if c then FST x else FST y)) /\
  (SND (if c then x else y) = (if c then SND x else SND y))
Proof
  Cases_on ‘c’ >> simp []
QED

(* Lean: ConLeche.iotaCertsFull_fst  Verify_PairM.lean:123 *)
Theorem CL_iotaCertsFull_fst_PairM:
  !(r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(env:CL_Env) (d:num) (ty:CL_Expr) (args:CL_Expr list).
       FST (CL_iotaCertsFull_PairM (CL_pairFns_PairM r1 r2) env d ty args) =
         CL_iotaCertsFull_CheckM r1 env d ty args)
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> qid_spec_tac ‘ty’ >>
  Induct_on ‘args’
  >- simp [CL_iotaCertsFull_PairM_def, CL_iotaCertsFull_CheckM_def,
           CL_PairM_pure_def] >>
  gen_tac >> Cases_on ‘ty’ >>
  simp [CL_iotaCertsFull_PairM_def, CL_iotaCertsFull_CheckM_def,
        CL_PairM_bind_def, CL_PairM_pure_def,
        CL_pairFns_PairM_def, PairM_projection_if]
QED

(* Lean: ConLeche.iotaCertsFull_snd  Verify_PairM.lean:153 *)
Theorem CL_iotaCertsFull_snd_PairM:
  !(r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(env:CL_Env) (d:num) (ty:CL_Expr) (args:CL_Expr list).
       SND (CL_iotaCertsFull_PairM (CL_pairFns_PairM r1 r2) env d ty args) =
         CL_iotaCertsFull_CheckM r2 env d ty args)
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> qid_spec_tac ‘ty’ >>
  Induct_on ‘args’
  >- simp [CL_iotaCertsFull_PairM_def, CL_iotaCertsFull_CheckM_def,
           CL_PairM_pure_def] >>
  gen_tac >> Cases_on ‘ty’ >>
  simp [CL_iotaCertsFull_PairM_def, CL_iotaCertsFull_CheckM_def,
        CL_PairM_bind_def, CL_PairM_pure_def,
        CL_pairFns_PairM_def, PairM_projection_if]
QED

(* Lean: ConLeche.defEqList_fst  Verify_PairM.lean:183 *)
Theorem CL_defEqList_fst_PairM:
  !(r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(env:CL_Env) (d:num) (ass:CL_Expr list) (bs:CL_Expr list).
       FST (CL_defEqList_PairM (CL_pairFns_PairM r1 r2) env d ass bs) = CL_defEqList_CheckM r1 env d ass bs)
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> qid_spec_tac ‘bs’ >>
  Induct_on ‘ass’ >> Cases_on ‘bs’ >>
  simp [CL_defEqList_PairM_def, CL_defEqList_CheckM_def,
        CL_PairM_bind_def, CL_PairM_pure_def,
        CL_pairFns_PairM_def, PairM_projection_if]
QED

(* Lean: ConLeche.defEqList_snd  Verify_PairM.lean:207 *)
Theorem CL_defEqList_snd_PairM:
  !(r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(env:CL_Env) (d:num) (ass:CL_Expr list) (bs:CL_Expr list).
       SND (CL_defEqList_PairM (CL_pairFns_PairM r1 r2) env d ass bs) = CL_defEqList_CheckM r2 env d ass bs)
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> qid_spec_tac ‘bs’ >>
  Induct_on ‘ass’ >> Cases_on ‘bs’ >>
  simp [CL_defEqList_PairM_def, CL_defEqList_CheckM_def,
        CL_PairM_bind_def, CL_PairM_pure_def,
        CL_pairFns_PairM_def, PairM_projection_if]
QED

(* Lean: ConLeche.defeqBindersInner_fst  Verify_PairM.lean:231 *)
Theorem CL_defeqBindersInner_fst_PairM:
  !(mode:CL_CheckMode) (r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(lam:bool) (d:num) (b1:CL_Expr) (b2:CL_Expr).
       FST (CL_defeqBindersInner_PairM mode (CL_pairFns_PairM r1 r2) lam d b1 b2) =
         CL_defeqBindersInner_CheckM mode r1 lam d b1 b2)
Proof
  simp [CL_defeqBindersInner_PairM_def, CL_defeqBindersInner_CheckM_def,
        CL_PairM_bind_def, CL_PairM_pure_def,
        CL_pairFns_PairM_def, PairM_projection_if]
QED

(* Lean: ConLeche.defeqDomain_fst  Verify_PairM.lean:241 *)
Theorem CL_defeqDomain_fst_PairM:
  !(r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(d:num) (fvs:CL_Expr list) (ty1:CL_Expr) (ty2:CL_Expr) (dom2:CL_Expr).
       FST (CL_defeqDomain_PairM (CL_pairFns_PairM r1 r2) d fvs ty1 ty2 dom2) =
         CL_defeqDomain_CheckM r1 d fvs ty1 ty2 dom2)
Proof
  simp [CL_defeqDomain_PairM_def, CL_defeqDomain_CheckM_def,
        CL_pairFns_PairM_def, CL_PairM_pure_def, PairM_projection_if]
QED

(* Lean: ConLeche.defeqBinders_fst  Verify_PairM.lean:247 *)
Theorem CL_defeqBinders_fst_PairM:
  !(mode:CL_CheckMode) (r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(lam:bool) (fuel:num) (d:num) (fvs:CL_Expr list) (ty1:CL_Expr) (body1:CL_Expr) (ty2:CL_Expr) (body2:CL_Expr).
       FST (CL_defeqBinders_PairM mode (CL_pairFns_PairM r1 r2) lam fuel d fvs ty1 body1 ty2 body2) =
         CL_defeqBinders_CheckM mode r1 lam fuel d fvs ty1 body1 ty2 body2)
Proof
  rpt gen_tac >> strip_tac >> gen_tac >> Induct_on ‘fuel’ >> rpt gen_tac >>
  Cases_on ‘CL_Expr_binderPairQ lam body1 body2’ >>
  simp [Once CL_defeqBinders_PairM_def, Once CL_defeqBinders_CheckM_def,
        CL_PairM_bind_def, CL_PairM_pure_def, PairM_projection_if,
        CL_defeqDomain_fst_PairM, CL_defeqBindersInner_fst_PairM] >>
  PairCases_on ‘x’ >>
  simp [PairM_projection_if]
QED

(* Lean: ConLeche.defeqBindersInner_snd  Verify_PairM.lean:264 *)
Theorem CL_defeqBindersInner_snd_PairM:
  !(mode:CL_CheckMode) (r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(lam:bool) (d:num) (b1:CL_Expr) (b2:CL_Expr).
       SND (CL_defeqBindersInner_PairM mode (CL_pairFns_PairM r1 r2) lam d b1 b2) =
         CL_defeqBindersInner_CheckM mode r2 lam d b1 b2)
Proof
  simp [CL_defeqBindersInner_PairM_def, CL_defeqBindersInner_CheckM_def,
        CL_PairM_bind_def, CL_PairM_pure_def,
        CL_pairFns_PairM_def, PairM_projection_if]
QED

(* Lean: ConLeche.defeqDomain_snd  Verify_PairM.lean:274 *)
Theorem CL_defeqDomain_snd_PairM:
  !(r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(d:num) (fvs:CL_Expr list) (ty1:CL_Expr) (ty2:CL_Expr) (dom2:CL_Expr).
       SND (CL_defeqDomain_PairM (CL_pairFns_PairM r1 r2) d fvs ty1 ty2 dom2) =
         CL_defeqDomain_CheckM r2 d fvs ty1 ty2 dom2)
Proof
  simp [CL_defeqDomain_PairM_def, CL_defeqDomain_CheckM_def,
        CL_pairFns_PairM_def, CL_PairM_pure_def, PairM_projection_if]
QED
