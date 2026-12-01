Theory CL3_Verify_Inductives_ClassGenScope_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Kernel_ExprOps CLT3_Kernel_ExprOps CLT_Verify_Shift CL_Verify_Shift_1 CLT_Kernel_Name CL_Verify_InferLeaves_1
  CL_Verify_InferLemmas_1 CL_Verify_Abstract_1 CLT3_Kernel_Inductives_GenRec CLT_Kernel_CoreDefs
  CL_Verify_Denote_IndFrame_1 CL_Kernel_ExprOps_1 CL_Verify_Shift_2 CL3_Verify_Shift_1 CL3_Verify_Shift_2
  CL3_Verify_Inductives_NestCallSyn_1 CL3_Verify_Inductives_NestCallSyn_2 CL3_Kernel_Inductives_Positivity_1
  CL3_Kernel_Inductives_GenRec_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.ScB  Verify_Inductives_ClassGenScope.lean:52 *)
Definition CL_ScB_def:
  (CL_ScB : num -> CL_Expr -> bool) (d:num) (e:CL_Expr) <=>
    CL_Expr_WScoped d e /\ CL_Expr_looseBVarsBounded 0 e
End

(* Lean: ConLeche.ScB.mono  Verify_Inductives_ClassGenScope.lean:56 *)
Theorem CL_ScB_mono:
  !(d:num) (d':num) (e:CL_Expr). d <= d' ==> CL_ScB d e ==> CL_ScB d' e
Proof
  simp [CL_ScB_def] >> metis_tac [CL_Expr_WScoped_mono]
QED

(* Lean: ConLeche.ScB.closed  Verify_Inductives_ClassGenScope.lean:59 *)
Theorem CL_ScB_closed:
  !(e:CL_Expr). CL_ScB 0 e ==> ~CL_Expr_hasFvar e /\ CL_Expr_looseBVarsBounded 0 e
Proof
  simp [CL_ScB_def] >>
  metis_tac [CL_Expr_WScoped_fvarsBelow, CL_Expr_not_hasFvar_of_fvarsBelow_zero]
QED

(* Lean: ConLeche.ScB.sort  Verify_Inductives_ClassGenScope.lean:62 *)
Theorem CL_ScB_sort:
  !(d:num) (u:CL_Level). CL_ScB d (CL_Expr_sort u)
Proof
  simp [CL_ScB_def, CL_Expr_WScoped_def, CL_Expr_looseBVarsBounded_def]
QED

(* Lean: ConLeche.ScB.const  Verify_Inductives_ClassGenScope.lean:64 *)
Theorem CL_ScB_const:
  !(d:num) (n:CL_Name) (us:CL_Level list). CL_ScB d (CL_Expr_const n us)
Proof
  simp [CL_ScB_def, CL_Expr_WScoped_def, CL_Expr_looseBVarsBounded_def]
QED

(* Lean: ConLeche.ScB.fvar  Verify_Inductives_ClassGenScope.lean:67 *)
Theorem CL_ScB_fvar:
  !(d:num) (i:num) (ty:CL_Expr). i < d ==> CL_ScB i ty ==> CL_ScB d (CL_Expr_fvar i ty)
Proof
  simp [CL_ScB_def, CL_Expr_WScoped_def, CL_Expr_looseBVarsBounded_def]
QED

(* Lean: ConLeche.ScB.mkAppN  Verify_Inductives_ClassGenScope.lean:70 *)
Theorem CL_ScB_mkAppN:
  !(d:num) (f:CL_Expr) (xs:CL_Expr list).
    CL_ScB d f ==> (!(x:CL_Expr). MEM x xs ==> CL_ScB d x) ==> CL_ScB d (CL_Expr_mkAppN f xs)
Proof
  simp [CL_ScB_def] >>
  metis_tac [CL_Expr_WScoped_mkAppN, CL_looseBVarsBounded_mkAppN]
QED

(* Lean: ConLeche.ScB.getAppArgs  Verify_Inductives_ClassGenScope.lean:75 *)
Theorem CL_ScB_getAppArgs:
  !(d:num) (e:CL_Expr). CL_ScB d e ==> (!(x:CL_Expr). MEM x (CL_Expr_getAppArgs e) ==> CL_ScB d x)
Proof
  simp [CL_ScB_def] >>
  metis_tac [CL_Expr_WScoped_getAppArgs, CL_looseBVarsBounded_getAppArgs]
QED

(* Lean: ConLeche.ScB.of_closeTelescope  Verify_Inductives_ClassGenScope.lean:80 *)
Theorem CL_ScB_of_closeTelescope:
  !(i:num) (nds:CL_Expr list) (body:CL_Expr).
    (!(k:num) (nd:CL_Expr). oEL k nds = SOME nd ==> CL_ScB (i + k) nd) ==>
    CL_ScB (i + LENGTH nds) body ==>
    CL_ScB i (CL_closeTelescope nds i body)
Proof
  simp [CL_ScB_def] >> rpt strip_tac
  >- (irule CL_closeTelescope_wscoped >> metis_tac []) >>
  irule CL_closeTelescope_bounded >> simp [] >>
  metis_tac [MEM_EL, oEL_EQ_EL]
QED

(* Lean: ConLeche.ScB.of_closeLams  Verify_Inductives_ClassGenScope.lean:89 *)
Theorem CL_ScB_of_closeLams:
  !(i:num) (nds:CL_Expr list) (body:CL_Expr).
    (!(k:num) (nd:CL_Expr). oEL k nds = SOME nd ==> CL_ScB (i + k) nd) ==>
    CL_ScB (i + LENGTH nds) body ==>
    CL_ScB i (CL_closeLams nds i body)
Proof
  rpt gen_tac >> map_every qid_spec_tac [‘body’, ‘i’, ‘nds’] >> Induct
  >- simp [CL_closeLams_def] >>
  rpt gen_tac >> disch_tac >> disch_tac >>
  qmatch_asmsub_rename_tac ‘oEL _ (dom::ds)’ >>
  ‘!k. i + SUC k = i + 1 + k’ by decide_tac >>
  ‘CL_ScB (i + 1) (CL_closeLams ds (i + 1) body)’ by
    (qpat_x_assum ‘!j b. (∀k nd. oEL k ds = SOME nd ==> _) ==> _’
       (qspecl_then [‘i + 1’, ‘body’] mp_tac) >>
     impl_tac
     >- (rpt strip_tac >>
         ‘oEL (SUC k) (dom::ds) = SOME nd’ by simp [oEL_def] >>
         metis_tac []) >>
     metis_tac [LENGTH]) >>
  ‘CL_ScB i dom’ by
    (qpat_x_assum ‘!k nd. oEL k (dom::ds) = SOME nd ==> _’
       (qspecl_then [‘0’, ‘dom’] mp_tac) >> simp [oEL_def]) >>
  fs [CL_closeLams_def, CL_ScB_def, CL_Expr_WScoped_def,
      CL_Expr_looseBVarsBounded_def] >> conj_tac
  >- metis_tac [CL_WScoped_abstract1]
  >- (mp_tac (Q.SPECL [‘i’, ‘CL_closeLams ds (i + 1) body’, ‘0’]
                        CL_looseBVarsBounded_abstract1) >> simp [])
QED

(* Lean: ConLeche.ScB.classBinder  Verify_Inductives_ClassGenScope.lean:109 *)
Theorem CL_ScB_classBinder:
  !(d:num) (i:num) (x:CL_Expr) (ty:CL_Expr).
    x = CL_Expr_fvar i ty ==> CL_ScB d ty ==> CL_ScB d (CL_classBinder x)
Proof
  rw [CL_classBinder_def, CL_Kernel_ExprOps_1Theory.CL_Expr_fvarTypeD_def,
       CLT3_Kernel_ExprOpsTheory.CL_Expr_fvarTypeD_def]
QED

(* Lean: ConLeche.ScB.openPis  Verify_Inductives_ClassGenScope.lean:116 *)
Theorem CL_ScB_openPis:
  !(n:num) (d:num) (e:CL_Expr) (fvs:CL_Expr list) (body:CL_Expr).
    CL_openPisAtFvars n e d = SOME (fvs, body) ==>
    CL_ScB d e ==>
    LENGTH fvs = n /\
    (!(k:num) (x:CL_Expr).
       oEL k fvs = SOME x ==> (?(ty:CL_Expr). x = CL_Expr_fvar (d + k) ty /\ CL_ScB (d + k) ty)) /\
    CL_ScB (d + n) body
Proof
  pure_rewrite_tac [CL_ScB_def] >> rpt gen_tac >> disch_tac >> strip_tac >>
  drule_all CL_openPisAtFvars_WScoped >> strip_tac >>
  drule_all CL_Verify_openPisAtFvars_bounded >> strip_tac >>
  drule CL_Verify_openPisAtFvars_length >> strip_tac >> simp [] >>
  rpt strip_tac >> drule_all CL_openPisAtFvars_index >> strip_tac >>
  ‘MEM x fvs’ by metis_tac [oEL_EQ_EL, EL_MEM] >>
  qexists_tac ‘ty’ >>
  qpat_x_assum ‘!y. MEM y fvs ==> CL_Expr_WScoped _ y’ (qspec_then ‘x’ mp_tac) >>
  qpat_x_assum ‘!y. MEM y fvs ==> CL_Expr_looseBVarsBounded _ _’
    (qspec_then ‘x’ mp_tac) >>
  gvs [CL_Expr_WScoped_def, CL_Kernel_ExprOps_1Theory.CL_Expr_fvarTypeD_def,
       CLT3_Kernel_ExprOpsTheory.CL_Expr_fvarTypeD_def]
QED

(* Lean: ConLeche.ScB.binder  Verify_Inductives_ClassGenScope.lean:133 *)
Theorem CL_ScB_binder:
  !(g:CL_ClassGen) (d:num) (i:num) (x:CL_Expr) (ty:CL_Expr).
    x = CL_Expr_fvar i ty ==> CL_ScB d ty ==> CL_ScB d (CL_ClassGen_binder g x)
Proof
  rw [CL_ClassGen_binder_def, CL_Kernel_ExprOps_1Theory.CL_Expr_fvarTypeD_def, CLT3_Kernel_ExprOpsTheory.CL_Expr_fvarTypeD_def]
QED

(* Lean: ConLeche.ScB.openPis_binders  Verify_Inductives_ClassGenScope.lean:138 *)
Theorem CL_ScB_openPis_binders:
  !(n:num) (d:num) (e:CL_Expr) (fvs:CL_Expr list) (body:CL_Expr) (f:CL_Expr -> CL_Expr).
    (!(x:CL_Expr). f x = CL_Expr_fvarTypeD x) ==>
    CL_openPisAtFvars n e d = SOME (fvs, body) ==>
    CL_ScB d e ==>
    (!(k:num) (nd:CL_Expr). oEL k (MAP f fvs) = SOME nd ==> CL_ScB (d + k) nd)
Proof
  rpt strip_tac >> drule_all CL_ScB_openPis >> strip_tac >>
  fs [oEL_EQ_EL, EL_MAP] >>
  ‘?ty. EL k fvs = CL_Expr_fvar (d + k) ty /\ CL_ScB (d + k) ty’ by
    metis_tac [oEL_EQ_EL] >> fs [CL_Kernel_ExprOps_1Theory.CL_Expr_fvarTypeD_def, CLT3_Kernel_ExprOpsTheory.CL_Expr_fvarTypeD_def]
QED

(* Lean: ConLeche.ScB.of_instPisWith  Verify_Inductives_ClassGenScope.lean:156 *)
Theorem CL_ScB_of_instPisWith:
  !(d:num) (ass:CL_Expr list) (t:CL_Expr) (r:CL_Expr).
    CL_instPisWith ass t = SOME r ==> CL_ScB d t ==> (!(a:CL_Expr). MEM a ass ==> CL_ScB d a) ==> CL_ScB d r
Proof
  gen_tac >> Induct_on ‘ass’
  >- simp [CL_instPisWith_def] >>
  rpt gen_tac >> Cases_on ‘t’ >> simp [CL_instPisWith_def] >>
  rpt strip_tac >>
  qmatch_asmsub_abbrev_tac ‘CL_instPisWith ass inner = SOME r’ >>
  ‘CL_ScB d h’ by metis_tac [] >>
  ‘CL_ScB d inner’ by
    (unabbrev_all_tac >> fs [CL_ScB_def, CL_Expr_WScoped_def,
                            CL_Expr_looseBVarsBounded_def] >>
     simp [CL_Expr_WScoped_instantiate1_gen] >>
     qpat_x_assum ‘CL_Expr_looseBVarsBounded 0 h’
       (qspecl_then [‘C0’, ‘0’] mp_tac o
        MATCH_MP CL_Expr_looseBVarsBounded_instantiate1_gen) >> simp []) >>
  metis_tac []
QED
