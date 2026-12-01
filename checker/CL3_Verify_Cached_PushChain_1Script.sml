Theory CL3_Verify_Cached_PushChain_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Kernel_Name CLT3_Kernel_FEnv CL_Kernel_Name_1 CLT3_Kernel_Inductives_BlockInstall
  CLT3_Kernel_Inductives_BlockShape CLT3_Cached_IndBlock CL3_Verify_EnvBound_1 CL3_Verify_CheckerF_1
  CL3_Verify_CheckerF_2 CL3_Verify_CheckerF_3 CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3
  CL3_Verify_Cached_IndBlockC_1 CL3_Verify_Cached_IndBlockC_2 CL3_Kernel_Inductives_SumInstall_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.PushChain  Verify_Cached_PushChain.lean:42 *)
Definition CL_Cached_PushChain_def:
  (CL_Cached_PushChain : CL_Env -> CL_FEnv -> bool) (env:CL_Env) (fe':CL_FEnv) <=>
    fe' = CL_mkFEnv fe'.env /\
    (?(new:CL_ConstantInfo list).
       fe'.env.consts = new ++ env.consts /\
       ALL_DISTINCT (MAP (\(x:CL_ConstantInfo). CL_ConstantInfo_name x) new) /\
       (!(c:CL_ConstantInfo). MEM c new ==> CL_Env_findQ env (CL_ConstantInfo_name c) = NONE)) /\
    (CL_NodupNames env ==> CL_NodupNames fe'.env) /\
    (?(newQ:CL_ProjTable list).
       fe'.env.tables = newQ ++ env.tables /\
       (!(t:CL_ProjTable). MEM t newQ ==> CL_Env_findQ env t.structName = NONE))
End

(* Lean: ConLeche.Cached.PushChain.refl  Verify_Cached_PushChain.lean:55 *)
Theorem CL_Cached_PushChain_refl:
  !(env:CL_Env). CL_Cached_PushChain env (CL_mkFEnv env)
Proof
simp [CL_Cached_PushChain_def, CL_mkFEnv_env] >> conj_tac >> qexists_tac ‘[]’ >> simp []
QED

(* Lean: ConLeche.Cached.PushChain.canon  Verify_Cached_PushChain.lean:58 *)
Theorem CL_Cached_PushChain_canon:
  !(env:CL_Env) (fe:CL_FEnv). CL_FEnv_ok fe ==> CL_Cached_PushChain env fe ==> fe = CL_mkFEnv fe.env
Proof
simp [CL_Cached_PushChain_def]
QED

(* Lean: ConLeche.Cached.PushChain.self  Verify_Cached_PushChain.lean:61 *)
Theorem CL_Cached_PushChain_self:
  !(fe:CL_FEnv). CL_FEnv_ok fe ==> fe = CL_mkFEnv fe.env ==> CL_Cached_PushChain fe.env fe
Proof
rpt strip_tac >>
  qpat_x_assum ‘fe = _’ (fn th => CONV_TAC (RAND_CONV (REWR_CONV th))) >>
  simp [CL_Cached_PushChain_refl]
QED

(* Lean: ConLeche.Cached.PushChain.find?  Verify_Cached_PushChain.lean:65 *)
Theorem CL_Cached_PushChain_findQ:
  !(env:CL_Env) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    CL_Cached_PushChain env fe ==>
    (!(n:CL_Name). CL_FEnv_findQ fe n = CL_Env_findQ fe.env n)
Proof
rpt strip_tac >>
  drule_all CL_Cached_PushChain_canon >> disch_tac >>
  metis_tac [CL_mkFEnv_findQ]
QED

(* Lean: ConLeche.Cached.Env.find?_none_notin  Verify_Cached_PushChain.lean:71 *)
Theorem CL_Cached_Env_findQ_none_notin:
  !(env:CL_Env) (n:CL_Name).
    CL_Env_findQ env n = NONE ==> ~MEM n (MAP (\(x:CL_ConstantInfo). CL_ConstantInfo_name x) env.consts)
Proof
simp [CL_Env_findQ_def] >> rpt gen_tac >>
  Q.SPEC_TAC (‘env.consts:CL_ConstantInfo list’, ‘cs:CL_ConstantInfo list’) >>
  Induct >> rw [FIND_thm] >> metis_tac []
QED

Theorem PushChain_find_append_none:
  !xs ys (P:'a -> bool). FIND P (xs ++ ys) = NONE ==> FIND P ys = NONE
Proof
  Induct >> rw [FIND_thm]
QED

(* Lean: ConLeche.Cached.PushChain.find?_none  Verify_Cached_PushChain.lean:79 *)
Theorem CL_Cached_PushChain_findQ_none:
  !(env:CL_Env) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    CL_Cached_PushChain env fe ==>
    (!(n:CL_Name). CL_FEnv_findQ fe n = NONE ==> CL_Env_findQ env n = NONE)
Proof
rpt gen_tac >> strip_tac >> disch_tac >> rpt gen_tac >>
  ‘CL_FEnv_findQ fe n = CL_Env_findQ fe.env n’ by metis_tac [CL_Cached_PushChain_findQ] >>
  fs [CL_Cached_PushChain_def, CL_Env_findQ_def] >>
  metis_tac [PushChain_find_append_none]
QED

Theorem PushChain_push_env:
  (CL_FEnv_push fe ci).env =
    <| consts := ci :: fe.env.consts; tables := fe.env.tables |>
Proof
  simp [CL_FEnv_push_def]
QED

Theorem PushChain_env_eta:
  <| consts := env.consts; tables := env.tables |> = env
Proof
simp [CL_Env_component_equality]
QED

Theorem PushChain_push_canon:
  fe = CL_mkFEnv fe.env ==>
  CL_FEnv_push fe ci = CL_mkFEnv (CL_FEnv_push fe ci).env
Proof
  simp [PushChain_push_env] >> disch_tac >>
  first_x_assum (fn th => CONV_TAC (LAND_CONV (RATOR_CONV (RAND_CONV (REWR_CONV th))))) >>
  simp [CL_push_mkFEnv]
QED

Theorem PushChain_canon_find:
  fe = CL_mkFEnv fe.env ==> CL_FEnv_findQ fe n = CL_Env_findQ fe.env n
Proof
  disch_tac >>
  first_x_assum (fn th => CONV_TAC (LAND_CONV (RATOR_CONV (RAND_CONV (REWR_CONV th))))) >>
  simp [CL_mkFEnv_findQ]
QED

(* Lean: ConLeche.Cached.PushChain.push  Verify_Cached_PushChain.lean:91 *)
Theorem CL_Cached_PushChain_push:
  !(env:CL_Env) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    CL_Cached_PushChain env fe ==>
    (!(ci:CL_ConstantInfo).
       CL_FEnv_findQ fe (CL_ConstantInfo_name ci) = NONE ==> CL_Cached_PushChain env (CL_FEnv_push fe ci))
Proof
rpt strip_tac >>
  ‘CL_Env_findQ env (CL_ConstantInfo_name ci) = NONE’ by
    metis_tac [CL_Cached_PushChain_findQ_none] >>
  ‘~MEM (CL_ConstantInfo_name ci) (MAP (\x:CL_ConstantInfo. CL_ConstantInfo_name x) fe.env.consts)’ by
    metis_tac [CL_Cached_PushChain_findQ, CL_Cached_Env_findQ_none_notin] >>
  qpat_x_assum ‘CL_Cached_PushChain env fe’
    (strip_assume_tac o REWRITE_RULE [CL_Cached_PushChain_def]) >>
  REWRITE_TAC [CL_Cached_PushChain_def] >> rpt conj_tac
  >| [metis_tac [PushChain_push_canon],
      qexists_tac ‘ci :: new’ >> fs [PushChain_push_env, MAP_APPEND] >> metis_tac [],
      disch_tac >> ‘CL_NodupNames fe.env’ by metis_tac [] >>
      gvs [PushChain_push_env, CL_NodupNames_def, MAP_APPEND],
      simp [PushChain_push_env] >> metis_tac []]
QED

(* Lean: ConLeche.Cached.find?_none_push  Verify_Cached_PushChain.lean:119 *)
Theorem CL_Cached_findQ_none_push:
  !(fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(ci:CL_ConstantInfo) (n:CL_Name).
       fe = CL_mkFEnv fe.env ==>
       CL_FEnv_findQ (CL_FEnv_push fe ci) n = NONE ==>
       CL_ConstantInfo_name ci <> n /\ CL_FEnv_findQ fe n = NONE)
Proof
rpt strip_tac >>
  ‘CL_FEnv_findQ (CL_FEnv_push fe ci) n = CL_Env_findQ (CL_FEnv_push fe ci).env n’ by
    metis_tac [PushChain_push_canon, PushChain_canon_find] >>
  ‘CL_FEnv_findQ fe n = CL_Env_findQ fe.env n’ by
    metis_tac [PushChain_canon_find] >>
  fs [PushChain_push_env, CL_Env_findQ_cons, PushChain_env_eta] >>
  Cases_on ‘CL_ConstantInfo_name ci = n’ >> fs []
QED

Theorem PushChain_pushTable_env:
  (CL_FEnv_pushTable fe t).env =
    <| consts := fe.env.consts; tables := t :: fe.env.tables |>
Proof
  simp [CL_FEnv_pushTable_def]
QED

Theorem PushChain_pushTable_mk:
  CL_FEnv_pushTable (CL_mkFEnv env) t =
    CL_mkFEnv <|consts := env.consts; tables := t :: env.tables|>
Proof
  simp [CL_FEnv_pushTable_def, CL_mkFEnv_def, CL_FEnv_ofParts_def, CL_mkTblsGo_def]
QED

Theorem PushChain_pushTable_canon:
  fe = CL_mkFEnv fe.env ==>
  CL_FEnv_pushTable fe t = CL_mkFEnv (CL_FEnv_pushTable fe t).env
Proof
  simp [PushChain_pushTable_env] >> disch_tac >>
  first_x_assum (fn th => CONV_TAC (LAND_CONV (RATOR_CONV (RAND_CONV (REWR_CONV th))))) >>
  simp [PushChain_pushTable_mk]
QED

(* Lean: ConLeche.Cached.PushChain.pushTable  Verify_Cached_PushChain.lean:135 *)
Theorem CL_Cached_PushChain_pushTable:
  !(env:CL_Env) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    CL_Cached_PushChain env fe ==>
    (!(t:CL_ProjTable).
       CL_Env_findQ env t.structName = NONE ==> CL_Cached_PushChain env (CL_FEnv_pushTable fe t))
Proof
rpt strip_tac >>
  qpat_x_assum ‘CL_Cached_PushChain env fe’
    (strip_assume_tac o REWRITE_RULE [CL_Cached_PushChain_def]) >>
  REWRITE_TAC [CL_Cached_PushChain_def] >> rpt conj_tac
  >| [metis_tac [PushChain_pushTable_canon],
      qexists_tac ‘new’ >> gvs [PushChain_pushTable_env],
      disch_tac >> ‘CL_NodupNames fe.env’ by metis_tac [] >>
      gvs [PushChain_pushTable_env, CL_NodupNames_def],
      qexists_tac ‘t :: newQ’ >> gvs [PushChain_pushTable_env] >> metis_tac []]
QED

(* Lean: ConLeche.Cached.FreshNames  Verify_Cached_PushChain.lean:150 *)
Definition CL_Cached_FreshNames_def:
  (CL_Cached_FreshNames : CL_Env -> CL_Name list -> bool) (env:CL_Env) (ns:CL_Name list) <=>
    ALL_DISTINCT ns /\ (!(n:CL_Name). MEM n ns ==> CL_Env_findQ env n = NONE)
End

(* Lean: ConLeche.Cached.FreshNames.step  Verify_Cached_PushChain.lean:155 *)
Theorem CL_Cached_FreshNames_step:
  !(env:CL_Env) (c:CL_ConstantInfo) (ns:CL_Name list).
    CL_Cached_FreshNames env (CL_ConstantInfo_name c :: ns) ==>
    CL_Cached_FreshNames <| consts := (c :: env.consts) ; tables := env.tables |> ns
Proof
simp [CL_Cached_FreshNames_def, CL_Env_findQ_cons, PushChain_env_eta] >>
  rw [] >> metis_tac []
QED

(* Lean: ConLeche.Cached.consBlockIndsF_push  Verify_Cached_PushChain.lean:176 *)
Theorem CL_Cached_consBlockIndsF_push:
  !(p1:CL_BlockShape) (isRec:bool) (env:CL_Env) (formers:CL_ConstantVal list) (i:num) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    CL_Cached_PushChain env fe ==>
    CL_Cached_FreshNames fe.env (MAP (\(x:CL_ConstantVal). x.name) formers) ==>
    CL_Cached_PushChain env (CL_Cached_consBlockIndsF p1 isRec formers i fe)
Proof
ntac 3 gen_tac >> Induct_on ‘formers’ >> simp [CL_Cached_consBlockIndsF_def] >>
  rpt gen_tac >> strip_tac >> strip_tac >> strip_tac >>
  qabbrev_tac ‘ci = CL_ConstantInfo_indInfo h (CL_blockCapsAt p1 i isRec)’ >>
  ‘CL_ConstantInfo_name ci = h.name’ by
    simp [Abbr ‘ci’, CL_ConstantInfo_name_def, CL_ConstantInfo_toConstantVal_def] >>
  ‘CL_FEnv_findQ fe (CL_ConstantInfo_name ci) = NONE’ by
    (fs [CL_Cached_FreshNames_def] >> metis_tac [CL_Cached_PushChain_findQ]) >>
  ‘CL_Cached_FreshNames (CL_FEnv_push fe ci).env (MAP (\x:CL_ConstantVal. x.name) formers)’ by
    (simp [PushChain_push_env] >> irule CL_Cached_FreshNames_step >> fs []) >>
  first_x_assum irule >> metis_tac [CL_FEnv_ok_push, CL_Cached_PushChain_push]
QED

(* Lean: ConLeche.Cached.consBlockIndsF_find?_none  Verify_Cached_PushChain.lean:189 *)
Theorem CL_Cached_consBlockIndsF_findQ_none:
  !(p1:CL_BlockShape) (isRec:bool) (n:CL_Name) (cvs:CL_ConstantVal list) (i:num) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    fe = CL_mkFEnv fe.env ==>
    CL_FEnv_findQ (CL_Cached_consBlockIndsF p1 isRec cvs i fe) n = NONE ==>
    ~MEM n (MAP (\(x:CL_ConstantVal). x.name) cvs) /\ CL_FEnv_findQ fe n = NONE
Proof
ntac 3 gen_tac >> Induct_on ‘cvs’ >> simp [CL_Cached_consBlockIndsF_def] >>
  rpt strip_tac >>
  qabbrev_tac ‘ci = CL_ConstantInfo_indInfo h (CL_blockCapsAt p1 i isRec)’ >>
  ‘CL_ConstantInfo_name ci = h.name’ by
    simp [Abbr ‘ci’, CL_ConstantInfo_name_def, CL_ConstantInfo_toConstantVal_def] >>
  ‘~MEM n (MAP (\x:CL_ConstantVal. x.name) cvs) /\ CL_FEnv_findQ (CL_FEnv_push fe ci) n = NONE’ by
    metis_tac [CL_FEnv_ok_push, PushChain_push_canon] >>
  metis_tac [CL_Cached_findQ_none_push]
QED

(* Lean: ConLeche.Cached.consSumCtorsF_find?_none  Verify_Cached_PushChain.lean:206 *)
Theorem CL_Cached_consSumCtorsF_findQ_none:
  !(nP:num) (TT:CL_Name) (n:CL_Name) (cs:(CL_ConstantVal # num) list) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    fe = CL_mkFEnv fe.env ==>
    CL_FEnv_findQ (CL_Cached_consSumCtorsF nP TT cs fe) n = NONE ==>
    ~MEM n (MAP (\(x:CL_ConstantVal # num). (FST x).name) cs) /\ CL_FEnv_findQ fe n = NONE
Proof
ntac 3 gen_tac >> Induct_on ‘cs’ >> simp [CL_Cached_consSumCtorsF_def] >>
  rpt strip_tac >>
  qabbrev_tac ‘ci = CL_ConstantInfo_ctorInfo (FST h) nP (SND h) TT’ >>
  ‘CL_ConstantInfo_name ci = (FST h).name’ by
    simp [Abbr ‘ci’, CL_ConstantInfo_name_def, CL_ConstantInfo_toConstantVal_def] >>
  ‘~MEM n (MAP (\x:CL_ConstantVal # num. (FST x).name) cs) /\ CL_FEnv_findQ (CL_FEnv_push fe ci) n = NONE’ by
    metis_tac [CL_FEnv_ok_push, PushChain_push_canon] >>
  metis_tac [CL_Cached_findQ_none_push]
QED

(* Lean: ConLeche.Cached.consBlockCtorsF_find?_none  Verify_Cached_PushChain.lean:223 *)
Theorem CL_Cached_consBlockCtorsF_findQ_none:
  !(nP:num) (n:CL_Name) (gs:(CL_Name # (CL_ConstantVal # num) list) list) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    fe = CL_mkFEnv fe.env ==>
    CL_FEnv_findQ (CL_Cached_consBlockCtorsF nP gs fe) n = NONE ==>
    ~MEM n
       (MAP (\(x:CL_ConstantVal # num). (FST x).name)
          (FLAT (MAP (\(x:CL_Name # (CL_ConstantVal # num) list). SND x) gs))) /\
    CL_FEnv_findQ fe n = NONE
Proof
ntac 2 gen_tac >> Induct_on ‘gs’ >> simp [CL_Cached_consBlockCtorsF_def] >>
  gen_tac >> PairCases_on ‘h’ >> simp [CL_Cached_consBlockCtorsF_def, MAP_APPEND] >>
  rpt strip_tac >>
  qabbrev_tac ‘next = CL_Cached_consSumCtorsF nP h0 h1 fe’ >>
  ‘next = CL_mkFEnv (CL_consSumCtors nP h0 h1 fe.env)’ by
    metis_tac [Abbr ‘next’, CL_Cached_consSumCtorsF_mkFEnv] >>
  ‘CL_FEnv_ok next /\ next = CL_mkFEnv next.env’ by
    metis_tac [CL_mkFEnv_env, CL_FEnv_ok_mkFEnv] >>
  ‘~MEM n (MAP (\x:CL_ConstantVal # num. (FST x).name) (FLAT (MAP (\x:CL_Name # (CL_ConstantVal # num) list. SND x) gs))) /\
     CL_FEnv_findQ next n = NONE’ by metis_tac [] >>
  metis_tac [Abbr ‘next’, CL_Cached_consSumCtorsF_findQ_none]
QED
