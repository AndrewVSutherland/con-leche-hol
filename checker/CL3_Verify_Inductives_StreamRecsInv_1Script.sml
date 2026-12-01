Theory CL3_Verify_Inductives_StreamRecsInv_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT3_Kernel_Inductives_RecCheck CLT_Kernel_Env CLT3_Kernel_Inductives_BlockShape CLT_Kernel_Name
  CLT_Kernel_ExprOps CL_Kernel_Expr_2 CL_Kernel_Expr_1 CLT3_Kernel_Error CLT3_Kernel_Name CL_Kernel_Name_1
  CLT3_Kernel_FEnv CLT3_Kernel_CheckerBase CL3_Verify_Inductives_BlockWF_1 CL3_Verify_Inductives_BlockWF_2
  CL3_Verify_Inductives_BlockWF_3 CL3_Verify_Inductives_BlockWF_4 CL3_Kernel_Inductives_BlockInstall_1
  CL3_Kernel_Inductives_RecCheck_1 CL3_Kernel_Inductives_BlockTail_1 CL3_Kernel_Inductives_StreamRecs_1
  CL3_Verify_ExceptBind_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.streamRecs  Verify_Inductives_StreamRecsInv.lean:21 *)
Definition CL_streamRecs_def:
  (CL_streamRecs : CL_RecShape list -> (CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list -> (CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list)
    (recs:CL_RecShape list)
    (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) =
    MAP2
      (\(rc:CL_RecShape) (g:CL_ConstantVal # (CL_TargetMajor # CL_Expr list)).
         (let xsrc = FST g in
          (<| name := xsrc.name ; levelParams := xsrc.levelParams ; type := rc.cvR.type |> : CL_ConstantVal),
          (FST (SND g), MAP (\(x:CL_RecRule). x.rhs) rc.rules)))
      recs
      out
End

(* Lean: ConLeche.streamRecs_length  Verify_Inductives_StreamRecsInv.lean:29 *)
Theorem CL_streamRecs_length:
  !(recs:CL_RecShape list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list).
    LENGTH out = LENGTH recs ==> LENGTH (CL_streamRecs recs out) = LENGTH out
Proof
  simp [CL_streamRecs_def, MIN_DEF]
QED

(* Lean: ConLeche.streamRecs_getElem?  Verify_Inductives_StreamRecsInv.lean:34 *)
Theorem CL_streamRecs_getElemQ:
  !(recs:CL_RecShape list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (j:num) (oo:CL_ConstantVal # (CL_TargetMajor # CL_Expr list)).
    oEL j (CL_streamRecs recs out) = SOME oo ==>
    (?(rc:CL_RecShape) (g:CL_ConstantVal # (CL_TargetMajor # CL_Expr list)).
       oEL j recs = SOME rc /\
       oEL j out = SOME g /\
       oo =
         (let xsrc = FST g in
          (<| name := xsrc.name ; levelParams := xsrc.levelParams ; type := rc.cvR.type |> : CL_ConstantVal),
          (FST (SND g), MAP (\(x:CL_RecRule). x.rhs) rc.rules)))
Proof
  rw [oEL_EQ_EL, CL_streamRecs_def] >>
  fs [EL_MAP2, MIN_LT]
QED

(* Lean: ConLeche.streamRecs_getElem?_of  Verify_Inductives_StreamRecsInv.lean:49 *)
Theorem CL_streamRecs_getElemQ_of:
  !(recs:CL_RecShape list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (j:num) (rc:CL_RecShape) (g:CL_ConstantVal # (CL_TargetMajor # CL_Expr list)).
    oEL j recs = SOME rc ==>
    oEL j out = SOME g ==>
    oEL j (CL_streamRecs recs out) =
      SOME
        (let xsrc = FST g in
         (<| name := xsrc.name ; levelParams := xsrc.levelParams ; type := rc.cvR.type |> : CL_ConstantVal),
         (FST (SND g), MAP (\(x:CL_RecRule). x.rhs) rc.rules))
Proof
  rw [oEL_EQ_EL, CL_streamRecs_def] >> fs [MIN_LT, EL_MAP2]
QED

(* Lean: ConLeche.mem_streamRecs  Verify_Inductives_StreamRecsInv.lean:57 *)
Theorem CL_mem_streamRecs:
  !(recs:CL_RecShape list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (t:CL_ConstantVal # (CL_TargetMajor # CL_Expr list)).
    MEM t (CL_streamRecs recs out) ==>
    (?(g:CL_ConstantVal # (CL_TargetMajor # CL_Expr list)).
       MEM g out /\
       (FST t).name = (FST g).name /\
       (FST t).levelParams = (FST g).levelParams /\
       FST (SND t) = FST (SND g))
Proof
  rpt gen_tac >> strip_tac >>
  ‘?j. oEL j (CL_streamRecs recs out) = SOME t’ by
    metis_tac [MEM_EL, oEL_EQ_EL] >>
  drule CL_streamRecs_getElemQ >> strip_tac >>
  qexists_tac ‘g’ >> simp [] >> metis_tac [MEM_EL, oEL_EQ_EL]
QED

(* Lean: ConLeche.streamRecs_map_name  Verify_Inductives_StreamRecsInv.lean:65 *)
Theorem CL_streamRecs_map_name:
  !(recs:CL_RecShape list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list).
    LENGTH out = LENGTH recs ==>
    MAP (\(x:CL_ConstantVal # (CL_TargetMajor # CL_Expr list)). (FST x).name) (CL_streamRecs recs out) =
      MAP (\(x:CL_ConstantVal # (CL_TargetMajor # CL_Expr list)). (FST x).name) out
Proof
  PURE_REWRITE_TAC [CL_streamRecs_def] >> Induct_on ‘recs’ >>
  Cases_on ‘out’ >> fs [] >> rw [] >> res_tac
QED

Theorem sr_find_cons:
  !env (c:CL_ConstantInfo) n.
    IS_SOME (CL_Env_findQ <| consts := c :: env.consts; tables := env.tables |> n) <=>
    CL_ConstantInfo_name c = n \/ IS_SOME (CL_Env_findQ env n)
Proof
  rw [CL_Env_findQ_def, FIND_thm]
QED

Theorem sr_find_t:
  !out q m env n.
    IS_SOME (CL_Env_findQ (CL_consBlockRecsT q m out env) n) <=>
    MEM n (MAP (\x. (FST x).name) out) \/ IS_SOME (CL_Env_findQ env n)
Proof
  Induct >> simp [CL_consBlockRecsT_def] >>
  rpt gen_tac >> PairCases_on ‘h’ >>
  simp [Once CL_consBlockRecsT_def] >>
  asm_simp_tac bool_ss [sr_find_cons, CL_ConstantInfo_name_def,
                        CL_ConstantInfo_toConstantVal_def] >>
  metis_tac []
QED

Theorem sr_find_bare:
  !l q m env n.
    IS_SOME (CL_Env_findQ (CL_consBlockRecsBare q m l env) n) <=>
    MEM n (MAP (\x. (FST x).name) l) \/ IS_SOME (CL_Env_findQ env n)
Proof
  Induct >> simp [CL_consBlockRecsBare_def] >>
  rpt gen_tac >> PairCases_on ‘h’ >>
  simp [Once CL_consBlockRecsBare_def] >>
  asm_simp_tac bool_ss [sr_find_cons, CL_ConstantInfo_name_def,
                        CL_ConstantInfo_toConstantVal_def] >>
  metis_tac []
QED

(* Lean: ConLeche.isSome_consBlockRecsT_bare  Verify_Inductives_StreamRecsInv.lean:86 *)
Theorem CL_isSome_consBlockRecsT_bare:
  !(q:CL_BlockShape) (m:num) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (l:(CL_ConstantVal # num) list) (envA:CL_Env) (envB:CL_Env).
    (!(n:CL_Name). IS_SOME (CL_Env_findQ envA n) ==> IS_SOME (CL_Env_findQ envB n)) ==>
    MAP (\(x:CL_ConstantVal # (CL_TargetMajor # CL_Expr list)). (FST x).name) out =
      MAP (\(x:CL_ConstantVal # num). (FST x).name) l ==>
    (!(n:CL_Name).
       IS_SOME (CL_Env_findQ (CL_consBlockRecsT q m out envA) n) ==>
       IS_SOME (CL_Env_findQ (CL_consBlockRecsBare q m l envB) n))
Proof
  rw [sr_find_t, sr_find_bare] >> metis_tac []
QED

(* Lean: ConLeche.isSome_consBlockRecsBare_bare  Verify_Inductives_StreamRecsInv.lean:105 *)
Theorem CL_isSome_consBlockRecsBare_bare:
  !(q:CL_BlockShape) (m:num) (l:(CL_ConstantVal # num) list) (l':(CL_ConstantVal # num) list) (envA:CL_Env) (envB:CL_Env).
    (!(n:CL_Name). IS_SOME (CL_Env_findQ envA n) ==> IS_SOME (CL_Env_findQ envB n)) ==>
    MAP (\(x:CL_ConstantVal # num). (FST x).name) l = MAP (\(x:CL_ConstantVal # num). (FST x).name) l' ==>
    (!(n:CL_Name).
       IS_SOME (CL_Env_findQ (CL_consBlockRecsBare q m l envA) n) ==>
       IS_SOME (CL_Env_findQ (CL_consBlockRecsBare q m l' envB) n))
Proof
  rw [sr_find_bare] >> metis_tac []
QED

(* Lean: ConLeche.streamNestedOk_read  Verify_Inductives_StreamRecsInv.lean:121 *)
Theorem CL_streamNestedOk_read:
  !(ty:CL_Expr) (mI:num) (rP:num) (lvls:CL_Level list) (pins:CL_Expr list).
    CL_streamNestedOk ty mI rP (CL_RecRuleFire_nested lvls pins) ==>
    (?(pre:CL_Expr list) (dom:CL_Expr) (body:CL_Expr) (D:CL_Name).
       CL_Expr_stripPis mI ty = SOME (pre, CL_Expr_forallE dom body) /\
       CL_Expr_getAppFn dom = CL_Expr_const D lvls /\
       CL_Expr_getAppArgs dom =
         MAP (CL_Expr_liftLooseBVars (mI - rP) 0) pins ++
           MAP (\(i:num). CL_Expr_bvar (mI - rP - 1 - i)) (COUNT_LIST (mI - rP)))
Proof
  rpt gen_tac >> simp [CL_streamNestedOk_def] >>
  Cases_on ‘CL_Expr_stripPis mI ty’ >> simp [] >> PairCases_on ‘x’ >>
  Cases_on ‘x1’ >> simp [] >> BasicProvers.TOP_CASE_TAC >> simp [] >>
  strip_tac >> gvs [] >> metis_tac []
QED

(* Lean: ConLeche.streamRulesShape_inv  Verify_Inductives_StreamRecsInv.lean:152 *)
Theorem CL_streamRulesShape_inv:
  !(rec:CL_Name) (rs:CL_RecRule list) (cs:(CL_ConstantVal # num) list).
    CL_streamRulesShape_CheckM rec rs cs = CL_Except_ok () ==>
    (!(j:num) (r:CL_RecRule) (c:CL_ConstantVal # num).
       oEL j rs = SOME r ==> oEL j cs = SOME c ==> r.nfields = SND c)
Proof
  gen_tac >> Induct_on ‘rs’ >> Cases_on ‘cs’ >> simp [oEL_def] >>
  rpt gen_tac >>
  rename1 ‘CL_streamRulesShape_CheckM rec (r0::rs) (c0::cs) = _’ >>
  Cases_on ‘r0.ctor = (FST (c0:CL_ConstantVal # num)).name /\ r0.nfields = SND c0’ >>
  simp [Once CL_streamRulesShape_CheckM_def, CL_Except_bind_simps] >>
  strip_tac >> rpt gen_tac >> Cases_on ‘j’ >> simp [oEL_def] >> rw [] >> res_tac
QED

(* Lean: ConLeche.ruleBinds_inv  Verify_Inductives_StreamRecsInv.lean:174 *)
Theorem CL_ruleBinds_inv:
  !(rec:CL_Name) (rP:num) (r:CL_RecRule).
    CL_ruleBinds_CheckM rec rP r = CL_Except_ok () ==> IS_SOME (CL_Expr_stripLams (rP + r.nfields) r.rhs)
Proof
  rpt gen_tac >> Cases_on ‘IS_SOME (CL_Expr_stripLams (rP + r.nfields) r.rhs)’ >>
  simp [CL_ruleBinds_CheckM_def]
QED

(* Lean: ConLeche.streamRulesCheck_inv  Verify_Inductives_StreamRecsInv.lean:183 *)
Theorem CL_streamRulesCheck_inv:
  !(ops:CL_CheckerOps_CheckM) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(rec:CL_Name) (lps:CL_Name list) (rP:num) (rs:CL_RecRule list) (gs:CL_Expr list).
       CL_streamRulesCheck_CheckM ops fe rec lps rP rs gs = CL_Except_ok () ==>
       LENGTH rs = LENGTH gs /\
       (!(i:num) (r:CL_RecRule) (gi:CL_Expr).
          oEL i rs = SOME r ==>
          oEL i gs = SOME gi ==>
          IS_SOME (CL_Expr_stripLams (rP + r.nfields) r.rhs) /\
          (r.rhs = gi \/ CL_ruleAgree_CheckM ops fe rec r.ctor lps r.rhs gi = CL_Except_ok ())))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> qid_spec_tac ‘gs’ >>
  Induct_on ‘rs’ >> Cases_on ‘gs’ >>
  simp [oEL_def] >>
  rpt gen_tac >>
  TRY (rename1 ‘CL_streamRulesCheck_CheckM ops fe rec lps rP (r0::rs) (g0::gs) = _’ >>
       Cases_on ‘r0.rhs = (g0:CL_Expr)’) >>
  simp [Once CL_streamRulesCheck_CheckM_def, CL_Except_bind_ok] >> strip_tac >>
  imp_res_tac CL_ruleBinds_inv >> res_tac >> simp [] >>
  rpt gen_tac >> Cases_on ‘i’ >> simp [oEL_def] >> rw [] >> res_tac >> simp []
QED

(* Lean: ConLeche.streamRecCompare_inv  Verify_Inductives_StreamRecsInv.lean:217 *)
Theorem CL_streamRecCompare_inv:
  !(ops:CL_CheckerOps_CheckM) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(rc:CL_RecShape) (g:CL_ConstantVal # (CL_TargetMajor # CL_Expr list)).
       CL_streamRecCompare_CheckM ops fe rc g = CL_Except_ok () ==>
       (rc.cvR.type = (FST g).type \/
        CL_recTyCheck_CheckM ops fe (FST g).name (FST g).levelParams (rc.mI + 1) rc.cvR.type (FST g).type =
          CL_Except_ok ()) /\
       CL_streamRulesCheck_CheckM ops fe (FST g).name (FST g).levelParams rc.rP rc.rules (SND (SND g)) =
         CL_Except_ok ())
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >>
  Cases_on ‘rc.cvR.type = (FST g).type’ >>
  simp [CL_streamRecCompare_CheckM_def, CL_Except_bind_ok]
QED

(* Lean: ConLeche.streamRecCheck_inv  Verify_Inductives_StreamRecsInv.lean:230 *)
Theorem CL_streamRecCheck_inv:
  !(ops:CL_CheckerOps_CheckM) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(rc:CL_RecShape) (g:CL_ConstantVal # (CL_TargetMajor # CL_Expr list)).
       CL_streamRecCheck_CheckM ops fe rc g = CL_Except_ok () ==>
       CL_streamRulesShape_CheckM rc.cvR.name rc.rules (FST (SND g)).ctors = CL_Except_ok () /\
       CL_streamNestedOk rc.cvR.type rc.mI rc.rP (CL_generatedFire (FST (SND g)) rc.rP) /\
       CL_streamRecCompare_CheckM ops fe rc g = CL_Except_ok ())
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >>
  Cases_on ‘CL_streamNestedOk rc.cvR.type rc.mI rc.rP (CL_generatedFire (FST (SND g)) rc.rP)’ >>
  simp [CL_streamRecCheck_CheckM_def, CL_Except_bind_ok, CL_Except_bind_simps]
QED

(* Lean: ConLeche.streamRecsCheck_inv  Verify_Inductives_StreamRecsInv.lean:243 *)
Theorem CL_streamRecsCheck_inv:
  !(ops:CL_CheckerOps_CheckM) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(recs:CL_RecShape list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list).
       CL_streamRecsCheck_CheckM ops fe recs out = CL_Except_ok () ==>
       LENGTH recs = LENGTH out /\
       (!(j:num) (rc:CL_RecShape) (g:CL_ConstantVal # (CL_TargetMajor # CL_Expr list)).
          oEL j recs = SOME rc ==>
          oEL j out = SOME g ==>
          CL_streamRecCheck_CheckM ops fe rc g = CL_Except_ok ()))
Proof
  rpt gen_tac >> strip_tac >> Induct_on ‘recs’ >> Cases_on ‘out’ >>
  simp [Once CL_streamRecsCheck_CheckM_def, CL_Except_bind_ok, oEL_def] >>
  strip_tac >> res_tac >> simp [] >> strip_tac >> res_tac >>
  rpt gen_tac >> Cases_on ‘j’ >> simp [oEL_def] >> rw [] >> res_tac >> simp []
QED
