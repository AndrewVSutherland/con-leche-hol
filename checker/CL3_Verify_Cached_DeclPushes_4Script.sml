Theory CL3_Verify_Cached_DeclPushes_4
Ancestors
  CLT_Prelude
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Env CLT_Kernel_Name CLT3_Kernel_Inductives_GenRec CLT3_Kernel_FEnv
  CLT3_Kernel_Inductives_BlockShape CLT3_Kernel_CheckerBase CLT3_Cached_StateC CLT_Kernel_Expr
  CLT3_Kernel_Inductives_RecCheck CLT3_Cached_IndRec CLT3_Kernel_Inductives_StructParts
  CLT3_Kernel_Inductives_ClassRead CLT3_Kernel_Env CLT3_Kernel_Inductives_Positivity CLT3_Cached_CheckerC
  CLT3_Kernel_Inductives_BlockRec CLT3_Cached_CoreC CLT3_Kernel_Name CLT3_Kernel_CoreDefs
  CLT3_Cached_IndPositivity CLT3_Kernel_Inductives_BlockTail CLT3_Cached_IndPass CLT3_Kernel_Core
  CLT3_Cached_ExprOpsC CLT3_Kernel_StdAxioms CLT3_Kernel_Basis_Names CLT_Kernel_Basis_Names
  CLT3_Kernel_DeclCheck CLT3_Kernel_TrustAxioms CL3_Kernel_Inductives_GenRec_1 CL3_Verify_Cached_IndRecC_1
  CL3_Verify_Cached_IndRecC_2 CL3_Verify_Cached_IndRecC_3 CL3_Cached_CheckerC_1 CL3_Kernel_Install_1
  CL3_Verify_Cached_DeclPushes_1 CL3_Verify_Cached_DeclPushes_2 CL3_Verify_Cached_DeclPushes_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Triviality yields_bind_step:
  (!x. Q x ==> CL_Cached_Yields (f x) P) /\ CL_Cached_Yields m Q ==>
  CL_Cached_Yields (CL_StateT_bind m f) P
Proof
  metis_tac [CL_Cached_Yields_bind']
QED

(* Lean: ConLeche.Cached.classRecTysOk_names  Verify_Cached_DeclPushes.lean:373 *)
Theorem CL_Cached_classRecTysOk_names:
  !(ops:CL_CheckerOps) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(g:CL_ClassGen) (k:num) (recs:CL_RecShape list) (cvs:CL_ConstantVal list) (cs:num list).
       CL_Cached_Yields (CL_classRecTysOk_CheckCM ops fe g k recs cvs cs)
         (\(xs:CL_ConstantVal list).
            LENGTH xs = LENGTH recs /\
            LENGTH recs <= LENGTH cs /\
            (!(j:num) (rc:CL_RecShape).
               oEL j recs = SOME rc ==>
               (?(x:CL_ConstantVal).
                  oEL j xs = SOME x /\ x.name = rc.cvR.name /\ CL_FEnv_findQ fe rc.cvR.name = NONE))))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> qid_spec_tac `cs` >>
  qid_spec_tac `cvs` >> Induct_on `recs` >-
    simp [CL_classRecTysOk_CheckCM_def,CL_Cached_Yields_pure,oEL_def] >>
  Cases_on `cvs` >> Cases_on `cs` >>
  simp [CL_classRecTysOk_CheckCM_def,CL_Cached_Yields_ofThrow] >>
  gen_tac >> irule yields_bind_step >>
  qexists_tac `\x:CL_ConstantVal. x.name = h''.cvR.name /\ CL_FEnv_findQ fe h''.cvR.name = NONE` >>
  reverse conj_tac >- simp [CL_Cached_classRecTyOk_name] >>
  rpt strip_tac >> gvs [] >> irule yields_bind_step >>
  qexists_tac `\xs. LENGTH xs = LENGTH recs /\ LENGTH recs <= LENGTH t' /\
    (!j rc. oEL j recs = SOME rc ==> ?x:CL_ConstantVal.
      oEL j xs = SOME x /\ x.name = rc.cvR.name /\ CL_FEnv_findQ fe rc.cvR.name = NONE)` >>
  reverse conj_tac >- simp [] >> rpt strip_tac >> gvs [] >> irule CL_Cached_Yields_pure >>
  simp [] >> Cases >> simp [oEL_def] >> metis_tac []
QED

(* Lean: ConLeche.Cached.classRecsRulesOk_fst  Verify_Cached_DeclPushes.lean:397 *)
Theorem CL_Cached_classRecsRulesOk_fst:
  !(ops:CL_CheckerOps) (feT:CL_FEnv).
    CL_FEnv_ok feT ==>
    (!(feR:CL_FEnv).
       CL_FEnv_ok feR ==>
       (!(g:CL_ClassGen) (recOf:num -> CL_Name option) (cvGs:CL_ConstantVal list) (cs:num list).
          LENGTH cvGs <= LENGTH cs ==>
          CL_Cached_Yields (CL_classRecsRulesOk_CheckCM ops feT feR g recOf cvGs cs)
            (\(out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list).
               MAP (\(x:CL_ConstantVal # (CL_TargetMajor # CL_Expr list)). FST x) out = cvGs)))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  rpt gen_tac >> qid_spec_tac `cs` >> Induct_on `cvGs` >> Cases_on `cs` >>
  simp [CL_classRecsRulesOk_CheckCM_def,CL_Cached_Yields_pure] >>
  rpt gen_tac >> strip_tac >> gvs [] >> irule CL_Cached_Yields_bind >> gen_tac >> simp [] >>
  irule yields_bind_step >> qexists_tac `\out. MAP (\v. FST v) out = cvGs` >>
  reverse conj_tac >- simp [] >> simp [CL_Cached_Yields_pure]
QED

Triviality targetRecPins_distinct:
  CL_Cached_Yields (CL_targetRecPins p block)
    (\x. ALL_DISTINCT (MAP (\rc. rc.cvR.name) p.recs))
Proof
  Cases_on `ALL_DISTINCT (MAP (\rc:CL_RecShape. rc.cvR.name) (p:CL_BlockShape).recs)` >>
  simp [CL_Cached_Yields_def, CL_targetRecPins_def, CL_StateT_if_apply,
        CL_StateT_bind_ok, CL_StateT_throw_apply, AllCaseEqs()]
QED

Triviality recOut_oEL:
  !(out:('a # 'b) list) j x.
    oEL j (MAP (\v. FST v) out) = SOME x ==>
    ?y. oEL j out = SOME y /\ FST y = x
Proof
  Induct >> Cases_on `j` >> simp [oEL_def] >> metis_tac []
QED

(* Lean: ConLeche.Cached.genRecCheckC_names  Verify_Cached_DeclPushes.lean:413 *)
Theorem CL_Cached_genRecCheckC_names:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(p:CL_BlockShape) (nestedBit:bool) (params:CL_Expr list) (tbl:CL_NestCtorNf list) (rd:CL_ClassRead) (Ms0:CL_TargetMajor list) (block:CL_ConstantInfo list).
       CL_Cached_Yields (CL_Cached_genRecCheckC mode fe p nestedBit params tbl rd Ms0 block)
         (\(out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list).
            ALL_DISTINCT (MAP (\(x:CL_RecShape). x.cvR.name) p.recs) /\
            LENGTH out = LENGTH p.recs /\
            (!(j:num) (rc:CL_RecShape).
               oEL j p.recs = SOME rc ==>
               (?(oo:CL_ConstantVal # (CL_TargetMajor # CL_Expr list)).
                  oEL j out = SOME oo /\ (FST oo).name = rc.cvR.name /\ CL_FEnv_findQ fe rc.cvR.name = NONE))))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> simp [CL_Cached_genRecCheckC_def] >>
  irule yields_bind_step >>
  qexists_tac `\x:unit. ALL_DISTINCT (MAP (\rc:CL_RecShape. rc.cvR.name) p.recs)` >>
  reverse conj_tac >- simp [targetRecPins_distinct] >> simp [] >> rpt strip_tac >>
  irule CL_Cached_Yields_bind >> gen_tac >> simp [] >>
  IF_CASES_TAC >> simp [CL_Cached_Yields_ofThrowBind] >>
  IF_CASES_TAC >> simp [CL_Cached_Yields_ofThrowBind] >>
  irule CL_Cached_Yields_bind >> gen_tac >> simp [] >> irule CL_Cached_Yields_bind >> gen_tac >> simp [] >>
  IF_CASES_TAC >> simp [CL_Cached_Yields_ofThrowBind] >>
  irule CL_Cached_Yields_bind >> gen_tac >> simp [] >> irule CL_Cached_Yields_bind >> gen_tac >> simp [] >>
  irule yields_bind_step >>
  qexists_tac `\xs:CL_ConstantVal list. LENGTH xs = LENGTH p.recs /\ LENGTH p.recs <= LENGTH rd.recCls /\
    (!j (rc:CL_RecShape). oEL j p.recs = SOME rc ==> ?x:CL_ConstantVal.
      oEL j xs = SOME x /\ x.name = rc.cvR.name /\ CL_FEnv_findQ fe rc.cvR.name = NONE)` >>
  (reverse conj_tac >- simp [CL_Cached_classRecTysOkC_eq,CL_Cached_classRecTysOk_names]) >>
  gen_tac >> strip_tac >> fs [] >> irule CL_Cached_Yields_bind >> gen_tac >> simp [] >>
  irule yields_bind_step >> qexists_tac `\out. MAP (\v. FST v) out = x` >>
  (reverse conj_tac >- simp [CL_Cached_classRecsRulesOkC_eq,CL_Cached_classFeROvl_def,
                    CL_FEnv_ok_overlay, CL_Cached_classRecsRulesOk_fst]) >>
  gen_tac >> strip_tac >> fs [] >> irule CL_Cached_Yields_bind >> gen_tac >> simp [] >>
  irule CL_Cached_Yields_pure >> simp [] >>
  (conj_tac >- (qpat_x_assum `MAP (\v. FST v) _ = _` (mp_tac o AP_TERM ``LENGTH:CL_ConstantVal list -> num``) >> simp [])) >>
  rpt strip_tac >> res_tac >>
  qpat_x_assum `MAP (\v. FST v) _ = _` (fn th => fs [GSYM th]) >>
  drule recOut_oEL >> metis_tac []
QED

(* Lean: ConLeche.Cached.SameMember  Verify_Cached_DeclPushes.lean:477 *)
Definition CL_Cached_SameMember_def:
  (CL_Cached_SameMember : CL_MemberShape -> CL_MemberShape -> bool) (a:CL_MemberShape) (b:CL_MemberShape) <=>
    b.cvT.name = a.cvT.name /\ b.declared = a.declared /\ b.nIdx = a.nIdx /\ b.ctors = a.ctors
End

(* Lean: ConLeche.Cached.SameMembers  Verify_Cached_DeclPushes.lean:481 *)
Inductive CL_Cached_SameMembers:
[CL_Cached_SameMembers_nil:]
  (CL_Cached_SameMembers [] [])
[CL_Cached_SameMembers_cons:]
  (!(a:CL_MemberShape) (b:CL_MemberShape) (ass:CL_MemberShape list) (bs:CL_MemberShape list).
     CL_Cached_SameMember a b /\ CL_Cached_SameMembers ass bs ==> CL_Cached_SameMembers (a :: ass) (b :: bs))
End

(* Lean: ConLeche.Cached.reduceMemberS_same  Verify_Cached_DeclPushes.lean:487 *)
Theorem CL_Cached_reduceMemberS_same:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(ms:CL_MemberShape) (nP:num).
       CL_Cached_Yields (CL_Cached_reduceMemberS mode fe ms nP) (CL_Cached_SameMember ms))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >>
  simp [CL_Cached_reduceMemberS_def, CL_Cached_Yields_def,
        CL_StateT_if_apply, CL_StateT_throw_apply, CL_StateT_pure_apply,
        CL_Cached_SameMember_def] >> rpt gen_tac >>
  IF_CASES_TAC >> simp [] >> IF_CASES_TAC >>
  simp [CL_Cached_reducedFormerC_def, CL_StateT_bind_ok] >>
  rpt strip_tac >> gvs [pairTheory.FORALL_PROD, pairTheory.EXISTS_PROD,
                        CL_StateT_if_apply, CL_StateT_pure_apply,
                        CL_StateT_bind_ok,CL_StateT_throw_apply,AllCaseEqs()] >>
  PairCases_on `xx` >> gvs [CL_StateT_pure_apply]
QED

(* Lean: ConLeche.Cached.reduceMembersS_same  Verify_Cached_DeclPushes.lean:503 *)
Theorem CL_Cached_reduceMembersS_same:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(nP:num) (l:CL_MemberShape list).
       CL_Cached_Yields (CL_Cached_reduceMembersS mode fe nP l) (CL_Cached_SameMembers l))
Proof
  rpt gen_tac >> strip_tac >> gen_tac >> Induct_on `l` >>
  fs [CL_Cached_Yields_def, CL_Cached_reduceMembersS_def,CL_StateT_pure_apply,
      CL_StateT_bind_ok,CL_Cached_SameMembers_nil] >>
  rpt strip_tac >> gvs [] >> irule CL_Cached_SameMembers_cons >>
  imp_res_tac (SIMP_RULE bool_ss [CL_Cached_Yields_def] CL_Cached_reduceMemberS_same) >>
  metis_tac []
QED

(* Lean: ConLeche.Cached.sameMembers_names  Verify_Cached_DeclPushes.lean:514 *)
Theorem CL_Cached_sameMembers_names:
  !(a:CL_MemberShape list) (b:CL_MemberShape list).
    CL_Cached_SameMembers a b ==>
    (!(m:CL_MemberShape). MEM m a ==> m.declared = m.cvT) ==>
    MAP (\(x:CL_MemberShape). x.cvT.name) b = MAP (\(x:CL_MemberShape). x.cvT.name) a /\
    MAP (\(x:CL_MemberShape). x.declared.name) b = MAP (\(x:CL_MemberShape). x.cvT.name) b /\
    MAP (\(x:CL_MemberShape). x.ctors) b = MAP (\(x:CL_MemberShape). x.ctors) a
Proof
  ho_match_mp_tac CL_Cached_SameMembers_ind >>
  simp [CL_Cached_SameMember_def] >> rpt strip_tac >> res_tac >> fs []
QED

Triviality sorry_ne_propext:
  CL_sorryAxName <> CL_propextName
Proof
  `CL_Char_toNat (CL_Char_ofNatAux 115) = 115 /\
   CL_Char_toNat (CL_Char_ofNatAux 112) = 112` by
    simp [iffLR (BETA_RULE (CONJUNCT2 CL_Char_bij))] >>
  `CL_Char_ofNatAux 115 <> CL_Char_ofNatAux 112` by
    (disch_then (mp_tac o AP_TERM ``CL_Char_toNat``) >> simp []) >>
  simp [EVAL ``CL_sorryAxName = CL_propextName``]
QED

(* Lean: ConLeche.Cached.tolerated_not_std  Verify_Cached_DeclPushes.lean:533 *)
Theorem CL_Cached_tolerated_not_std:
  !(fe:CL_FEnv).
    CL_FEnv_ok fe ==> (!(cv:CL_ConstantVal). cv.name = CL_sorryAxName ==> ~CL_stdAxiomOkF fe cv)
Proof
  rw [] >> simp [CL_stdAxiomOkF_def, sorry_ne_propext, EVAL ``CL_sorryAxName = CL_choiceName``]
QED

(* Lean: ConLeche.Cached.tolerated_ne_trust  Verify_Cached_DeclPushes.lean:538 *)
Theorem CL_Cached_tolerated_ne_trust:
  !(n:CL_Name). n = CL_sorryAxName ==> n <> CL_trustCompilerName
Proof
  simp [CL_sorryAxName_def, CL_trustCompilerName_def]
QED

(* Lean: ConLeche.Cached.tolerated_ne_ofReduce  Verify_Cached_DeclPushes.lean:542 *)
Theorem CL_Cached_tolerated_ne_ofReduce:
  !(n:CL_Name). n = CL_sorryAxName ==> ~(n = CL_ofReduceNatName \/ n = CL_ofReduceBoolName)
Proof
  simp [CL_sorryAxName_def, CL_ofReduceNatName_def, CL_ofReduceBoolName_def]
QED

(* Lean: ConLeche.Cached.tolerated_ne_std  Verify_Cached_DeclPushes.lean:547 *)
Theorem CL_Cached_tolerated_ne_std:
  !(n:CL_Name). n = CL_sorryAxName ==> ~(n = CL_propextName \/ n = CL_choiceName)
Proof
  simp [sorry_ne_propext, EVAL ``CL_sorryAxName = CL_choiceName``]
QED

(* Lean: ConLeche.Cached.pushAll_env_consts  Verify_Cached_DeclPushes.lean:571 *)
Theorem CL_Cached_pushAll_env_consts:
  !(L:CL_ConstantInfo list) (fe:CL_FEnv).
    CL_FEnv_ok fe ==> (CL_FEnv_pushAll L fe).env.consts = REVERSE L ++ fe.env.consts
Proof
  Induct >> simp [CL_FEnv_pushAll_def] >> rpt gen_tac >> strip_tac >>
  first_x_assum (qspec_then `CL_FEnv_push fe h` mp_tac) >>
  impl_tac >- simp [CL_FEnv_ok_push] >>
  simp [CL_FEnv_push_def] >>
  simp_tac bool_ss [REVERSE_DEF, GSYM APPEND_ASSOC, APPEND]
QED

(* Lean: ConLeche.Cached.pushAll_env_tables  Verify_Cached_DeclPushes.lean:580 *)
Theorem CL_Cached_pushAll_env_tables:
  !(L:CL_ConstantInfo list) (fe:CL_FEnv).
    CL_FEnv_ok fe ==> (CL_FEnv_pushAll L fe).env.tables = fe.env.tables
Proof
  Induct >> simp [CL_FEnv_pushAll_def] >> rpt gen_tac >> strip_tac >>
  first_x_assum (qspec_then `CL_FEnv_push fe h` mp_tac) >>
  impl_tac >- simp [CL_FEnv_ok_push] >> simp [CL_FEnv_push_def]
QED

(* Lean: ConLeche.Cached.pushTables_env  Verify_Cached_DeclPushes.lean:585 *)
Theorem CL_Cached_pushTables_env:
  !(Q:CL_ProjTable list) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (CL_FEnv_pushTables Q fe).env = <| consts := fe.env.consts ; tables := (REVERSE Q ++ fe.env.tables) |>
Proof
  Induct >> simp [CL_FEnv_pushTables_def, CL_Env_component_equality] >>
  rpt strip_tac >> first_x_assum (qspec_then `CL_FEnv_pushTable fe h` mp_tac) >>
  impl_tac >- simp [CL_FEnv_ok_pushTable] >> simp [CL_FEnv_pushTable_def] >>
  simp_tac bool_ss [REVERSE_DEF, GSYM APPEND_ASSOC, APPEND] >>
  fs [CL_FEnv_ok_def]
QED

(* Lean: ConLeche.Cached.pushDelta_env  Verify_Cached_DeclPushes.lean:594 *)
Theorem CL_Cached_pushDelta_env:
  !(L:CL_ConstantInfo list) (Q:CL_ProjTable list) (fe:CL_FEnv).
    CL_FEnv_ok fe ==> (CL_FEnv_pushDelta L Q fe).env = CL_Env_pushDelta fe.env L Q
Proof
  simp [CL_FEnv_pushDelta_def, CL_Env_pushDelta_def, CL_FEnv_ok_pushAll,
        CL_Cached_pushTables_env, CL_Cached_pushAll_env_consts, CL_Cached_pushAll_env_tables]
QED
