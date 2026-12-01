Theory CL3_Model_Inductives_BlockAbsRead_1
Ancestors
  CL3_Model_Env_EnvModelM_1
  CLT_Prelude
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL_Semantics_Tower_TowerKit_1 CLT_Term_Syntax CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_Env
  CLT_Verify_Denote CL_Model_OpenedCtx_1 CLT_Semantics_Tower_TowerKit CLT_SetTheory_Core CLT_Model_Env_EnvModel
  CLT_Kernel_Basis_Names CLT_Kernel_CoreDefs CLT3_Kernel_Inductives_Positivity CL_Verify_Subst_1
  CLT3_Kernel_Error CLT3_Kernel_Inductives_BlockShape CLT_Kernel_Level CLT3_Kernel_Inductives_BlockInstall
  CLT3_Kernel_CheckerBase CLT_Term_Subst CL3_Model_Reading_LpDefF_1 CL3_Model_Reading_LpDefF_2
  CL3_Kernel_Inductives_Positivity_1 CL3_Model_Inductives_StructFrameKit_1
  CL3_Model_Inductives_StructFrameKit_2 CL3_Model_Inductives_StructFrameKit_3
  CL3_Model_Inductives_StructFrameKit_4 CL3_Model_Inductives_StructFrameKit_5
  CL3_Model_Inductives_StructFrameKit_6 CL3_Model_Inductives_StructFrameKit_7
  CL3_Model_Inductives_StructFrameKit_8 CL3_Model_Inductives_StructFrameKit_9
  CL3_Model_Inductives_StructFrameKit_10 CL3_Model_Inductives_DeclaredShapes_1
  CL3_Model_Inductives_DeclaredShapes_2 CL3_Model_Inductives_DeclaredShapes_3
  CL3_Model_Inductives_DeclaredShapes_4 CL3_Model_Inductives_BlockHoleRead_1
  CL3_Model_Inductives_BlockHoleRead_2 CL3_Model_Inductives_BlockRep_1 CL3_Model_Inductives_BlockRep_2
  CL3_Model_Inductives_BlockRep_3 CL3_Model_Inductives_BlockRep_4 CL3_Model_Inductives_BlockRep_5
  CL3_Verify_InstLevels_1 CL3_Verify_Inductives_PositivityInv_1 CL3_Verify_Inductives_PositivityInv_2
  CL3_Verify_Inductives_PositivityInv_3 CL3_Verify_Denote_ConstsBound_1 CL3_Verify_Denote_ConstsBound_2
  CL3_Semantics_Inductives_FieldsEqOn_1 CL3_Model_Env_CanonCrest_1 CL3_Model_Env_CanonCrest_2
  CL3_Model_Install_1 CL3_Model_Install_2 CL3_Model_Install_3 CL3_Model_Install_4 CL3_Model_Install_5
  CL3_Model_Install_6 CL3_Verify_Denote_Install_1 CL3_Verify_Denote_Install_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.nfFieldsRead  Model_Inductives_BlockAbsRead.lean:58 *)
Definition CL_Model_nfFieldsRead_def:
  (CL_Model_nfFieldsRead : (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> CL_Env -> num -> num -> CL_Expr -> (CL_Name -> num) -> CL_Term_Term list)
    (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (env:CL_Env)
    (D:num)
    (nF:num)
    (N:CL_Expr)
    (psi:CL_Name -> num) =
    case CL_Verify_denote acval env psi D N of
      SOME (t:CL_Term_Term) =>
          CL_Option_getD
            (OPTION_MAP (\(p:CL_Term_Term list # CL_Term_Term). FST p) (CL_Semantics_stripPisAV nF t))
            []
    | NONE => []
End

(* Lean: ConLeche.Model.nfFieldsRead_eq  Model_Inductives_BlockAbsRead.lean:67 *)
Theorem CL_Model_nfFieldsRead_eq:
  !(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (env:CL_Env) (D:num) (nF:num) (N:CL_Expr) (psi:CL_Name -> num) (ab:CL_Term_Term list) (B:CL_Term_Term).
    CL_Verify_denote acval env psi D N = SOME (CL_Semantics_mkPisAV ab B) ==>
    LENGTH ab = nF ==>
    CL_Model_nfFieldsRead acval env D nF N psi = ab
Proof
  rpt gen_tac >> disch_tac >> disch_then (SUBST_ALL_TAC o SYM) >>
  simp [CL_Model_nfFieldsRead_def, CL_Model_stripPisAV_mkPisAV, CL_Option_getD_def]
QED

(* Lean: ConLeche.Model.nfFieldsRead_params  Model_Inductives_BlockAbsRead.lean:78 *)
Theorem CL_Model_nfFieldsRead_params:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(ps:CL_Name list) (D:num) (nF:num) (N:CL_Expr).
          CL_Model_lpDefF ps N ==>
          (!(psi1:CL_Name -> num) (psi2:CL_Name -> num).
             (!(p:CL_Name). MEM p ps ==> psi1 p = psi2 p) ==>
             CL_Model_nfFieldsRead m env D nF N psi1 = CL_Model_nfFieldsRead m env D nF N psi2)))
Proof
  rpt strip_tac >>
  drule_all_then (fn th => simp [CL_Model_nfFieldsRead_def, th])
    (Q.SPECL [‘L’] CL_Model_denote_params_extF)
QED

(* Lean: ConLeche.Model.nfFieldsRead_agree  Model_Inductives_BlockAbsRead.lean:86 *)
Theorem CL_Model_nfFieldsRead_agree:
  !(acval1:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (acval2:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (env:CL_Env) (names:CL_Name list) (D:num) (nF:num) (N:CL_Expr).
    (!(n:CL_Name). ~MEM n names ==> acval1 n = acval2 n) ==>
    ~CL_Expr_nestOcc names 0 0 N ==>
    (CL_natLitSupported env ==> ~MEM CL_natZeroName names /\ ~MEM CL_natSuccName names) ==>
    (CL_strLitSupported env ==>
     ~MEM CL_stringOfListName names /\
     ~MEM CL_listNilName names /\
     ~MEM CL_listConsName names /\
     ~MEM CL_charName names /\
     ~MEM CL_charOfNatName names) ==>
    (!(psi:CL_Name -> num).
       CL_Model_nfFieldsRead acval1 env D nF N psi = CL_Model_nfFieldsRead acval2 env D nF N psi)
Proof
  rpt strip_tac >>
  ‘CL_Verify_denote acval1 env psi D N = CL_Verify_denote acval2 env psi D N’
    by (irule (Q.SPECL [‘acval1’, ‘acval2’, ‘env’, ‘psi’, ‘\n. ~MEM n names’]
      CL_Model_denote_agree_of_readsAt) >>
    simp [] >>
    mp_tac (Q.SPECL [‘names’, ‘0’, ‘0’, ‘env’] CL_Model_Expr_readsAt_of_nestOcc) >>
    simp [] >> metis_tac []) >>
  simp [CL_Model_nfFieldsRead_def]
QED

(* Lean: ConLeche.Model.canonCrest_read_agree  Model_Inductives_BlockAbsRead.lean:103 *)
Theorem CL_Model_canonCrest_read_agree:
  !(acval1:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (acval2:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (env:CL_Env) (names:CL_Name list) (A:CL_Expr).
    (!(n:CL_Name). ~MEM n names ==> acval1 n = acval2 n) ==>
    ~CL_Expr_nestOcc names 0 0 A ==>
    (CL_natLitSupported env ==> ~MEM CL_natZeroName names /\ ~MEM CL_natSuccName names) ==>
    (CL_strLitSupported env ==>
     ~MEM CL_stringOfListName names /\
     ~MEM CL_listNilName names /\
     ~MEM CL_listConsName names /\
     ~MEM CL_charName names /\
     ~MEM CL_charOfNatName names) ==>
    (!(psi:CL_Name -> num) (d:num).
       CL_Verify_denote acval1 env psi d A = CL_Verify_denote acval2 env psi d A)
Proof
  rpt strip_tac >>
  irule (Q.SPECL [‘acval1’, ‘acval2’, ‘env’, ‘psi’, ‘\n. ~MEM n names’]
      CL_Model_denote_agree_of_readsAt) >>
    simp [] >>
    mp_tac (Q.SPECL [‘names’, ‘0’, ‘0’, ‘env’] CL_Model_Expr_readsAt_of_nestOcc) >>
    simp [] >> metis_tac []
QED

(* Lean: ConLeche.Model.canonCrest_of_walk  Model_Inductives_BlockAbsRead.lean:120 *)
Theorem CL_Model_canonCrest_of_walk:
  !(ctx:CL_NestCtx) (holes:CL_Expr list) (cty:CL_Expr) (crest:CL_Expr).
    (!(i:num) (x:CL_Expr). oEL i ctx.params = SOME x ==> (?(t:CL_Expr). x = CL_Expr_fvar i t)) ==>
    LENGTH ctx.params = ctx.nP ==>
    (!(t:num) (x:CL_Expr). oEL t holes = SOME x ==> (?(t':CL_Expr). x = CL_Expr_fvar (ctx.nP + t) t')) ==>
    CL_nestCrest ctx.names (MAP CL_Level_param ctx.lps) ctx.params holes cty = SOME crest ==>
    (?(A:CL_Expr).
       CL_nestCanonCrest ctx.names (MAP CL_Level_param ctx.lps) ctx.nP cty = SOME A /\
       CL_Expr_ErasedEq crest A)
Proof
  rpt strip_tac >>
  Cases_on ‘CL_nestCanonCrest ctx.names (MAP CL_Level_param ctx.lps) ctx.nP cty’ >>
  gvs [CL_nestCrest_def] >>
  irule CL_Model_replaceFVars_erasedEq_idx >>
  Q.X_GEN_TAC ‘idx’ >> Q.X_GEN_TAC ‘arg’ >>
  asm_simp_tac bool_ss [CL_nestKeyMap_def] >>
  Cases_on ‘idx < ctx.nP’ >> asm_simp_tac bool_ss [] >> disch_tac
  >- (‘idx - ctx.nP + ctx.nP = idx’ by intLib.ARITH_TAC >>
      qpat_x_assum ‘!t x. oEL t holes = SOME x ==> _’
        (qspecl_then [‘idx - ctx.nP’, ‘arg’] mp_tac) >>
      asm_simp_tac bool_ss []) >>
  qpat_x_assum ‘!i x. oEL i ctx.params = SOME x ==> _’
    (qspecl_then [‘idx’, ‘arg’] mp_tac) >>
  asm_simp_tac bool_ss []
QED

(* Lean: ConLeche.Model.canonOcc_of_positivity  Model_Inductives_BlockAbsRead.lean:144 *)
Theorem CL_Model_canonOcc_of_positivity:
  !(ops:CL_CheckerOps_CheckM) (env1:CL_Env) (findQ:CL_Name -> CL_ConstantInfo option) (p:CL_BlockShape) (posKs:CL_NestFieldKind list list list # (CL_Expr list list # CL_NestState)).
    CL_PositivityRun ops env1 findQ p (FST posKs) (FST (SND posKs)) (SND (SND posKs)) ==>
    (!(d:'V CL_Model_BlockData) (lps:CL_Name list).
       CL_BlockShape_memberNames p = d.memberNames ==>
       CL_BlockShape_lps p = lps ==>
       p.nP = d.nP ==>
       (!(c:num). c < d.k ==> oEL c (CL_BlockShape_memberCtors p) = SOME (d.ctorsM c)) ==>
       (!(c:num) (j:num) (ctor:CL_ConstantVal # num).
          oEL j (d.ctorsM c) = SOME ctor ==> (FST ctor).levelParams = lps) ==>
       (!(c:num).
          c < d.k ==>
          (!(j:num) (ctor:CL_ConstantVal # num).
             oEL j (d.ctorsM c) = SOME ctor ==>
             (?(A:CL_Expr).
                CL_nestCanonCrest d.memberNames (MAP CL_Level_param lps) d.nP (FST ctor).type = SOME A /\
                ~CL_Expr_nestOcc d.memberNames 0 0 A))))
Proof
  rpt gen_tac >> disch_then (strip_assume_tac o MATCH_MP CL_checkBlockPositivity_m2) >>
  rpt strip_tac >>
  ‘oEL c (CL_BlockShape_memberCtors p) = SOME (d.ctorsM c)’ by simp [] >>
  ‘(FST ctor).levelParams = lps’ by metis_tac [] >>
  qpat_x_assum ‘!c cs. oEL c (CL_BlockShape_memberCtors p) = SOME cs ==> _’
    (drule_then (drule_then mp_tac)) >>
  simp [CL_nestRootCanon_def, CL_BlockShape_nestCtx_def,
        CL_Expr_instantiateLevelParams_self]
QED

(* Lean: ConLeche.Verify.ConstsBound.mono_cons  Model_Inductives_BlockAbsRead.lean:172 *)
Theorem CL_Verify_ConstsBound_mono_cons:
  !(env:CL_Env) (c0:CL_ConstantInfo) (e:CL_Expr).
    CL_Verify_ConstsBound env e ==>
    CL_Verify_ConstsBound <| consts := (c0 :: env.consts) ; tables := env.tables |> e
Proof
  rpt gen_tac >> Induct_on ‘e’ >>
  simp [CL_Verify_ConstsBound_def, CL_Env_findQ_def, FIND_thm] >>
  rw []
QED

(* Lean: ConLeche.Model.BlockData.holeCtx  Model_Inductives_BlockAbsRead.lean:195 *)
Definition CL_Model_BlockData_holeCtx_def:
  (CL_Model_BlockData_holeCtx : 'V CL_Model_BlockData -> (CL_Name -> num) -> CL_Term_Term list)
    (d:'V CL_Model_BlockData)
    (psi:CL_Name -> num) =
    CL_Model_BlockData_params d psi ++
      MAP
        (\(t:num).
           CL_Term_Term_liftN t
             (CL_Semantics_mkPisAV (DROP d.nP (d.ppsM t psi))
                (CL_Term_Term_sort (CL_Model_BlockData_w d psi)))
             0)
        (COUNT_LIST d.k)
End

(* Lean: ConLeche.Model.BlockAbsRead  Model_Inductives_BlockAbsRead.lean:203 *)
Definition CL_Model_BlockAbsRead_def:
  (CL_Model_BlockAbsRead : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> 'V CL_Model_BlockData -> CL_Name list -> num -> num -> CL_ConstantVal # num -> bool)
    (L:'V CL_SetTheory_ops)
    (env:CL_Env)
    (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (d:'V CL_Model_BlockData)
    (lps:CL_Name list)
    (c:num)
    (j:num)
    (ctor:CL_ConstantVal # num) <=>
    CL_Verify_ConstsBound env (d.nfFF c j) /\
    (?(A:CL_Expr).
       CL_nestCanonCrest d.memberNames (MAP CL_Level_param lps) d.nP (FST ctor).type = SOME A /\
       (!(psi:CL_Name -> num).
          ?(abD:CL_Term_Term list) (abN:CL_Term_Term list).
            CL_Verify_denote m env psi (d.nP + d.k) A =
              SOME
                (CL_Semantics_mkPisAV abD
                   (CL_Term_Term_mkAppN (CL_Term_Term_bvar (SND ctor + (d.k - 1 - c)))
                      (CL_Model_BlockData_absE d psi c j))) /\
            CL_Verify_denote m env psi (d.nP + d.k) (d.nfFF c j) =
              SOME
                (CL_Semantics_mkPisAV abN
                   (CL_Term_Term_mkAppN (CL_Term_Term_bvar (SND ctor + (d.k - 1 - c)))
                      (CL_Model_BlockData_absE d psi c j))) /\
            LENGTH abD = SND ctor /\
            LENGTH abN = SND ctor /\
            abN = CL_Model_BlockData_absF d psi c j /\
            CL_Semantics_FieldsEqOn L (REVERSE (CL_Model_BlockData_holeCtx d psi)) abD
              (CL_Model_BlockData_absF d psi c j)))
End

(* Lean: ConLeche.Model.BlockAbsRead.cross  Model_Inductives_BlockAbsRead.lean:220 *)
Theorem CL_Model_BlockAbsRead_cross:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(d:'V CL_Model_BlockData) (lps:CL_Name list) (c:num) (j:num) (ctor:CL_ConstantVal # num).
          CL_Model_BlockAbsRead L env m d lps c j ctor ==>
          (!(c0:CL_ConstantInfo) (B:(CL_Name -> num) -> CL_Term_Term).
             CL_Env_findQ env (CL_ConstantInfo_name c0) = NONE ==>
             CL_Verify_ConstsBound env (FST ctor).type ==>
             (!(m2:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
                CL_Model_EnvModel L <| consts := (c0 :: env.consts) ; tables := env.tables |> m2 ==>
                m2 = CL_Verify_acvalWith m (CL_ConstantInfo_name c0) B ==>
                CL_Model_BlockAbsRead L <| consts := (c0 :: env.consts) ; tables := env.tables |> m2 d lps c
                  j
                  ctor))))
Proof
  PURE_REWRITE_TAC [CL_Model_BlockAbsRead_def] >>
  rpt strip_tac
  >- metis_tac [CL_Verify_ConstsBound_mono_cons] >>
  qexists_tac ‘A’ >> conj_tac >- FIRST_ASSUM ACCEPT_TAC >>
  gen_tac >>
  first_x_assum (qspecl_then [‘psi’] strip_assume_tac) >>
  ‘CL_Model_CanonOf (FST ctor).type A’
    by (PURE_REWRITE_TAC [CL_Model_CanonOf_def] >>
        qexistsl_tac [‘d.memberNames’, ‘MAP CL_Level_param lps’, ‘d.nP’] >> simp []) >>
  ‘CL_Verify_ConstsBound env A’
    by (irule CL_Model_canonOf_constsBound >> qexists_tac ‘(FST ctor).type’ >> simp []) >>
  qexistsl_tac [‘abD’, ‘abN’] >>
  gvs [] >> conj_tac >> irule CL_Model_denote_cons_mono >> simp []
QED
