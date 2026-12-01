Theory CL3_Model_Inductives_BlockCover_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Kernel_Name CLT3_Kernel_Inductives_BlockInstall CLT3_Kernel_Inductives_BlockShape CLT_Kernel_Expr
  CLT3_Kernel_Inductives_RecCheck CLT_Kernel_ExprOps CLT3_Kernel_Level CLT3_Kernel_Error
  CLT3_Kernel_Inductives_SumInstall CLT3_Kernel_Env CLT_Kernel_CoreDefs CLT3_Kernel_CheckerBase
  CLT_Kernel_Level CLT_Kernel_PropWhen CL3_Kernel_Inductives_SumInstall_1 CL3_Kernel_Inductives_BlockInstall_1
  CL3_Kernel_Inductives_RecCheck_1 CL3_Kernel_Inductives_BlockTail_1 CL3_Verify_InferLemmas_1
  CL3_Verify_InferLemmas_2 CL3_Verify_InferLemmas_3 CL3_Verify_InferLemmas_4 CL3_Verify_InferLemmas_5
  CL3_Verify_InferLemmas_6 CL3_Verify_InferLemmas_7 CL3_Verify_InferLemmas_8 CL3_Verify_InferLemmas_9
  CL3_Verify_InferLemmas_10 CL3_Verify_InferLemmas_11 CL3_Verify_InferLemmas_12 CL3_Verify_InferLemmas_13
  CL3_Verify_InferLemmas_14 CL3_Verify_InferLemmas_15 CL3_Verify_InferLemmas_16 CL3_Verify_InferLemmas_17
  CL3_Verify_InferLemmas_18 CL3_Verify_InferLemmas_19 CL3_Verify_InferLemmas_20 CL3_Verify_EnvWF_1
  CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3 CL3_Verify_ExceptBind_1 CL3_Kernel_TypeChecker_1
  CL3_Verify_Extend_Inversions_1 CL3_Kernel_CheckerBase_1 CL3_Model_Inductives_BlockCover_2
  CL3_Model_Inductives_BlockCover_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.consSumCtors_consts  Model_Inductives_BlockCover.lean:128 *)
Theorem CL_Model_consSumCtors_consts:
  !(nP:num) (TT:CL_Name) (cs:(CL_ConstantVal # num) list) (env:CL_Env).
    (CL_consSumCtors nP TT cs env).consts =
      REVERSE (MAP (\(c:CL_ConstantVal # num). CL_ConstantInfo_ctorInfo (FST c) nP (SND c) TT) cs) ++
        env.consts
Proof
  Induct_on `cs` >> simp [CL_consSumCtors_def, REVERSE_APPEND, APPEND_ASSOC]
QED

(* Lean: ConLeche.Model.consSumCtors_tables  Model_Inductives_BlockCover.lean:139 *)
Theorem CL_Model_consSumCtors_tables:
  !(nP:num) (TT:CL_Name) (L:(CL_ConstantVal # num) list) (env:CL_Env).
    (CL_consSumCtors nP TT L env).tables = env.tables
Proof
  Induct_on `L` >> simp [CL_consSumCtors_def]
QED

(* Lean: ConLeche.Model.consBlockCtors_tables  Model_Inductives_BlockCover.lean:146 *)
Theorem CL_Model_consBlockCtors_tables:
  !(nP:num) (L:(CL_Name # (CL_ConstantVal # num) list) list) (env:CL_Env).
    (CL_consBlockCtors nP L env).tables = env.tables
Proof
  Induct_on `L` >> simp [CL_consBlockCtors_def] >>
  Cases_on `h` >> simp [CL_consBlockCtors_def, CL_Model_consSumCtors_tables]
QED

(* Lean: ConLeche.Model.consBlockInds_tables  Model_Inductives_BlockCover.lean:155 *)
Theorem CL_Model_consBlockInds_tables:
  !(p1:CL_BlockShape) (isRec:bool) (cvs:CL_ConstantVal list) (i:num) (env:CL_Env).
    (CL_consBlockInds p1 isRec cvs i env).tables = env.tables
Proof
  Induct_on `cvs` >> simp [CL_consBlockInds_def]
QED

(* Lean: ConLeche.Model.consBlockRecsT_tables  Model_Inductives_BlockCover.lean:161 *)
Theorem CL_Model_consBlockRecsT_tables:
  !(q:CL_BlockShape) (m:num) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (env:CL_Env).
    (CL_consBlockRecsT q m out env).tables = env.tables
Proof
  rpt gen_tac >> qid_spec_tac `env` >> qid_spec_tac `m` >> qid_spec_tac `out` >>
  Induct >> simp [CL_consBlockRecsT_def] >>
  rpt gen_tac >> rename1 `(CL_consBlockRecsT _ _ (hd::tl) _).tables = _` >>
  PairCases_on `hd` >> simp [CL_consBlockRecsT_def]
QED

(* Lean: ConLeche.Model.consBlockCtors_consts  Model_Inductives_BlockCover.lean:167 *)
Theorem CL_Model_consBlockCtors_consts:
  !(nP:num) (L:(CL_Name # (CL_ConstantVal # num) list) list) (env:CL_Env).
    (CL_consBlockCtors nP L env).consts =
      REVERSE
        (FLAT
           (MAP
              (\(g:CL_Name # (CL_ConstantVal # num) list).
                 MAP (\(c:CL_ConstantVal # num). CL_ConstantInfo_ctorInfo (FST c) nP (SND c) (FST g))
                   (SND g))
              L)) ++
        env.consts
Proof
  Induct_on `L` >> simp [CL_consBlockCtors_def] >>
  Cases_on `h` >>
  simp [CL_consBlockCtors_def, CL_Model_consSumCtors_consts, REVERSE_APPEND, APPEND_ASSOC]
QED

(* Lean: ConLeche.Model.consBlockInds_consts  Model_Inductives_BlockCover.lean:179 *)
Theorem CL_Model_consBlockInds_consts:
  !(p1:CL_BlockShape) (isRec:bool) (cvs:CL_ConstantVal list) (i:num) (env:CL_Env).
    ?(new:CL_ConstantInfo list).
      (CL_consBlockInds p1 isRec cvs i env).consts = new ++ env.consts /\
      (!(c:CL_ConstantInfo).
         MEM c new ==>
         (?(cv:CL_ConstantVal).
            MEM cv cvs /\ (?(j:num). c = CL_ConstantInfo_indInfo cv (CL_blockCapsAt p1 j isRec))))
Proof
  Induct_on `cvs` >- (simp [CL_consBlockInds_def] >> qexists_tac `[]` >> simp []) >>
  simp [CL_consBlockInds_def] >> rpt gen_tac >>
  qmatch_goalsub_abbrev_tac `CL_consBlockInds _ _ _ ii en` >>
  first_x_assum (qspecl_then [`p1`, `isRec`, `ii`, `en`] strip_assume_tac) >>
  qexists_tac `new ++ [HD en.consts]` >> conj_tac
  >- (qpat_x_assum `_.consts = new ++ _` SUBST1_TAC >>
      ONCE_REWRITE_TAC [GSYM APPEND_ASSOC] >> simp [Abbr `en`]) >>
  simp [MEM_APPEND, Abbr `en`] >> metis_tac []
QED

(* Lean: ConLeche.Model.consBlockRecsT_consts  Model_Inductives_BlockCover.lean:197 *)
Theorem CL_Model_consBlockRecsT_consts:
  !(q:CL_BlockShape) (m:num) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (env:CL_Env).
    ?(new:CL_ConstantInfo list).
      (CL_consBlockRecsT q m out env).consts = new ++ env.consts /\
      (!(c:CL_ConstantInfo).
         MEM c new ==>
         (?(oo:CL_ConstantVal # (CL_TargetMajor # CL_Expr list)).
            MEM oo out /\
            (?(mI:num) (rP:num) (isK:bool) (rules:CL_RecRule list).
               c = CL_ConstantInfo_recInfo (FST oo) mI rP isK rules)))
Proof
  Induct_on `out` >- (simp [CL_consBlockRecsT_def] >> qexists_tac `[]` >> simp []) >>
  rpt gen_tac >> qmatch_goalsub_rename_tac `CL_consBlockRecsT _ _ (hd::tl) _` >>
  PairCases_on `hd` >> simp [CL_consBlockRecsT_def] >>
  qmatch_goalsub_abbrev_tac `CL_consBlockRecsT _ mm _ en` >>
  first_x_assum (qspecl_then [`q`, `mm`, `en`] strip_assume_tac) >>
  qexists_tac `new ++ [HD en.consts]` >> conj_tac
  >- (qpat_x_assum `_.consts = new ++ _` SUBST1_TAC >>
      ONCE_REWRITE_TAC [GSYM APPEND_ASSOC] >> simp [Abbr `en`]) >>
  simp [MEM_APPEND, Abbr `en`] >> rpt strip_tac
  >- metis_tac [] >>
  qexists_tac `(hd0, hd1, hd2)` >> simp []
QED

(* Lean: ConLeche.Model.getAppFn_mkAppN_const  Model_Inductives_BlockCover.lean:223 *)
Theorem CL_Model_getAppFn_mkAppN_const:
  !(n:CL_Name) (us:CL_Level list) (args:CL_Expr list).
    CL_Expr_getAppFn (CL_Expr_mkAppN (CL_Expr_const n us) args) = CL_Expr_const n us
Proof
  simp [CL_Expr_getAppFn_mkAppN, CL_Expr_getAppFn_def]
QED

(* Lean: ConLeche.Model.checkBlockTele_nodup  Model_Inductives_BlockCover.lean:227 *)
Theorem CL_Model_checkBlockTele_nodup:
  !(env:CL_Env) (nP:num) (ms:CL_MemberShape) (FF:num) (r:CL_ConstantVal # CL_Level).
    CL_checkBlockTele_CheckM (CL_fueledOps CL_CheckMode_verified FF) env nP ms = CL_Except_ok r ==>
    ALL_DISTINCT ms.cvT.levelParams
Proof
  simp [CL_checkBlockTele_CheckM_def, Once CL_Except_bind_ok] >>
  rpt strip_tac >>
  rename1 `CL_checkConstantVal_CheckM _ _ _ _ _ _ = CL_Except_ok a` >>
  Cases_on `a` >>
  drule CL_checkConstantVal_inv >> strip_tac >>
  irule CL_nodup_of_nameNodup >> ASM_REWRITE_TAC []
QED

(* Lean: ConLeche.Model.blockCapsAt_all  Model_Inductives_BlockCover.lean:236 *)
Theorem CL_Model_blockCapsAt_all:
  !(p:CL_BlockShape) (mi:num) (isRec:bool). (CL_blockCapsAt p mi isRec).all = CL_BlockShape_memberNames p
Proof
  rpt gen_tac >> PURE_REWRITE_TAC [CL_blockCapsAt_def] >>
  Cases_on `(CL_List_getD p.members mi CL_instInhabitedMemberShape).ctors` >>
  simp [] >> Cases_on `t` >> simp []
QED

(* Lean: ConLeche.Model.blockCapsAt_nparams  Model_Inductives_BlockCover.lean:240 *)
Theorem CL_Model_blockCapsAt_nparams:
  !(p:CL_BlockShape) (mi:num) (isRec:bool). (CL_blockCapsAt p mi isRec).nparams = p.nP
Proof
  rpt gen_tac >> PURE_REWRITE_TAC [CL_blockCapsAt_def] >>
  Cases_on `(CL_List_getD p.members mi CL_instInhabitedMemberShape).ctors` >>
  simp [] >> Cases_on `t` >> simp []
QED

(* Lean: ConLeche.Model.blockCapsAt_ctors  Model_Inductives_BlockCover.lean:244 *)
Theorem CL_Model_blockCapsAt_ctors:
  !(p:CL_BlockShape) (mi:num) (isRec:bool).
    (CL_blockCapsAt p mi isRec).ctors =
      MAP (\(x:CL_ConstantVal # num). (FST x).name)
        (CL_List_getD p.members mi CL_instInhabitedMemberShape).ctors
Proof
  rpt gen_tac >> PURE_REWRITE_TAC [CL_blockCapsAt_def] >>
  Cases_on `(CL_List_getD p.members mi CL_instInhabitedMemberShape).ctors` >>
  simp [] >> Cases_on `t` >> simp []
QED

Theorem CL_BlockCover_getD_clauses[local]:
  (!i d. CL_List_getD [] i d = d) /\
  (!h t d. CL_List_getD (h::t) 0 d = h) /\
  (!h t i d. CL_List_getD (h::t) (SUC i) d = CL_List_getD t i d)
Proof
  simp [CL_List_getD_def, CL_Option_getD_def, oEL_def]
QED

(* Lean: ConLeche.Model.memberCtors_names_getD  Model_Inductives_BlockCover.lean:251 *)
Theorem CL_Model_memberCtors_names_getD:
  !(memberCtors:(CL_ConstantVal # num) list list) (members:CL_MemberShape list).
    MAP
      (\(x:(CL_ConstantVal # num) list). MAP (\(ctor:CL_ConstantVal # num). ((FST ctor).name, SND ctor)) x)
      memberCtors =
      MAP (\(ms:CL_MemberShape). MAP (\(c:CL_ConstantVal # num). ((FST c).name, SND c)) ms.ctors) members ==>
    (!(m:num).
       MAP (\(x:CL_ConstantVal # num). (FST x).name) (CL_List_getD memberCtors m []) =
         MAP (\(x:CL_ConstantVal # num). (FST x).name)
           (CL_List_getD members m CL_instInhabitedMemberShape).ctors)
Proof
  Induct_on `memberCtors` >> Cases_on `members` >>
  simp [CL_BlockCover_getD_clauses] >>
  TRY (simp [CL_instInhabitedMemberShape_def] >> NO_TAC) >>
  rpt strip_tac >> Cases_on `m` >> simp [CL_BlockCover_getD_clauses] >>
  TRY (qpat_x_assum `MAP _ _ = MAP _ _`
       (mp_tac o AP_TERM ``MAP FST : (CL_Name # num) list -> CL_Name list``) >>
      simp [MAP_MAP_o, combinTheory.o_DEF] >> NO_TAC) >>
  qpat_x_assum `!ms. _` drule >> simp []
QED
