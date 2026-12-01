Theory CL3_Verify_Inductives_BlockWF_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Inductives_BlockShape CLT_Kernel_Expr CLT_Verify_Inductives_NestedRead CLT_Kernel_ExprOps
  CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Verify_EnvWF CLT_Kernel_Level CLT_Kernel_Name CLT3_Kernel_CoreDefs
  CLT_Kernel_Basis_Names CL_Kernel_Name_1 CL3_Verify_Inductives_DirectInv_1 CL3_Verify_Inductives_DirectInv_2
  CL3_Verify_Inductives_DirectInv_3 CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3
  CL3_Kernel_Inductives_BlockInstall_1 CL3_Verify_Inductives_BlockWF_1 CL3_Verify_Inductives_BlockWF_2
  CL3_Verify_Inductives_BlockWF_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.envWF_consBlockRecs  Verify_Inductives_BlockWF.lean:544 *)
Theorem CL_envWF_consBlockRecs:
  !(q:CL_BlockShape) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list) (env:CL_Env).
    CL_EnvWF env ==>
    (!(r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
       MEM r rs ==>
       ~CL_Expr_hasFvar (FST r).type /\
       CL_Expr_allLevelParamsDefined (FST r).levelParams (FST r).type /\
       CL_Expr_constsResolve env (FST r).type /\
       CL_Expr_looseBVarsBounded 0 (FST r).type /\
       (!(rhs:CL_Expr).
          MEM rhs (FST (SND r)) ==>
          ~CL_Expr_hasFvar rhs /\
          CL_Expr_allLevelParamsDefined (FST r).levelParams rhs /\
          CL_Expr_constsResolve
            (CL_consBlockRecsBare q 0
               (MAP
                  (\(r1:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
                     (FST r1, FST (SND (SND r1))))
                  rs)
               env)
            rhs /\
          CL_Expr_looseBVarsBounded 0 rhs)) ==>
    (!(j:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
       oEL j rs = SOME r ==>
       (!(i:num) (rhs:CL_Expr) (ctor:CL_ConstantVal # num).
          oEL i (FST (SND r)) = SOME rhs ==>
          oEL i (SND (SND (SND r))) = SOME ctor ==>
          CL_BlockShape_rulePrefixAt q j <= CL_BlockShape_majorIdxAt q j /\
          IS_SOME (CL_Expr_stripLams (CL_BlockShape_rulePrefixAt q j + SND ctor) rhs))) ==>
    (!(r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
       MEM r rs ==> CL_LitShapeAt (FST r)) ==>
    CL_EnvWF (CL_consBlockRecs q 0 rs env)
Proof
  rewrite_tac [CL_consBlockRecs_eq_R] >> rpt (gen_tac ORELSE disch_tac) >>
  irule CL_envWF_consBlockRecsR >> asm_rewrite_tac [] >>
  rewrite_tac [CL_sumRulesR_def, SND] >> conj_tac
  >- (rpt (gen_tac ORELSE disch_tac) >>
      drule_then strip_assume_tac CL_sumRules_getElem >> metis_tac []) >>
  rpt (gen_tac ORELSE disch_tac) >>
  drule_then strip_assume_tac CL_sumRules_mem >> simp []
QED

(* Lean: ConLeche.find?_consBlockRecsR_of_ne  Verify_Inductives_BlockWF.lean:588 *)
Theorem CL_findQ_consBlockRecsR_of_ne:
  !(R:num -> CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list)) -> bool # CL_RecRule list) (q:CL_BlockShape) (n:CL_Name) (m:num) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list) (env:CL_Env).
    (!(r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
       MEM r rs ==> n <> (FST r).name) ==>
    CL_Env_findQ (CL_consBlockRecsR R q m rs env) n = CL_Env_findQ env n
Proof
  rpt gen_tac >> qid_spec_tac `env` >> qid_spec_tac `m` >>
  Induct_on `rs` >> simp [CL_consBlockRecsR_def] >>
  rpt strip_tac >>
  `(FST h).name <> n` by metis_tac [] >>
  Cases_on `env` >> simp [CL_Env_findQ_cons, CL_ConstantInfo_name_def,
                          CL_ConstantInfo_toConstantVal_def] >>
  simp [CL_Env_findQ_def]
QED

(* Lean: ConLeche.ne_of_reservedRecName  Verify_Inductives_BlockWF.lean:603 *)
Theorem CL_ne_of_reservedRecName:
  !(rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list) (n:CL_Name).
    (!(r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
       MEM r rs ==> ~CL_reservedRecName (FST r).name) ==>
    CL_reservedRecName n ==>
    (!(r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
       MEM r rs ==> n <> (FST r).name)
Proof
  metis_tac []
QED

Theorem blockwf_lit_lookup[local]:
  (!(r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
       MEM r rs ==> ~CL_reservedRecName (FST r).name) ==>
  MEM n CL_litGuardNames ==>
  CL_Env_findQ (CL_consBlockRecsR R q m rs env) n = CL_Env_findQ env n
Proof
  rpt strip_tac >> irule CL_findQ_consBlockRecsR_of_ne >>
  `CL_reservedRecName n` by simp [CL_reservedRecName_def] >>
  metis_tac [CL_ne_of_reservedRecName]
QED

(* Lean: ConLeche.natLitSupported_consBlockRecsR  Verify_Inductives_BlockWF.lean:613 *)
Theorem CL_natLitSupported_consBlockRecsR:
  !(R:num -> CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list)) -> bool # CL_RecRule list) (q:CL_BlockShape) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list) (env:CL_Env).
    (!(r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
       MEM r rs ==> ~CL_reservedRecName (FST r).name) ==>
    (CL_natLitSupported (CL_consBlockRecsR R q 0 rs env) <=> CL_natLitSupported env)
Proof
  rpt strip_tac >> simp [CL_natLitSupported_def, blockwf_lit_lookup, CL_litGuardNames_def]
QED

(* Lean: ConLeche.strLitSupported_consBlockRecsR  Verify_Inductives_BlockWF.lean:626 *)
Theorem CL_strLitSupported_consBlockRecsR:
  !(R:num -> CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list)) -> bool # CL_RecRule list) (q:CL_BlockShape) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list) (env:CL_Env).
    (!(r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
       MEM r rs ==> ~CL_reservedRecName (FST r).name) ==>
    (CL_strLitSupported (CL_consBlockRecsR R q 0 rs env) <=> CL_strLitSupported env)
Proof
  rpt strip_tac >>
  simp [CL_strLitSupported_def, CL_natLitSupported_consBlockRecsR,
        blockwf_lit_lookup, CL_litGuardNames_def]
QED

Theorem blockwf_flat_mem[local]:
  oEL j L = SOME b /\ MEM x (f b) ==> MEM x (FLAT (MAP f L))
Proof
  simp [MEM_FLAT, MEM_MAP, PULL_EXISTS, oEL_EQ_EL] >> metis_tac [EL_MEM]
QED

(* Lean: ConLeche.flatten_disjoint_of_nodup  Verify_Inductives_BlockWF.lean:647 *)
Theorem CL_flatten_disjoint_of_nodup:
  !(f:'alpha -> 'beta list) (L:'alpha list).
    ALL_DISTINCT (FLAT (MAP f L)) ==>
    (!(i:num) (j:num) (a:'alpha) (b:'alpha).
       i <> j ==>
       oEL i L = SOME a ==>
       oEL j L = SOME b ==>
       (!(x:'beta). MEM x (f a) ==> (!(y:'beta). MEM y (f b) ==> x <> y)))
Proof
  gen_tac >> Induct_on `L` >> simp [oEL_def, ALL_DISTINCT_APPEND] >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> Cases_on `i` >> Cases_on `j` >>
  gvs [oEL_def] >> rpt strip_tac >> gvs [] >>
  metis_tac [blockwf_flat_mem]
QED

(* Lean: ConLeche.BlockShape.ctorNamesAt  Verify_Inductives_BlockWF.lean:678 *)
Definition CL_BlockShape_ctorNamesAt_def:
  (CL_BlockShape_ctorNamesAt : CL_BlockShape -> CL_Name -> CL_Name list) (p:CL_BlockShape) (n:CL_Name) =
    FLAT
      (MAP (\(ms:CL_MemberShape). MAP (\(x:CL_ConstantVal # num). (FST x).name) ms.ctors)
         (FILTER (\(ms:CL_MemberShape). ms.cvT.name = n) p.members))
End

(* Lean: ConLeche.BlockShape.mem_ctorNamesAt  Verify_Inductives_BlockWF.lean:684 *)
Theorem CL_BlockShape_mem_ctorNamesAt:
  !(p:CL_BlockShape) (ms:CL_MemberShape) (c:CL_ConstantVal # num).
    MEM ms p.members ==> MEM c ms.ctors ==> MEM (FST c).name (CL_BlockShape_ctorNamesAt p ms.cvT.name)
Proof
  simp [CL_BlockShape_ctorNamesAt_def, MEM_FLAT, MEM_MAP, MEM_FILTER, PULL_EXISTS] >>
  metis_tac []
QED

(* Lean: ConLeche.BlockShape.ctorNamesAt_mem  Verify_Inductives_BlockWF.lean:689 *)
Theorem CL_BlockShape_ctorNamesAt_mem:
  !(p:CL_BlockShape) (n:CL_Name) (n':CL_Name).
    MEM n' (CL_BlockShape_ctorNamesAt p n) ==>
    (?(ms:CL_MemberShape).
       MEM ms p.members /\
       ms.cvT.name = n /\
       (?(c:CL_ConstantVal # num). MEM c ms.ctors /\ (FST c).name = n'))
Proof
  simp [CL_BlockShape_ctorNamesAt_def, MEM_FLAT, MEM_MAP, MEM_FILTER, PULL_EXISTS] >>
  metis_tac []
QED

(* Lean: ConLeche.blockCtorNames_out  Verify_Inductives_BlockWF.lean:698 *)
Theorem CL_blockCtorNames_out:
  !(p1:CL_BlockShape).
    ALL_DISTINCT (MAP (\(x:CL_ConstantVal # num). (FST x).name) (CL_BlockShape_allCtors p1)) ==>
    (!(m:num) (msm:CL_MemberShape).
       oEL m p1.members = SOME msm ==>
       (!(n:CL_Name).
          MEM n (MAP (\(x:CL_ConstantVal # num). (FST x).name) msm.ctors) ==>
          (!(T'':CL_Name).
             MEM T'' (CL_BlockShape_memberNames p1) ==>
             T'' <> msm.cvT.name ==>
             ~MEM n (CL_BlockShape_ctorNamesAt p1 T''))))
Proof
  let
    val distinct = Q.ISPEC `\(ms:CL_MemberShape). MAP (\(x:CL_ConstantVal # num). (FST x).name) ms.ctors`
      CL_flatten_disjoint_of_nodup
  in
    simp [CL_BlockShape_allCtors_def, listTheory.MAP_FLAT, MAP_MAP_o, combinTheory.o_DEF] >>
    rpt strip_tac >>
    drule_then (qx_choose_then `ms` strip_assume_tac) CL_BlockShape_ctorNamesAt_mem >>
    `?j. oEL j p1.members = SOME ms` by metis_tac [MEM_EL, oEL_EQ_EL] >>
    `j <> m` by metis_tac [SOME_11] >>
    `MEM n (MAP (\(x:CL_ConstantVal # num). (FST x).name) ms.ctors)`
      by (simp [MEM_MAP] >> metis_tac []) >>
    qpat_x_assum `ALL_DISTINCT _` (fn h =>
      mp_tac (Q.SPECL [`j`, `m`, `ms`, `msm`] (MATCH_MP distinct h))) >>
    simp [] >> metis_tac []
  end
QED
