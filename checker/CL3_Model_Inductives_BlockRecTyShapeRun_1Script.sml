Theory CL3_Model_Inductives_BlockRecTyShapeRun_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Inductives_BlockShape CLT_Term_Syntax CLT_Kernel_Env CLT_Kernel_Name CLT_Kernel_ExprOps
  CLT_Semantics_Sat CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_Semantics_Tower_TowerKit CLT_Kernel_CoreDefs
  CLT_Kernel_Expr CL_Verify_Denote_IndFrame_1 CL_Kernel_ExprOps_1 CLT_Model_Currency CLT_Verify_Denote
  CL3_Model_Inductives_FormerInEnv_1 CL3_Model_Inductives_FormerInEnv_2 CL3_Model_Inductives_BlockRep_1
  CL3_Model_Inductives_BlockRep_2 CL3_Model_Inductives_BlockRep_3 CL3_Model_Inductives_BlockRep_4
  CL3_Model_Inductives_BlockRep_5 CL3_Model_Inductives_StructFrameKit_1 CL3_Model_Inductives_StructFrameKit_2
  CL3_Model_Inductives_StructFrameKit_3 CL3_Model_Inductives_StructFrameKit_4
  CL3_Model_Inductives_StructFrameKit_5 CL3_Model_Inductives_StructFrameKit_6
  CL3_Model_Inductives_StructFrameKit_7 CL3_Model_Inductives_StructFrameKit_8
  CL3_Model_Inductives_StructFrameKit_9 CL3_Model_Inductives_StructFrameKit_10 CL3_Verify_Denote_ConstsBound_1
  CL3_Verify_Denote_ConstsBound_2 CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
  CL3_Model_Inductives_BlockRecTyping_1 CL3_Model_Inductives_BlockRecTyping_2
  CL3_Model_Inductives_BlockRecTyping_3 CL3_Model_Inductives_BlockRecRule_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.BlockMembersRun  Model_Inductives_BlockRecTyShapeRun.lean:86 *)
Definition CL_Model_BlockMembersRun_def:
  (CL_Model_BlockMembersRun : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> 'V CL_Model_BlockData -> CL_BlockShape -> bool)
    (L:'V CL_SetTheory_ops)
    (envC:CL_Env)
    (mo:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (d:'V CL_Model_BlockData)
    (q:CL_BlockShape) <=>
    d.nP = q.nP /\
    d.k = LENGTH q.members /\
    LENGTH (CL_BlockShape_formers q) = d.k /\
    (!(m:num) (cvTb:CL_ConstantVal).
       oEL m (CL_BlockShape_formers q) = SOME cvTb ==>
       CL_Model_BlockData_memberName d m = cvTb.name /\
       cvTb.levelParams = CL_BlockShape_lps q /\
       (?(caps:CL_IndCaps). CL_Model_FormerInEnv L envC mo cvTb caps) /\
       ~CL_Expr_hasFvar cvTb.type /\
       CL_Expr_looseBVarsBounded 0 cvTb.type /\
       CL_Model_FormerData L envC mo cvTb (d.nP + CL_Model_BlockData_nIdxAt d m) d.resSort (d.ppsM m)) /\
    (!(m:num) (ms:CL_MemberShape).
       oEL m q.members = SOME ms ==>
       CL_Model_BlockData_memberName d m = ms.cvT.name /\ CL_Model_BlockData_nIdxAt d m = ms.nIdx) /\
    (!(m:num) (psi:CL_Name -> num).
       m < d.k ==>
       (?(B:CL_Term_Term).
          mo (CL_Model_BlockData_memberName d m) psi = CL_Semantics_mkLamsAV (d.ppsM m psi) B)) /\
    (!(m:num).
       m < d.k ==>
       (!(psi:CL_Name -> num) (rho:num -> 'V).
          CL_Semantics_Sat L (REVERSE (TAKE d.nP (d.ppsM m psi))) rho <=>
            CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_params d psi)) rho))
End

(* Lean: ConLeche.Model.blockMembers_IdsM_length  Model_Inductives_BlockRecTyShapeRun.lean:146 *)
Theorem CL_Model_blockMembers_IdsM_length:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envC:CL_Env) (mo:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L envC mo ==>
       (!(d:'V CL_Model_BlockData) (q:CL_BlockShape).
          CL_Model_BlockMembersRun L envC mo d q ==>
          (!(mm:num).
             mm < d.k ==>
             (!(psi:CL_Name -> num).
                LENGTH (CL_Model_BlockData_IdsM d mm psi) = CL_Model_BlockData_nIdxAt d mm))))
Proof
  rw [CL_Model_BlockMembersRun_def] >>
  ‘?cvTb. oEL mm (CL_BlockShape_formers q) = SOME cvTb’ by
    (simp [oEL_THM] >> metis_tac []) >>
  ‘CL_Model_FormerData L envC mo cvTb
      (d.nP + CL_Model_BlockData_nIdxAt d mm) d.resSort (d.ppsM mm)’ by
    metis_tac [] >>
  fs [CL_Model_FormerData_def, CL_Model_BlockData_IdsM_def]
QED

Theorem block_reverse_index[local]:
  !D j:num. j < D ==> D - 1 - j < D /\ D - 1 - (D - 1 - j) = j
Proof
  rpt strip_tac >> decide_tac
QED

Theorem block_oEL_reverse[local]:
  !l j (x:'a). oEL j (REVERSE l) = SOME x ==>
    j < LENGTH l /\ oEL (LENGTH l - 1 - j) l = SOME x
Proof
  rpt gen_tac >> PURE_REWRITE_TAC [oEL_EQ_EL, LENGTH_REVERSE] >> strip_tac >>
  ‘LENGTH l - 1 - j < LENGTH l’ by metis_tac [block_reverse_index] >>
  ‘PRE (LENGTH l - j) = LENGTH l - 1 - j’ by decide_tac >>
  ASM_SIMP_TAC bool_ss [EL_REVERSE]
QED

(* Lean: ConLeche.Model.walkCtx_blockFrame  Model_Inductives_BlockRecTyShapeRun.lean:183 *)
Theorem CL_Model_walkCtx_blockFrame:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envT:CL_Env) (mT:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L envT mT ==>
       (!(psi:CL_Name -> num) (rP:num) (nF:num) (nR:num) (recTy:CL_Expr) (crest:CL_Expr) (ihTele:CL_Expr) (fvsPref:CL_Expr list) (fvsF:CL_Expr list) (fvsIh:CL_Expr list) (o1:CL_Expr) (o2:CL_Expr) (o3:CL_Expr).
          CL_openPisAtFvars rP recTy 0 = SOME (fvsPref, o1) ==>
          CL_openPisAtFvars nF crest rP = SOME (fvsF, o2) ==>
          CL_openPisAtFvars nR ihTele (rP + nF) = SOME (fvsIh, o3) ==>
          (!(pdoms:CL_Term_Term list) (fdoms:CL_Term_Term list) (ihdoms:CL_Term_Term list).
             LENGTH pdoms = rP ==>
             LENGTH fdoms = nF ==>
             LENGTH ihdoms = nR ==>
             (!(i:num) (x:CL_Expr).
                oEL i (fvsPref ++ fvsF ++ fvsIh) = SOME x ==>
                CL_Verify_denote mT envT psi i (CL_Expr_fvarTypeD x) =
                  SOME
                    (CL_List_getD (REVERSE ihdoms ++ REVERSE (pdoms ++ fdoms)) (rP + nF + nR - 1 - i)
                       CL_Term_instInhabitedTerm)) ==>
             (!(i:num).
                i < rP + nF + nR ==>
                (!(rho:num -> 'V).
                   CL_Semantics_Sat L (REVERSE ihdoms ++ REVERSE (pdoms ++ fdoms)) rho ==>
                   CL_Model_WellDenotedTy L (\(j:num). rho (j + (rP + nF + nR - 1 - i) + 1))
                     (CL_List_getD (REVERSE ihdoms ++ REVERSE (pdoms ++ fdoms)) (rP + nF + nR - 1 - i)
                        CL_Term_instInhabitedTerm))) ==>
             (!(x:CL_Expr).
                MEM x (fvsPref ++ fvsF ++ fvsIh) ==> CL_Expr_looseBVarsBounded 0 (CL_Expr_fvarTypeD x)) ==>
             (!(x:CL_Expr). MEM x (fvsPref ++ fvsF ++ fvsIh) ==> CL_Verify_ConstsBound envT x) ==>
             (!(x:CL_Expr).
                MEM x (fvsPref ++ fvsF ++ fvsIh) ==>
                (!(l:num # CL_Expr).
                   MEM l (CL_Expr_fvarLeaves (CL_Expr_fvarTypeD x)) ==>
                   MEM (CL_Expr_fvar (FST l) (SND l)) (fvsPref ++ fvsF ++ fvsIh))) ==>
             (!(rho0:num -> 'V) (xs:'V list) (fs:'V list) (ihvals:'V list).
                CL_Semantics_SpineFit L rho0 (pdoms ++ fdoms) (xs ++ fs) ==>
                CL_Semantics_SpineFit L (CL_Semantics_consList (xs ++ fs) rho0) ihdoms ihvals ==>
                CL_Model_WalkCtx L envT mT psi (rP + nF + nR)
                  (CL_Semantics_consList ihvals (CL_Semantics_consList (xs ++ fs) rho0))
                  (REVERSE ihdoms ++ REVERSE (pdoms ++ fdoms))
                  (REVERSE (fvsPref ++ fvsF ++ fvsIh))))))
Proof
  rpt strip_tac >>
  qpat_x_assum ‘CL_openPisAtFvars rP recTy 0 = _’
    (assume_tac o MATCH_MP CL_Verify_openPisAtFvars_length) >>
  qpat_x_assum ‘CL_openPisAtFvars nF crest rP = _’
    (assume_tac o MATCH_MP CL_Verify_openPisAtFvars_length) >>
  qpat_x_assum ‘CL_openPisAtFvars nR ihTele (rP + nF) = _’
    (assume_tac o MATCH_MP CL_Verify_openPisAtFvars_length) >>
  ‘LENGTH (fvsPref ++ fvsF ++ fvsIh) = rP + nF + nR’ by
    (PURE_REWRITE_TAC [LENGTH_APPEND] >> decide_tac) >>
  PURE_REWRITE_TAC [CL_Model_WalkCtx_def] >> rpt conj_tac
  >| [irule CL_Model_sat_blockFrame_length >> simp [],
      irule CL_Model_sat_blockFrame >> simp [],
      rpt gen_tac >> disch_then (mp_tac o MATCH_MP block_oEL_reverse) >>
      PURE_ASM_REWRITE_TAC [] >> strip_tac >>
      drule_then strip_assume_tac block_reverse_index >>
      qpat_x_assum ‘!i x. oEL i _ = SOME x ==> _’
        (qspecl_then [‘rP + nF + nR - 1 - j’, ‘x’] mp_tac) >>
      ASM_SIMP_TAC bool_ss [],
      gen_tac >> disch_then (strip_assume_tac o MATCH_MP block_reverse_index) >>
      qpat_x_assum ‘!i:num. i < _ ==> _’
        (qspec_then ‘rP + nF + nR - 1 - s’ mp_tac) >>
      ASM_SIMP_TAC bool_ss [],
      ASM_SIMP_TAC bool_ss [MEM_REVERSE],
      ASM_SIMP_TAC bool_ss [MEM_REVERSE],
      PURE_REWRITE_TAC [MEM_REVERSE] >> rpt strip_tac >>
      qpat_x_assum ‘!x. MEM x _ ==> !l. _’
        (qspec_then ‘x’ (fn th =>
           qpat_x_assum ‘MEM (x:CL_Expr) _’
             (qspec_then ‘l’ mp_tac o MATCH_MP th))) >>
      ASM_SIMP_TAC bool_ss []]
QED
