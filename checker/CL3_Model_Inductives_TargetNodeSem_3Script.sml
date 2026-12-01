Theory CL3_Model_Inductives_TargetNodeSem_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Kernel_Name CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Error CLT3_Kernel_Inductives_BlockShape
  CLT_Kernel_CoreDefs CLT_Kernel_Env CLT3_Kernel_Env CLT3_Kernel_Inductives_BlockInstall CLT_Term_Syntax
  CLT_Verify_Denote_Lemmas CLT_Verify_Denote CLT3_Kernel_Name CLT_Term_Subst CLT_SetTheory_Core
  CLT_Model_Env_EnvModel CLT3_Kernel_ExprOps CLT3_Kernel_CheckerBase CLT_Verify_Shift CLT_Kernel_ExprOps
  CLT_Verify_InferLeaves CL3_Verify_Inductives_PosNodes_1 CL3_Model_Inductives_PosDerivTie_1
  CL3_Verify_Inductives_PosDeriv_1 CL3_Verify_Inductives_PosDeriv_2 CL3_Verify_Inductives_PosDeriv_3
  CL3_Kernel_Inductives_Positivity_1 CL3_Kernel_TypeChecker_1 CL3_Kernel_CheckerBase_1 CL3_Model_CtxOkP_1
  CL3_Model_Inductives_PosDerivNodes_1 CL3_Model_Inductives_PosDerivNodes_2
  CL3_Model_Inductives_PosDerivNodes_3 CL3_Model_Inductives_PosDerivNodes_4
  CL3_Model_Inductives_PosDerivNodes_5 CL3_Model_Inductives_ContFrame_1 CL3_Model_Inductives_ContFrame_2
  CL3_Model_Inductives_ContFrame_3 CL3_Model_Inductives_TargetNodeSem_1 CL3_Model_Inductives_TargetNodeSem_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem target_mem_nodes:
  !t r. MEM t (CL_PosTree_nodes r) <=>
        t = r \/ MEM t (CL_PosTree_forest (CL_PosTree_kids r))
Proof
  gen_tac >> Cases >> simp [CL_PosTree_nodes_def, CL_PosTree_kids_def]
QED

Theorem target_height_bound:
  !n r k. CL_PosTree_height r <= SUC n /\ MEM k (CL_PosTree_kids r) ==>
          CL_PosTree_height k <= n
Proof
  rpt strip_tac >> drule CL_PosTree_height_kid >> decide_tac
QED

(* Lean: ConLeche.Model.PosTree.nodes_kid  Model_Inductives_TargetNodeSem.lean:175 *)
Theorem CL_Model_PosTree_nodes_kid:
  !(n:num) (r:CL_PosTree).
    CL_PosTree_height r <= n ==>
    (!(t:CL_PosTree) (k:CL_PosTree).
       MEM t (CL_PosTree_nodes r) ==> MEM k (CL_PosTree_kids t) ==> MEM k (CL_PosTree_nodes r))
Proof
  Induct_on `n`
  >- (Cases >> simp [CL_PosTree_height_def] >> decide_tac)
  >> rpt strip_tac
  >> qpat_x_assum `MEM t (CL_PosTree_nodes r)`
       (mp_tac o REWRITE_RULE [target_mem_nodes])
  >> simp [CL_Model_PosTree_mem_forest_iff]
  >> strip_tac
  >- (simp [target_mem_nodes] >> disj2_tac >>
      irule CL_PosTree_mem_forest_of_mem >> gvs [])
  >> rename1 `MEM child (CL_PosTree_kids r)`
  >> `CL_PosTree_height child <= n` by metis_tac [target_height_bound]
  >> simp [target_mem_nodes] >> disj2_tac
  >> simp [CL_Model_PosTree_mem_forest_iff] >> qexists_tac `child`
  >> metis_tac []
QED

(* Lean: ConLeche.Model.PosTree.mem_forest_kid  Model_Inductives_TargetNodeSem.lean:188 *)
Theorem CL_Model_PosTree_mem_forest_kid:
  !(ts:CL_PosTree list) (t:CL_PosTree) (k:CL_PosTree).
    MEM t (CL_PosTree_forest ts) ==> MEM k (CL_PosTree_kids t) ==> MEM k (CL_PosTree_forest ts)
Proof
  simp [CL_Model_PosTree_mem_forest_iff] >> rpt strip_tac
  >> rename1 `MEM r ts` >> qexists_tac `r` >> simp []
  >> metis_tac [CL_Model_PosTree_nodes_kid, LESS_EQ_REFL]
QED

(* Lean: ConLeche.Model.PosTree.mem_forest_of_reached  Model_Inductives_TargetNodeSem.lean:194 *)
Theorem CL_Model_PosTree_mem_forest_of_reached:
  !(ts:CL_PosTree list) (t:CL_PosTree). CL_PosTree_Reached ts t ==> MEM t (CL_PosTree_forest ts)
Proof
  gen_tac >> ho_match_mp_tac CL_PosTree_Reached_ind >>
  metis_tac [CL_PosTree_mem_forest_of_mem, CL_Model_PosTree_mem_forest_kid]
QED

(* Lean: ConLeche.Model.PosTree.nodes_parent  Model_Inductives_TargetNodeSem.lean:201 *)
Theorem CL_Model_PosTree_nodes_parent:
  !(n:num) (r:CL_PosTree).
    CL_PosTree_height r <= n ==>
    (!(t:CL_PosTree).
       MEM t (CL_PosTree_nodes r) ==>
       t = r \/ (?(p:CL_PosTree). MEM p (CL_PosTree_nodes r) /\ MEM t (CL_PosTree_kids p)))
Proof
  Induct_on `n`
  >- (Cases >> simp [CL_PosTree_height_def] >> decide_tac)
  >> rpt strip_tac
  >> qpat_x_assum `MEM t (CL_PosTree_nodes r)`
       (mp_tac o REWRITE_RULE [target_mem_nodes])
  >> simp [CL_Model_PosTree_mem_forest_iff]
  >> strip_tac >> simp []
  >> rename1 `MEM child (CL_PosTree_kids r)`
  >> `CL_PosTree_height child <= n` by metis_tac [target_height_bound]
  >> `t = child \/ ?p. MEM p (CL_PosTree_nodes child) /\ MEM t (CL_PosTree_kids p)`
    by metis_tac []
  >> pop_assum strip_assume_tac
  >- (disj2_tac >> qexists_tac `r` >> simp [target_mem_nodes])
  >> disj2_tac >> rename1 `MEM p (CL_PosTree_nodes child)`
  >> qexists_tac `p` >> simp [target_mem_nodes] >> disj2_tac
  >> simp [CL_Model_PosTree_mem_forest_iff] >> qexists_tac `child` >> simp []
QED

(* Lean: ConLeche.Model.PosTree.forest_parent  Model_Inductives_TargetNodeSem.lean:216 *)
Theorem CL_Model_PosTree_forest_parent:
  !(ts:CL_PosTree list) (t:CL_PosTree).
    MEM t (CL_PosTree_forest ts) ==>
    MEM t ts \/ (?(p:CL_PosTree). MEM p (CL_PosTree_forest ts) /\ MEM t (CL_PosTree_kids p))
Proof
  simp [CL_Model_PosTree_mem_forest_iff] >> rpt strip_tac
  >> rename1 `MEM r ts`
  >> `t = r \/ ?p. MEM p (CL_PosTree_nodes r) /\ MEM t (CL_PosTree_kids p)`
     by metis_tac [CL_Model_PosTree_nodes_parent, LESS_EQ_REFL]
  >> metis_tac []
QED

(* Lean: ConLeche.Model.MemberForests  Model_Inductives_TargetNodeSem.lean:227 *)
Definition CL_Model_MemberForests_def:
  (CL_Model_MemberForests : num -> CL_Env -> CL_BlockShape -> CL_Expr list list -> CL_Expr list -> CL_NestCtorNf list -> CL_PosTree list -> bool)
    (FF:num)
    (envI:CL_Env)
    (pp:CL_BlockShape)
    (nfsR:CL_Expr list list)
    (fvsP:CL_Expr list)
    (tbl:CL_NestCtorNf list)
    (ns:CL_PosTree list) <=>
    ?(cvTa0:CL_ConstantVal) (rest:CL_Expr) (holes:CL_Expr list).
      CL_List_headQ (CL_BlockShape_formers pp) = SOME cvTa0 /\
      CL_openPisAtFvars pp.nP cvTa0.type 0 = SOME (fvsP, rest) /\
      CL_nestHoles (CL_BlockShape_nestCtx pp fvsP (CL_Env_findQ envI)) = SOME holes /\
      (!(m:num) (cs:(CL_ConstantVal # num) list).
         oEL m (CL_BlockShape_memberCtors pp) = SOME cs ==>
         (!(j:num) (ctor:CL_ConstantVal # num).
            oEL j cs = SOME ctor ==>
            (?(crest:CL_Expr) (ks:CL_NestFieldKind list) (ts:CL_PosTree list).
               CL_nestCrest (CL_BlockShape_nestCtx pp fvsP (CL_Env_findQ envI)).names
                 (MAP CL_Level_param (CL_BlockShape_lps pp))
                 fvsP
                 holes
                 (FST ctor).type =
                 SOME crest /\
               CL_MemberCtorD (CL_fueledOps CL_CheckMode_verified FF) envI
                 (CL_BlockShape_nestCtx pp fvsP (CL_Env_findQ envI))
                 (SND ctor)
                 crest
                 ks
                 (CL_List_getD (CL_List_getD nfsR m []) j CL_instInhabitedExpr)
                 ts /\
               (?(ty:CL_Expr) (u:CL_Level).
                  CL_inferTypeCore CL_CheckMode_verified F envI FF
                    (CL_NestCtx_hiAt (CL_BlockShape_nestCtx pp fvsP (CL_Env_findQ envI)) 0)
                    crest =
                    CL_Except_ok ty /\
                  CL_ensureSortCore CL_CheckMode_verified F envI FF
                    (CL_NestCtx_hiAt (CL_BlockShape_nestCtx pp fvsP (CL_Env_findQ envI)) 0)
                    ty =
                    CL_Except_ok u) /\
               (!(u:CL_PosTree). MEM u (CL_PosTree_forest ts) ==> MEM u ns) /\
               MEM
                 (<| ctor := (FST ctor).name ; lvls := MAP CL_Level_param (CL_BlockShape_nestCtx pp fvsP (CL_Env_findQ envI)).lps ; ds := (CL_BlockShape_nestCtx pp fvsP (CL_Env_findQ envI)).params ; ty := CL_Expr_replaceFVars (CL_nestHoleImg (CL_BlockShape_nestCtx pp fvsP (CL_Env_findQ envI)) []) (CL_List_getD (CL_List_getD nfsR m []) j CL_instInhabitedExpr) |> : CL_NestCtorNf)
                 tbl)))
End

(* Lean: ConLeche.Model.ParentPtrs  Model_Inductives_TargetNodeSem.lean:257 *)
Definition CL_Model_ParentPtrs_def:
  (CL_Model_ParentPtrs : CL_PosTree list -> (num -> num) -> bool) (ns:CL_PosTree list) (par:num -> num) <=>
    (!(b:num).
       0 < b ==>
       b <= LENGTH ns ==>
       CL_PosTree_occ (CL_List_getD ns (b - 1) CL_instInhabitedPosTree) <> [] ==>
       0 < par b /\
       par b < b /\
       MEM (CL_List_getD ns (b - 1) CL_instInhabitedPosTree)
         (CL_PosTree_kids (CL_List_getD ns (par b - 1) CL_instInhabitedPosTree))) /\
    (!(b:num).
       0 < b ==>
       b <= LENGTH ns ==>
       (!(k:CL_PosTree).
          MEM k (CL_PosTree_kids (CL_List_getD ns (b - 1) CL_instInhabitedPosTree)) ==>
          (?(b':num).
             0 < b' /\ b' <= LENGTH ns /\ CL_List_getD ns (b' - 1) CL_instInhabitedPosTree = k /\ par b' = b)))
End

(* Lean: ConLeche.Model.DenoteSpine.transport  Model_Inductives_TargetNodeSem.lean:269 *)
Theorem CL_Model_DenoteSpine_transport:
  !(acval1:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (acval2:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (env1:CL_Env) (env2:CL_Env) (phi:CL_Name -> num) (d:num).
    (!(e:CL_Expr) (ea:CL_Term_Term).
       CL_Verify_denote acval1 env1 phi d e = SOME ea ==> CL_Verify_denote acval2 env2 phi d e = SOME ea) ==>
    (!(ass:CL_Expr list) (vs:CL_Term_Term list).
       CL_Verify_DenoteSpine acval1 env1 phi d ass vs ==> CL_Verify_DenoteSpine acval2 env2 phi d ass vs)
Proof
  rpt gen_tac >> strip_tac >>
  ho_match_mp_tac CL_Verify_DenoteSpine_ind >>
  metis_tac [CL_Verify_DenoteSpine_rules]
QED

(* Lean: ConLeche.Model.nodeSem_spOcc  Model_Inductives_TargetNodeSem.lean:279 *)
Theorem CL_Model_nodeSem_spOcc:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(phi:CL_Name -> num) (ctx:CL_NestCtx) (Delta0:CL_Term_Term list) (ops:CL_CheckerOps_CheckM) (t:CL_PosTree).
          CL_PosNodeOk ops env ctx t ==>
          CL_Model_NodeSemAt L env m phi ctx Delta0 t ==>
          (?(dsa:CL_Term_Term list).
             CL_Verify_DenoteSpine m env phi (CL_NestCtx_hiAt ctx (LENGTH (CL_PosTree_occ t)))
               (CL_PosTree_key t).ds
               dsa)))
Proof
  rpt (gen_tac ORELSE disch_tac)
  >> qpat_x_assum `CL_Model_NodeSemAt _ _ _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [CL_Model_NodeSemAt_def])
  >> rename1 `CL_Verify_DenoteSpine m env phi _ _ dvs`
  >> qpat_x_assum `CL_PosNodeOk _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [CL_PosNodeOk_def])
  >- (qexists_tac `dvs` >> fs [])
  >> fs []
  >> qexists_tac `MAP (\x. CL_Term_Term_liftN
       (CL_NestCtx_hiAt ctx (LENGTH (CL_PosTree_occ t)) - CL_NestCtx_hiAt ctx 0) x 0) dvs`
  >> qpat_assum `CL_SetTheory L` (fn th =>
       mp_tac (MATCH_MP CL_Model_DenoteSpine_lift th))
  >> disch_then (qspecl_then [`env`, `m`] mp_tac)
  >> simp []
  >> disch_then (qspecl_then [`phi`, `CL_NestCtx_hiAt ctx 0`,
       `CL_NestCtx_hiAt ctx (LENGTH (CL_PosTree_occ t))`] mp_tac)
  >> impl_tac >- (simp [CL_NestCtx_hiAt_def] >> decide_tac)
  >> disch_then (qspecl_then [`(CL_PosTree_key t).ds`, `dvs`] mp_tac)
  >> impl_tac >- metis_tac []
  >> simp []
QED
