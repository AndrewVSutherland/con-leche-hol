Theory CL3_Model_Inductives_PosDerivNodes_1
Ancestors
  list rich_list indexedLists option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Prelude CLT_Kernel_Env
  CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_Inductives_Positivity CLT_Kernel_Level CLT_Term_Syntax
  CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_Verify_Denote CLT3_Kernel_Error
  CLT3_Kernel_Inductives_FieldTele CLT3_Kernel_Env CLT_Verify_Denote_Lemmas CLT_Verify_InferLeaves
  CL3_Kernel_Inductives_Positivity_1 CL3_Model_Inductives_RunEnv_1 CL3_Model_Inductives_RunEnv_2
  CL3_Model_Inductives_RunEnv_3 CL3_Model_Inductives_ContWalk_1 CL3_Model_Inductives_ContWalk_2
  CL3_Model_Inductives_ContWalk_3 CL3_Model_Inductives_ContWalk_4 CL3_Model_Inductives_ContWalk_5
  CL3_Model_Inductives_ContWalk_6 CL3_Model_Inductives_ContWalk_7 CL3_Model_Inductives_ContWalk_8
  CL3_Model_Inductives_ContWalk_9 CL3_Model_Inductives_ContWalk_10 CL3_Model_Inductives_ContWalk_11
  CL3_Model_Inductives_ContWalk_12 CL3_Model_Inductives_ContWalk_13 CL3_Model_Inductives_ContWalk_14
  CL3_Verify_Inductives_NestContInv_1 CL3_Verify_Inductives_NestContInv_2 CL3_Kernel_CheckerBase_1
  CL3_Verify_Inductives_PosDeriv_1 CL3_Verify_Inductives_PosDeriv_2 CL3_Verify_Inductives_PosDeriv_3
  CL3_Model_CtxOkP_1 CL3_Verify_Inductives_PosNodes_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.nestHoleTy  Model_Inductives_PosDerivNodes.lean:57 *)
Definition CL_Model_nestHoleTy_def:
  (CL_Model_nestHoleTy : CL_Env -> CL_NestCtx -> CL_NestHole -> CL_Expr) (env:CL_Env) (ctx:CL_NestCtx)
    (h:CL_NestHole) =
    case ctx.findQ h.key.cname of
      SOME (CL_ConstantInfo_indInfo cv caps) =>
          CL_Option_getD
            (CL_instPisWith h.key.ds
               (CL_Expr_instantiateLevelParams cv.levelParams h.key.lvls (CL_Model_readTelescope env cv caps)))
            (CL_Expr_sort CL_Level_zero)
    | _ => CL_Expr_sort CL_Level_zero
End

(* Lean: ConLeche.Model.stackCtx  Model_Inductives_PosDerivNodes.lean:66 *)
Definition CL_Model_stackCtx_def:
  (CL_Model_stackCtx : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> (CL_Name -> num) -> CL_NestCtx -> CL_NestHole list -> CL_Term_Term list -> CL_Term_Term list)
    (L:'V CL_SetTheory_ops)
    (env:CL_Env)
    (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (phi:CL_Name -> num)
    (ctx:CL_NestCtx)
    (prog:CL_NestHole list)
    (Delta0:CL_Term_Term list) =
    REVERSE
      (MAPi
         (\(j:num) (h:CL_NestHole).
            CL_Option_getD
              (CL_Verify_denote m env phi (CL_NestCtx_hiAt ctx 0 + j) (CL_Model_nestHoleTy env ctx h))
              CL_Term_Term_prf)
         (REVERSE prog)) ++
      Delta0
End

(* Lean: ConLeche.Model.stackCtx_length  Model_Inductives_PosDerivNodes.lean:78 *)
Theorem CL_Model_stackCtx_length:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(phi:CL_Name -> num) (ctx:CL_NestCtx) (Delta0:CL_Term_Term list) (prog:CL_NestHole list).
          LENGTH (CL_Model_stackCtx L env m phi ctx prog Delta0) = LENGTH prog + LENGTH Delta0))
Proof
  simp [CL_Model_stackCtx_def]
QED

(* Lean: ConLeche.Model.stackCtx_nil  Model_Inductives_PosDerivNodes.lean:82 *)
Theorem CL_Model_stackCtx_nil:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(phi:CL_Name -> num) (ctx:CL_NestCtx) (Delta0:CL_Term_Term list).
          CL_Model_stackCtx L env m phi ctx [] Delta0 = Delta0))
Proof
  simp [CL_Model_stackCtx_def]
QED

(* Lean: ConLeche.Model.stackCtx_drop  Model_Inductives_PosDerivNodes.lean:85 *)
Theorem CL_Model_stackCtx_drop:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(phi:CL_Name -> num) (ctx:CL_NestCtx) (Delta0:CL_Term_Term list) (prog:CL_NestHole list).
          DROP (LENGTH prog) (CL_Model_stackCtx L env m phi ctx prog Delta0) = Delta0))
Proof
  simp [CL_Model_stackCtx_def, DROP_APPEND2]
QED

(* Lean: ConLeche.Model.stackCtx_length_hi  Model_Inductives_PosDerivNodes.lean:89 *)
Theorem CL_Model_stackCtx_length_hi:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(phi:CL_Name -> num) (ctx:CL_NestCtx) (Delta0:CL_Term_Term list).
          LENGTH Delta0 = CL_NestCtx_hiAt ctx 0 ==>
          (!(prog:CL_NestHole list).
             LENGTH (CL_Model_stackCtx L env m phi ctx prog Delta0) = CL_NestCtx_hiAt ctx (LENGTH prog))))
Proof
  simp [CL_Model_stackCtx_length, CL_NestCtx_hiAt_def] >>
  rpt strip_tac >> decide_tac
QED

(* Lean: ConLeche.Model.stackCtx_frame  Model_Inductives_PosDerivNodes.lean:94 *)
Theorem CL_Model_stackCtx_frame:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(phi:CL_Name -> num) (ctx:CL_NestCtx) (Delta0:CL_Term_Term list) (FF:num) (hi:num) (us:CL_Level list) (ds:CL_Expr list) (grp:(CL_Name # CL_Expr) list).
          (!(p:CL_Name # CL_Expr).
             MEM p grp ==>
             (?(nI:num).
                CL_nestInstType_CheckM ctx (CL_fueledOps CL_CheckMode_verified FF) env hi
                  (<| cname := FST p ; lvls := us ; ds := ds |> : CL_NestKey) =
                  CL_Except_ok (nI, SND p))) ==>
          (!(prog:CL_NestHole list).
             CL_Model_stackCtx L env m phi ctx
               (REVERSE (CL_grpNews us ds (CL_NestCtx_hiAt ctx (LENGTH prog)) grp) ++ prog)
               Delta0 =
               REVERSE (CL_Model_grpTys L env m phi (CL_NestCtx_hiAt ctx (LENGTH prog)) grp) ++
                 CL_Model_stackCtx L env m phi ctx prog Delta0)))
Proof
  rpt strip_tac >>
  simp_tac bool_ss [CL_Model_stackCtx_def, REVERSE_APPEND, REVERSE_REVERSE,
             MAPi_APPEND, APPEND_ASSOC, APPEND_11, REVERSE_11] >>
  irule LIST_EQ >>
  simp [CL_Model_grpTys_def, CL_grpNews_def, combinTheory.o_DEF] >>
  rpt strip_tac >>
  rename1 `i < LENGTH grp` >>
  `MEM (EL i grp) grp` by simp [EL_MEM] >>
  first_x_assum (drule_then strip_assume_tac) >>
  drule CL_nestInstType_inv >> strip_tac >>
  drule CL_Model_readTelescope_eq >> strip_tac >>
  fs [CL_NestInstFacts_def] >>
  `i + (LENGTH prog + CL_NestCtx_hiAt ctx 0) =
   i + CL_NestCtx_hiAt ctx (LENGTH prog)` by (simp_tac bool_ss [CL_NestCtx_hiAt_def] >> decide_tac) >>
  simp [CL_Model_nestHoleTy_def, CL_Option_getD_def, EL_MAP]
QED

(* Lean: ConLeche.Model.NodeSemAt  Model_Inductives_PosDerivNodes.lean:124 *)
Definition CL_Model_NodeSemAt_def:
  (CL_Model_NodeSemAt : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> (CL_Name -> num) -> CL_NestCtx -> CL_Term_Term list -> CL_PosTree -> bool)
    (L:'V CL_SetTheory_ops)
    (env:CL_Env)
    (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (phi:CL_Name -> num)
    (ctx:CL_NestCtx)
    (Delta0:CL_Term_Term list)
    (t:CL_PosTree) <=>
    (?(dsa:CL_Term_Term list).
       CL_Verify_DenoteSpine m env phi (CL_NestCtx_hiAt ctx (LENGTH (CL_PosTree_anc t)))
         (CL_PosTree_key t).ds
         dsa) /\
    (!(x:CL_Expr).
       MEM x (CL_PosTree_key t).ds ==>
       CL_Model_CtxOkP L env m phi (CL_NestCtx_hiAt ctx (LENGTH (CL_PosTree_anc t)))
         (CL_Model_stackCtx L env m phi ctx (CL_PosTree_anc t) Delta0)
         x) /\
    (!(x:CL_Expr). MEM x (CL_PosTree_key t).ds ==> CL_Expr_LeavesBounded x)
End

(* Lean: ConLeche.Model.NodesSem  Model_Inductives_PosDerivNodes.lean:133 *)
Definition CL_Model_NodesSem_def:
  (CL_Model_NodesSem : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> (CL_Name -> num) -> CL_NestCtx -> CL_Term_Term list -> CL_PosTree list -> bool)
    (L:'V CL_SetTheory_ops)
    (env:CL_Env)
    (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (phi:CL_Name -> num)
    (ctx:CL_NestCtx)
    (Delta0:CL_Term_Term list)
    (ts:CL_PosTree list) <=>
    !(t:CL_PosTree). MEM t (CL_PosTree_forest ts) ==> CL_Model_NodeSemAt L env m phi ctx Delta0 t
End

(* Lean: ConLeche.Model.NodesSem.nil  Model_Inductives_PosDerivNodes.lean:142 *)
Theorem CL_Model_NodesSem_nil:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(phi:CL_Name -> num) (ctx:CL_NestCtx) (Delta0:CL_Term_Term list).
          CL_Model_NodesSem L env m phi ctx Delta0 []))
Proof
  simp [CL_Model_NodesSem_def, CL_PosTree_nodes_def]
QED

(* Lean: ConLeche.Model.NodesSem.append  Model_Inductives_PosDerivNodes.lean:144 *)
Theorem CL_Model_NodesSem_append:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(phi:CL_Name -> num) (ctx:CL_NestCtx) (Delta0:CL_Term_Term list) (ts:CL_PosTree list) (ts':CL_PosTree list).
          CL_Model_NodesSem L env m phi ctx Delta0 ts ==>
          CL_Model_NodesSem L env m phi ctx Delta0 ts' ==>
          CL_Model_NodesSem L env m phi ctx Delta0 (ts ++ ts')))
Proof
  simp [CL_Model_NodesSem_def, CL_PosTree_mem_forest_append] >>
  metis_tac []
QED

(* Lean: ConLeche.Model.NodesSem.cons_node  Model_Inductives_PosDerivNodes.lean:150 *)
Theorem CL_Model_NodesSem_cons_node:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(phi:CL_Name -> num) (ctx:CL_NestCtx) (Delta0:CL_Term_Term list) (occ:CL_NestHole list) (anc:CL_NestHole list) (key:CL_NestKey) (grp:(CL_Name # CL_Expr) list) (kids:CL_PosTree list) (ts:CL_PosTree list).
          CL_Model_NodeSemAt L env m phi ctx Delta0 (CL_PosTree_node occ anc key grp kids) ==>
          CL_Model_NodesSem L env m phi ctx Delta0 kids ==>
          CL_Model_NodesSem L env m phi ctx Delta0 ts ==>
          CL_Model_NodesSem L env m phi ctx Delta0 (CL_PosTree_node occ anc key grp kids :: ts)))
Proof
  simp [CL_Model_NodesSem_def, CL_PosTree_mem_forest_cons,
        CL_PosTree_mem_nodes, CL_PosTree_kids_def] >>
  metis_tac []
QED
