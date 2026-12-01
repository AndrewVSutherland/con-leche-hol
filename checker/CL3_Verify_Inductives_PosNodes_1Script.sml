Theory CL3_Verify_Inductives_PosNodes_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT3_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Kernel_Name CLT3_Kernel_Inductives_Positivity CLT_Kernel_Env CLT3_Kernel_Level CLT3_Kernel_Error
  CLT3_Kernel_Name CLT_Kernel_ExprOps CLT_Kernel_Basis_Names CLT_Kernel_Level CLT3_Kernel_ExprOps
  CLT3_Kernel_CheckerBase CLT_Verify_Shift CLT_Kernel_CoreDefs CL_Verify_Shift_1 CL_Kernel_ExprOps_1
  CL3_Verify_Inductives_PosDeriv_1 CL3_Verify_Inductives_PosDeriv_3 CL3_Kernel_Inductives_Positivity_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.PosTree.occ  Verify_Inductives_PosNodes.lean:50 *)
Definition CL_PosTree_occ_def:
  (CL_PosTree_occ : CL_PosTree -> CL_NestHole list) (CL_PosTree_node occ _ _ _ _) = occ
End

(* Lean: ConLeche.PosTree.anc  Verify_Inductives_PosNodes.lean:54 *)
Definition CL_PosTree_anc_def:
  (CL_PosTree_anc : CL_PosTree -> CL_NestHole list) (CL_PosTree_node _ anc _ _ _) = anc
End

(* Lean: ConLeche.PosTree.key  Verify_Inductives_PosNodes.lean:58 *)
Definition CL_PosTree_key_def:
  (CL_PosTree_key : CL_PosTree -> CL_NestKey) (CL_PosTree_node _ _ key _ _) = key
End

(* Lean: ConLeche.PosTree.grp  Verify_Inductives_PosNodes.lean:62 *)
Definition CL_PosTree_grp_def:
  (CL_PosTree_grp : CL_PosTree -> (CL_Name # CL_Expr) list) (CL_PosTree_node _ _ _ grp _) = grp
End

(* Lean: ConLeche.PosTree.kids  Verify_Inductives_PosNodes.lean:66 *)
Definition CL_PosTree_kids_def:
  (CL_PosTree_kids : CL_PosTree -> CL_PosTree list) (CL_PosTree_node _ _ _ _ kids) = kids
End

(* Lean: ConLeche.PosTree.nodes  Verify_Inductives_PosNodes.lean:71 *)
Definition CL_PosTree_nodes_def:
  (CL_PosTree_nodes : CL_PosTree -> CL_PosTree list) (CL_PosTree_node occ anc key grp kids) =
    CL_PosTree_node occ anc key grp kids :: CL_PosTree_forest kids /\
  (CL_PosTree_forest : CL_PosTree list -> CL_PosTree list) [] = [] /\
  (CL_PosTree_forest : CL_PosTree list -> CL_PosTree list) ((t:CL_PosTree) :: (ts:CL_PosTree list)) =
    CL_PosTree_nodes t ++ CL_PosTree_forest ts
End

(* Lean: ConLeche.PosTree.forest  Verify_Inductives_PosNodes.lean:74 *)
(* defined with CL_PosTree_nodes above *)

(* Lean: ConLeche.PosTree.height  Verify_Inductives_PosNodes.lean:81 *)
Definition CL_PosTree_height_def:
  (CL_PosTree_height : CL_PosTree -> num) (CL_PosTree_node _ _ _ _ kids) = CL_PosTree_forestHeight kids + 1 /\
  (CL_PosTree_forestHeight : CL_PosTree list -> num) [] = 0 /\
  (CL_PosTree_forestHeight : CL_PosTree list -> num) ((t:CL_PosTree) :: (ts:CL_PosTree list)) =
    MAX (CL_PosTree_height t) (CL_PosTree_forestHeight ts)
End

(* Lean: ConLeche.PosTree.forestHeight  Verify_Inductives_PosNodes.lean:84 *)
(* defined with CL_PosTree_height above *)

(* Lean: ConLeche.PosTree.height_le_forestHeight  Verify_Inductives_PosNodes.lean:90 *)
Theorem CL_PosTree_height_le_forestHeight:
  !(ts:CL_PosTree list) (t:CL_PosTree). MEM t ts ==> CL_PosTree_height t <= CL_PosTree_forestHeight ts
Proof
  Induct >> simp [CL_PosTree_height_def, MAX_DEF] >> rw [] >> res_tac >> decide_tac
QED

(* Lean: ConLeche.PosTree.height_kid  Verify_Inductives_PosNodes.lean:97 *)
Theorem CL_PosTree_height_kid:
  !(t:CL_PosTree) (k:CL_PosTree). MEM k (CL_PosTree_kids t) ==> CL_PosTree_height k < CL_PosTree_height t
Proof
  Cases >> rw [CL_PosTree_kids_def, CL_PosTree_height_def] >>
  drule CL_PosTree_height_le_forestHeight >> decide_tac
QED

(* Lean: ConLeche.PosTree.mem_forest_append  Verify_Inductives_PosNodes.lean:104 *)
Theorem CL_PosTree_mem_forest_append:
  !(ts:CL_PosTree list) (ts':CL_PosTree list) (t:CL_PosTree).
    MEM t (CL_PosTree_forest (ts ++ ts')) <=> MEM t (CL_PosTree_forest ts) \/ MEM t (CL_PosTree_forest ts')
Proof
  Induct >> simp [CL_PosTree_nodes_def, MEM_APPEND] >> metis_tac []
QED

(* Lean: ConLeche.PosTree.mem_nodes  Verify_Inductives_PosNodes.lean:110 *)
Theorem CL_PosTree_mem_nodes:
  !(t:CL_PosTree) (u:CL_PosTree).
    MEM u (CL_PosTree_nodes t) <=> u = t \/ MEM u (CL_PosTree_forest (CL_PosTree_kids t))
Proof
  Cases >> simp [CL_PosTree_nodes_def, CL_PosTree_kids_def]
QED

(* Lean: ConLeche.PosTree.mem_forest_cons  Verify_Inductives_PosNodes.lean:115 *)
Theorem CL_PosTree_mem_forest_cons:
  !(t:CL_PosTree) (ts:CL_PosTree list) (u:CL_PosTree).
    MEM u (CL_PosTree_forest (t :: ts)) <=> MEM u (CL_PosTree_nodes t) \/ MEM u (CL_PosTree_forest ts)
Proof
  simp [CL_PosTree_nodes_def, MEM_APPEND]
QED

(* Lean: ConLeche.PosJ.rootOcc  Verify_Inductives_PosNodes.lean:123 *)
Definition CL_PosJ_rootOcc_def:
  (CL_PosJ_rootOcc : CL_NestCtx -> CL_PosJ -> CL_NestHole list) (ctx:CL_NestCtx)
    (CL_PosJ_field prog _ _ _ _ _) =
    prog /\
  (CL_PosJ_rootOcc : CL_NestCtx -> CL_PosJ -> CL_NestHole list) (ctx:CL_NestCtx)
    (CL_PosJ_tele prog _ _ _ _ _ _ _) =
    prog /\
  (CL_PosJ_rootOcc : CL_NestCtx -> CL_PosJ -> CL_NestHole list) (ctx:CL_NestCtx)
    (CL_PosJ_ctors prog _ _ _ _ _ _) =
    prog /\
  (CL_PosJ_rootOcc : CL_NestCtx -> CL_PosJ -> CL_NestHole list) (ctx:CL_NestCtx)
    (CL_PosJ_frame prog us ds grp) =
    REVERSE (CL_grpNews us ds (CL_NestCtx_hiAt ctx (LENGTH prog)) grp) ++ prog /\
  (CL_PosJ_rootOcc : CL_NestCtx -> CL_PosJ -> CL_NestHole list) (ctx:CL_NestCtx) (CL_PosJ_seed _) = []
End

(* Lean: ConLeche.posD_top  Verify_Inductives_PosNodes.lean:131 *)
Theorem CL_posD_top:
  !(ops:CL_CheckerOps_CheckM) (env:CL_Env) (ctx:CL_NestCtx) (j:CL_PosJ) (ts:CL_PosTree list).
    CL_PosD ops env ctx j ts ==> (!(t:CL_PosTree). MEM t ts ==> CL_PosTree_occ t = CL_PosJ_rootOcc ctx j)
Proof
  ntac 3 gen_tac >> ho_match_mp_tac CL_PosD_ind >>
  simp [CL_PosJ_rootOcc_def, CL_PosTree_occ_def, MEM_APPEND] >> metis_tac []
QED

(* Lean: ConLeche.PosNodeOk  Verify_Inductives_PosNodes.lean:166 *)
Definition CL_PosNodeOk_def:
  (CL_PosNodeOk : CL_CheckerOps_CheckM -> CL_Env -> CL_NestCtx -> CL_PosTree -> bool)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (ctx:CL_NestCtx)
    (t:CL_PosTree) <=>
    CL_PosD ops env ctx
      (CL_PosJ_frame (CL_PosTree_anc t) (CL_PosTree_key t).lvls (CL_PosTree_key t).ds (CL_PosTree_grp t))
      (CL_PosTree_kids t) /\
    MEM (CL_PosTree_key t).cname (MAP (\(x:CL_Name # CL_Expr). FST x) (CL_PosTree_grp t)) /\
    (!(k:CL_PosTree).
       MEM k (CL_PosTree_kids t) ==>
       CL_PosTree_occ k =
         REVERSE
           (CL_grpNews (CL_PosTree_key t).lvls (CL_PosTree_key t).ds
              (CL_NestCtx_hiAt ctx (LENGTH (CL_PosTree_anc t)))
              (CL_PosTree_grp t)) ++
           CL_PosTree_anc t) /\
    CL_ProgScoped ctx (CL_PosTree_anc t) /\
    (!(x:CL_Expr).
       MEM x (CL_PosTree_key t).ds ==>
       CL_Expr_WScoped (CL_NestCtx_hiAt ctx (LENGTH (CL_PosTree_occ t))) x /\ CL_Expr_bvarB x = 0) /\
    (CL_PosTree_anc t = CL_PosTree_occ t /\
     FST (CL_List_headD (CL_PosTree_grp t) (CL_instInhabitedName, CL_instInhabitedExpr)) =
       (CL_PosTree_key t).cname \/
     CL_PosTree_anc t = [] /\
     (!(x:CL_Expr).
        MEM x (CL_PosTree_key t).ds ==>
        CL_Expr_fvarB x <= CL_NestCtx_hiAt ctx 0 /\ CL_Expr_WScoped (CL_NestCtx_hiAt ctx 0) x))
End

(* Lean: ConLeche.ProgScoped.nil  Verify_Inductives_PosNodes.lean:185 *)
Theorem CL_ProgScoped_nil:
  !(ctx:CL_NestCtx). CL_ProgScoped ctx []
Proof
  simp [CL_ProgScoped_def, oEL_def]
QED

Theorem posNodes_group_head[local]:
  !grp n cty. CL_List_headQ grp = SOME (n,cty) ==>
    MEM n (MAP FST grp) /\
    FST (CL_List_headD grp (CL_instInhabitedName, CL_instInhabitedExpr)) = n
Proof
  Cases >> simp [CL_List_headQ_def, CL_List_headD_def]
QED

Theorem posNodes_at_scope[local]:
  !ctx n x. CL_Expr_WScoped (CL_NestCtx_hiAt ctx 0) x ==>
    CL_Expr_WScoped (CL_NestCtx_hiAt ctx n) x
Proof
  rpt strip_tac >> irule CL_Expr_WScoped_mono >>
  qexists_tac `CL_NestCtx_hiAt ctx 0` >> simp [CL_NestCtx_hiAt_def]
QED

(* Lean: ConLeche.posD_nodes  Verify_Inductives_PosNodes.lean:188 *)
Theorem CL_posD_nodes:
  !(ops:CL_CheckerOps_CheckM) (env:CL_Env) (ctx:CL_NestCtx) (j:CL_PosJ) (ts:CL_PosTree list).
    CL_PosD ops env ctx j ts ==>
    (!(t:CL_PosTree). MEM t (CL_PosTree_forest ts) ==> CL_PosNodeOk ops env ctx t)
Proof
  ntac 3 gen_tac >> ho_match_mp_tac CL_PosD_strongind >>
  rw [CL_PosTree_mem_forest_append, CL_PosTree_nodes_def,
      CL_PosTree_occ_def, CL_PosTree_anc_def, CL_PosTree_key_def,
      CL_PosTree_kids_def, CL_PosTree_grp_def] >>
  TRY (first_assum (fn th => match_mp_tac th >> first_assum ACCEPT_TAC)) >>
  qpat_x_assum `CL_PosD _ _ _ (CL_PosJ_frame _ _ _ _) _`
    (fn th => assume_tac th >>
      assume_tac (SIMP_RULE (srw_ss ()) [CL_PosJ_rootOcc_def]
        (MATCH_MP CL_posD_top th))) >>
  TRY (qpat_x_assum `CL_List_headQ grp = SOME (n,cty)`
        (fn th => strip_assume_tac (MATCH_MP posNodes_group_head th))) >>
  gvs [CL_PosNodeOk_def, CL_PosTree_occ_def, CL_PosTree_anc_def,
       CL_PosTree_key_def, CL_PosTree_kids_def, CL_PosTree_grp_def, CL_ProgScoped_nil,
       ETA_AX] >>
  metis_tac [posNodes_at_scope]
QED

(* Lean: ConLeche.memberCtorD_nodes  Verify_Inductives_PosNodes.lean:246 *)
Theorem CL_memberCtorD_nodes:
  !(ops:CL_CheckerOps_CheckM) (env:CL_Env) (ctx:CL_NestCtx) (nF:num) (crest:CL_Expr) (ks:CL_NestFieldKind list) (tyN:CL_Expr) (ts:CL_PosTree list).
    CL_MemberCtorD ops env ctx nF crest ks tyN ts ==>
    (!(t:CL_PosTree). MEM t ts ==> CL_PosTree_occ t = []) /\
    (!(t:CL_PosTree). MEM t (CL_PosTree_forest ts) ==> CL_PosNodeOk ops env ctx t)
Proof
  rw [CL_MemberCtorD_def] >- (drule CL_posD_top >> simp [CL_PosJ_rootOcc_def]) >>
  metis_tac [CL_posD_nodes]
QED

(* Lean: ConLeche.posD_seed_leaves  Verify_Inductives_PosNodes.lean:254 *)
Theorem CL_posD_seed_leaves:
  !(ops:CL_CheckerOps_CheckM) (env:CL_Env) (ctx:CL_NestCtx) (key:CL_NestKey) (ts:CL_PosTree list).
    CL_PosD ops env ctx (CL_PosJ_seed key) ts ==> (!(x:CL_Expr). MEM x key.ds ==> CL_SeedLeaves ctx x)
Proof
  simp [Once CL_PosD_cases] >> rw [] >> fs []
QED

(* Lean: ConLeche.seedD_nodes  Verify_Inductives_PosNodes.lean:260 *)
Theorem CL_seedD_nodes:
  !(ops:CL_CheckerOps_CheckM) (env:CL_Env) (ctx:CL_NestCtx) (key:CL_NestKey) (ts:CL_PosTree list).
    CL_PosD ops env ctx (CL_PosJ_seed key) ts ==>
    (!(t:CL_PosTree). MEM t ts ==> CL_PosTree_occ t = []) /\
    (!(t:CL_PosTree). MEM t (CL_PosTree_forest ts) ==> CL_PosNodeOk ops env ctx t)
Proof
  rw [] >- (drule_all CL_posD_top >> simp [CL_PosJ_rootOcc_def]) >>
  metis_tac [CL_posD_nodes]
QED

(* Lean: ConLeche.posD_tele_open  Verify_Inductives_PosNodes.lean:268 *)
Theorem CL_posD_tele_open:
  !(ops:CL_CheckerOps_CheckM) (env:CL_Env) (ctx:CL_NestCtx) (J:CL_PosJ) (ts:CL_PosTree list).
    CL_PosD ops env ctx J ts ==>
    (case J of
       CL_PosJ_tele prog base nF j cur ks nds res =>
           LENGTH ks = nF /\
           LENGTH nds = nF /\
           (?(xs:CL_Expr list).
              CL_openPisAtFvars nF cur (base + j) = SOME (xs, res) /\
              (!(i:num) (x:CL_Expr).
                 oEL i xs = SOME x ==>
                 (?(k:CL_NestFieldKind) (nd:CL_Expr) (ts':CL_PosTree list).
                    oEL i ks = SOME k /\
                    oEL i nds = SOME nd /\
                    CL_PosD ops env ctx (CL_PosJ_field prog (base + j + i) 0 (CL_Expr_fvarTypeD x) k nd) ts' /\
                    (!(t:CL_PosTree). MEM t ts' ==> MEM t ts))))
     | _ => T)
Proof
  ntac 3 gen_tac >> ho_match_mp_tac CL_PosD_strongind >> simp [] >> conj_tac
  >- simp [CL_openPisAtFvars_def, oEL_def] >>
  rw [] >> qexists_tac `CL_Expr_fvar (base + j) a :: xs` >> conj_tac
  >- (simp [GSYM ADD1, Once CL_openPisAtFvars_def] >>
      `SUC (base + j) = base + (j + 1)` by decide_tac >>
      ASM_REWRITE_TAC [] >> simp []) >>
  Cases >> simp [oEL_def, CL_Expr_fvarTypeD_def, MEM_APPEND]
  >- (qexists_tac `ts` >> simp [CL_Expr_fvarTypeD_def]) >>
  rpt gen_tac >> disch_tac >>
  qpat_x_assum `!i x. oEL i xs = SOME x ==> _`
    (drule_then (qx_choose_then `k0` (qx_choose_then `nd0`
      (qx_choose_then `ts0` strip_assume_tac)))) >>
  `base + (j + SUC n) = base + (n + (j + 1))` by decide_tac >>
  qexistsl_tac [`k0`, `nd0`, `ts0`] >> ASM_REWRITE_TAC [] >> simp []
QED

(* Lean: ConLeche.PosTree.Reached  Verify_Inductives_PosNodes.lean:312 *)
Inductive CL_PosTree_Reached:
[CL_PosTree_Reached_root:]
  (!(t:CL_PosTree). MEM t ts ==> CL_PosTree_Reached ts t)
[CL_PosTree_Reached_kid:]
  (!(t:CL_PosTree) (k:CL_PosTree).
     CL_PosTree_Reached ts t /\ MEM k (CL_PosTree_kids t) ==> CL_PosTree_Reached ts k)
End

(* Lean: ConLeche.PosTree.mem_forest_of_mem  Verify_Inductives_PosNodes.lean:318 *)
Theorem CL_PosTree_mem_forest_of_mem:
  !(ts:CL_PosTree list) (t:CL_PosTree). MEM t ts ==> MEM t (CL_PosTree_forest ts)
Proof
  Induct >> simp [CL_PosTree_nodes_def, CL_PosTree_mem_forest_cons, CL_PosTree_mem_nodes] >>
  metis_tac []
QED
