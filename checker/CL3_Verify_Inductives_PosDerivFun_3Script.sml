Theory CL3_Verify_Inductives_PosDerivFun_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_CheckerBase CLT3_Kernel_Inductives_Positivity
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Level CLT_Kernel_Name CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM
  CL_T3TeleS CL_T3Triple CLT3_Kernel_Error CL3_Kernel_Inductives_Positivity_1 CL3_Verify_Inductives_PosDeriv_1
  CL3_Verify_Inductives_PosDeriv_3 CL3_Verify_Inductives_PosNodes_1 CL3_Verify_Inductives_PosDerivFun_1
  CL3_Verify_Inductives_PosDerivFun_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.posD_tele_fun  Verify_Inductives_PosDerivFun.lean:149 *)
Theorem CL_posD_tele_fun:
  !(ops:CL_CheckerOps_CheckM) (env:CL_Env) (ctx:CL_NestCtx) (prog:CL_NestHole list) (base:num) (nF:num) (j:num) (cur:CL_Expr) (ks:CL_NestFieldKind list) (ks':CL_NestFieldKind list) (nds:CL_Expr list) (nds':CL_Expr list) (res:CL_Expr) (res':CL_Expr) (ts:CL_PosTree list) (ts':CL_PosTree list).
    CL_PosD ops env ctx (CL_PosJ_tele prog base nF j cur ks nds res) ts ==>
    CL_PosD ops env ctx (CL_PosJ_tele prog base nF j cur ks' nds' res') ts' ==>
    ks = ks' /\ nds = nds' /\ res = res'
Proof
  rpt strip_tac >>
  qpat_x_assum `CL_PosD ops env ctx (CL_PosJ_tele prog base nF j cur ks nds res) ts`
    (mp_tac o REWRITE_RULE [CL_PosJ_Fun_def] o MATCH_MP CL_posD_fun) >>
  disch_then (qspecl_then [`ks'`, `nds'`, `res'`, `ts'`] mp_tac) >> simp[]
QED
(* Lean: ConLeche.CtorsRec  Verify_Inductives_PosDerivFun.lean:166 *)
Definition CL_CtorsRec_def:
  (CL_CtorsRec : CL_CheckerOps_CheckM -> CL_Env -> CL_NestCtx -> CL_NestCtorNf list -> CL_NestHole list -> num -> CL_Level list -> CL_Expr list -> CL_Name list -> CL_Expr list -> (CL_ConstantVal # num) list -> bool)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (ctx:CL_NestCtx)
    (tbl:CL_NestCtorNf list)
    (prog:CL_NestHole list)
    (hi:num)
    (us:CL_Level list)
    (ds:CL_Expr list)
    (names:CL_Name list)
    (holes:CL_Expr list)
    (cs:(CL_ConstantVal # num) list) <=>
    !(x:CL_ConstantVal # num).
      MEM x cs ==>
      (!(crest:CL_Expr) (ks:CL_NestFieldKind list) (nds:CL_Expr list) (cur:CL_Expr) (ts':CL_PosTree list).
         CL_nestCrest names us ds holes (CL_Expr_instantiateLevelParams (FST x).levelParams us (FST x).type) =
           SOME crest ==>
         CL_PosD ops env ctx (CL_PosJ_tele prog hi (SND x) 0 crest ks nds cur) ts' ==>
         MEM (CL_nestCtorNf ctx prog hi us ds (FST x) nds cur) tbl)
End
(* Lean: ConLeche.FrameRec  Verify_Inductives_PosDerivFun.lean:177 *)
Definition CL_FrameRec_def:
  (CL_FrameRec : CL_CheckerOps_CheckM -> CL_Env -> CL_NestCtx -> CL_NestCtorNf list -> CL_NestHole list -> CL_Level list -> CL_Expr list -> (CL_Name # CL_Expr) list -> bool)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (ctx:CL_NestCtx)
    (tbl:CL_NestCtorNf list)
    (prog:CL_NestHole list)
    (us:CL_Level list)
    (ds:CL_Expr list)
    (grp:(CL_Name # CL_Expr) list) <=>
    !(ctors:(CL_ConstantVal # num) list).
      CL_groupCtors ctx (LENGTH ds) (MAP (\(x:CL_Name # CL_Expr). FST x) grp) = SOME ctors ==>
      CL_CtorsRec ops env ctx tbl
        (REVERSE (CL_grpNews us ds (CL_NestCtx_hiAt ctx (LENGTH prog)) grp) ++ prog)
        (CL_NestCtx_hiAt ctx (LENGTH prog) + LENGTH grp)
        us
        ds
        (MAP (\(x:CL_Name # CL_Expr). FST x) grp)
        (CL_grpHoles (CL_NestCtx_hiAt ctx (LENGTH prog)) grp)
        ctors
End
(* Lean: ConLeche.TreeRec  Verify_Inductives_PosDerivFun.lean:187 *)
Definition CL_TreeRec_def:
  (CL_TreeRec : CL_CheckerOps_CheckM -> CL_Env -> CL_NestCtx -> CL_NestCtorNf list -> CL_PosTree list -> bool)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (ctx:CL_NestCtx)
    (tbl:CL_NestCtorNf list)
    (ts:CL_PosTree list) <=>
    !(t:CL_PosTree).
      MEM t (CL_PosTree_forest ts) ==>
      CL_FrameRec ops env ctx tbl (CL_PosTree_anc t) (CL_PosTree_key t).lvls (CL_PosTree_key t).ds
        (CL_PosTree_grp t)
End
(* Lean: ConLeche.CtorsRec.mono  Verify_Inductives_PosDerivFun.lean:192 *)
Theorem CL_CtorsRec_mono:
  !(ops:CL_CheckerOps_CheckM) (env:CL_Env) (ctx:CL_NestCtx) (tbl:CL_NestCtorNf list) (tbl':CL_NestCtorNf list).
    (!(e:CL_NestCtorNf). MEM e tbl ==> MEM e tbl') ==>
    (!(prog:CL_NestHole list) (hi:num) (us:CL_Level list) (ds:CL_Expr list) (names:CL_Name list) (holes:CL_Expr list) (cs:(CL_ConstantVal # num) list).
       CL_CtorsRec ops env ctx tbl prog hi us ds names holes cs ==>
       CL_CtorsRec ops env ctx tbl' prog hi us ds names holes cs)
Proof
  rw[CL_CtorsRec_def] >> metis_tac[]
QED
(* Lean: ConLeche.FrameRec.mono  Verify_Inductives_PosDerivFun.lean:199 *)
Theorem CL_FrameRec_mono:
  !(ops:CL_CheckerOps_CheckM) (env:CL_Env) (ctx:CL_NestCtx) (tbl:CL_NestCtorNf list) (tbl':CL_NestCtorNf list).
    (!(e:CL_NestCtorNf). MEM e tbl ==> MEM e tbl') ==>
    (!(prog:CL_NestHole list) (us:CL_Level list) (ds:CL_Expr list) (grp:(CL_Name # CL_Expr) list).
       CL_FrameRec ops env ctx tbl prog us ds grp ==> CL_FrameRec ops env ctx tbl' prog us ds grp)
Proof
  rw[CL_FrameRec_def] >> metis_tac[CL_CtorsRec_mono]
QED
(* Lean: ConLeche.TreeRec.mono  Verify_Inductives_PosDerivFun.lean:204 *)
Theorem CL_TreeRec_mono:
  !(ops:CL_CheckerOps_CheckM) (env:CL_Env) (ctx:CL_NestCtx) (tbl:CL_NestCtorNf list) (tbl':CL_NestCtorNf list).
    (!(e:CL_NestCtorNf). MEM e tbl ==> MEM e tbl') ==>
    (!(ts:CL_PosTree list). CL_TreeRec ops env ctx tbl ts ==> CL_TreeRec ops env ctx tbl' ts)
Proof
  rw[CL_TreeRec_def] >> metis_tac[CL_FrameRec_mono]
QED
(* Lean: ConLeche.TreeRec.nil  Verify_Inductives_PosDerivFun.lean:208 *)
Theorem CL_TreeRec_nil:
  !(ops:CL_CheckerOps_CheckM) (env:CL_Env) (ctx:CL_NestCtx) (tbl:CL_NestCtorNf list).
    CL_TreeRec ops env ctx tbl []
Proof
  simp[CL_TreeRec_def, CL_PosTree_nodes_def]
QED

Theorem CL_PosTree_forest_append_eq[local]:
  !ts ts'. CL_PosTree_forest (ts ++ ts') =
           CL_PosTree_forest ts ++ CL_PosTree_forest ts'
Proof
  Induct >> simp[CL_PosTree_nodes_def, APPEND_ASSOC]
QED
(* Lean: ConLeche.TreeRec.append  Verify_Inductives_PosDerivFun.lean:211 *)
Theorem CL_TreeRec_append:
  !(ops:CL_CheckerOps_CheckM) (env:CL_Env) (ctx:CL_NestCtx) (tbl:CL_NestCtorNf list) (ts:CL_PosTree list) (ts':CL_PosTree list).
    CL_TreeRec ops env ctx tbl ts ==>
    CL_TreeRec ops env ctx tbl ts' ==>
    CL_TreeRec ops env ctx tbl (ts ++ ts')
Proof
  rw[CL_TreeRec_def, CL_PosTree_forest_append_eq, MEM_APPEND] >> metis_tac[]
QED
(* Lean: ConLeche.TreeRec.node  Verify_Inductives_PosDerivFun.lean:218 *)
Theorem CL_TreeRec_node:
  !(ops:CL_CheckerOps_CheckM) (env:CL_Env) (ctx:CL_NestCtx) (tbl:CL_NestCtorNf list) (occ:CL_NestHole list) (anc:CL_NestHole list) (key:CL_NestKey) (grp:(CL_Name # CL_Expr) list) (ts:CL_PosTree list).
    CL_FrameRec ops env ctx tbl anc key.lvls key.ds grp ==>
    CL_TreeRec ops env ctx tbl ts ==>
    CL_TreeRec ops env ctx tbl [CL_PosTree_node occ anc key grp ts]
Proof
  rw[CL_TreeRec_def, CL_PosTree_nodes_def, CL_PosTree_anc_def,
     CL_PosTree_key_def, CL_PosTree_grp_def] >> gvs[CL_PosTree_anc_def,
     CL_PosTree_key_def, CL_PosTree_grp_def]
QED
(* Lean: ConLeche.FrameRec.entry  Verify_Inductives_PosDerivFun.lean:228 *)
Theorem CL_FrameRec_entry:
  !(ops:CL_CheckerOps_CheckM) (env:CL_Env) (ctx:CL_NestCtx) (tbl:CL_NestCtorNf list) (prog:CL_NestHole list) (us:CL_Level list) (ds:CL_Expr list) (grp:(CL_Name # CL_Expr) list).
    CL_FrameRec ops env ctx tbl prog us ds grp ==>
    (!(ctors:(CL_ConstantVal # num) list).
       CL_groupCtors ctx (LENGTH ds) (MAP (\(x:CL_Name # CL_Expr). FST x) grp) = SOME ctors ==>
       (!(x:CL_ConstantVal # num).
          MEM x ctors ==>
          (!(crest:CL_Expr) (ks:CL_NestFieldKind list) (nds:CL_Expr list) (cur:CL_Expr) (ts':CL_PosTree list).
             CL_nestCrest (MAP (\(x1:CL_Name # CL_Expr). FST x1) grp) us ds
               (CL_grpHoles (CL_NestCtx_hiAt ctx (LENGTH prog)) grp)
               (CL_Expr_instantiateLevelParams (FST x).levelParams us (FST x).type) =
               SOME crest ==>
             CL_PosD ops env ctx
               (CL_PosJ_tele (REVERSE (CL_grpNews us ds (CL_NestCtx_hiAt ctx (LENGTH prog)) grp) ++ prog)
                  (CL_NestCtx_hiAt ctx (LENGTH prog) + LENGTH grp)
                  (SND x)
                  0
                  crest
                  ks
                  nds
                  cur)
               ts' ==>
             MEM
               (CL_nestCtorNf ctx
                  (REVERSE (CL_grpNews us ds (CL_NestCtx_hiAt ctx (LENGTH prog)) grp) ++ prog)
                  (CL_NestCtx_hiAt ctx (LENGTH prog) + LENGTH grp)
                  us
                  ds
                  (FST x)
                  nds
                  cur)
               tbl)))
Proof
  simp[CL_FrameRec_def, CL_CtorsRec_def]
QED
(* Lean: ConLeche.KeyDR  Verify_Inductives_PosDerivFun.lean:242 *)
Definition CL_KeyDR_def:
  (CL_KeyDR : CL_CheckerOps_CheckM -> CL_Env -> CL_NestCtx -> CL_NestCtorNf list -> CL_NestKey -> bool)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (ctx:CL_NestCtx)
    (tbl:CL_NestCtorNf list)
    (key:CL_NestKey) <=>
    ?(grp:(CL_Name # CL_Expr) list) (ts:CL_PosTree list).
      CL_PosD ops env ctx (CL_PosJ_frame [] key.lvls key.ds grp) ts /\
      MEM key.cname (MAP (\(x:CL_Name # CL_Expr). FST x) grp) /\
      CL_FrameRec ops env ctx tbl [] key.lvls key.ds grp /\
      CL_TreeRec ops env ctx tbl ts
End
(* Lean: ConLeche.KeyDR.mono  Verify_Inductives_PosDerivFun.lean:250 *)
Theorem CL_KeyDR_mono:
  !(ops:CL_CheckerOps_CheckM) (env:CL_Env) (ctx:CL_NestCtx) (tbl:CL_NestCtorNf list) (tbl':CL_NestCtorNf list).
    (!(e:CL_NestCtorNf). MEM e tbl ==> MEM e tbl') ==>
    (!(key:CL_NestKey). CL_KeyDR ops env ctx tbl key ==> CL_KeyDR ops env ctx tbl' key)
Proof
  rw[CL_KeyDR_def] >> metis_tac[CL_FrameRec_mono, CL_TreeRec_mono]
QED
