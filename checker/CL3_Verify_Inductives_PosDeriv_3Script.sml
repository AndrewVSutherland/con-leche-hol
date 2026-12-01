Theory CL3_Verify_Inductives_PosDeriv_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_CheckerBase CLT3_Kernel_ExprOps
  CLT3_Kernel_Inductives_FieldTele CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Level CLT3_Kernel_Name
  CLT_Kernel_Basis_Names CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Level
  CLT_Kernel_Name CLT_Verify_Shift CL_T3TeleS CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3Triple
  CLT3_Kernel_Error CL3_Kernel_Inductives_Positivity_1 CL3_Verify_Inductives_PosDeriv_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.PosJ  Verify_Inductives_PosDeriv.lean:212 *)
Datatype:
  CL_PosJ =
    CL_PosJ_field (CL_NestHole list) num num CL_Expr CL_NestFieldKind CL_Expr
  | CL_PosJ_tele (CL_NestHole list) num num num CL_Expr (CL_NestFieldKind list) (CL_Expr list) CL_Expr
  | CL_PosJ_ctors (CL_NestHole list) num (CL_Level list) (CL_Expr list) (CL_Name list) (CL_Expr list) ((CL_ConstantVal # num) list)
  | CL_PosJ_frame (CL_NestHole list) (CL_Level list) (CL_Expr list) ((CL_Name # CL_Expr) list)
  | CL_PosJ_seed CL_NestKey
End

(* Lean: ConLeche.PosD  Verify_Inductives_PosDeriv.lean:222 *)
Inductive CL_PosD:
[CL_PosD_const:]
  (!(prog:CL_NestHole list) (dep:num) (kb:num) (e:CL_Expr) (w:CL_Expr).
     ops.whnf env dep e = CL_Except_ok w /\
     ~CL_Expr_nestOcc ctx.names ctx.nP (CL_NestCtx_hiAt ctx (LENGTH prog)) w ==>
     CL_PosD ops env ctx
       (CL_PosJ_field prog dep kb e CL_NestFieldKind_ordinary
          (if CL_Expr_nestOcc ctx.names ctx.nP (CL_NestCtx_hiAt ctx (LENGTH prog)) e then w else e))
       [])
[CL_PosD_pi:]
  (!(prog:CL_NestHole list) (dep:num) (kb:num) (e:CL_Expr) (a:CL_Expr) (b:CL_Expr) (k:CL_NestFieldKind) (nb:CL_Expr) (ts:CL_PosTree list).
     ops.whnf env dep e = CL_Except_ok (CL_Expr_forallE a b) /\
     CL_Expr_nestOcc ctx.names ctx.nP (CL_NestCtx_hiAt ctx (LENGTH prog)) (CL_Expr_forallE a b) /\
     ~CL_Expr_nestOcc ctx.names ctx.nP (CL_NestCtx_hiAt ctx (LENGTH prog)) a /\
     CL_PosD ops env ctx
       (CL_PosJ_field prog (dep + 1) (kb + 1) (CL_Expr_instantiate1 b (CL_Expr_fvar dep a) 0) k nb)
       ts ==>
     CL_PosD ops env ctx (CL_PosJ_field prog dep kb e k (CL_Expr_forallE a (CL_Expr_abstract1 nb dep 0))) ts)
[CL_PosD_hole:]
  (!(prog:CL_NestHole list) (dep:num) (kb:num) (e:CL_Expr) (w:CL_Expr) (i:num) (ty:CL_Expr).
     ops.whnf env dep e = CL_Except_ok w /\
     CL_Expr_nestOcc ctx.names ctx.nP (CL_NestCtx_hiAt ctx (LENGTH prog)) w /\
     CL_Expr_getAppFn w = CL_Expr_fvar i ty /\
     ctx.nP <= i /\
     i < CL_NestCtx_hiAt ctx 0 /\
     LENGTH (CL_Expr_getAppArgs w) = CL_List_getD ctx.nIdxs (i - ctx.nP) 0 /\
     (!(x:CL_Expr).
        MEM x (CL_Expr_getAppArgs w) ==>
        ~CL_Expr_nestOcc ctx.names ctx.nP (CL_NestCtx_hiAt ctx (LENGTH prog)) x) ==>
     CL_PosD ops env ctx
       (CL_PosJ_field prog dep kb e
          (if kb = 0 then
             CL_NestFieldKind_recursive (i - ctx.nP)
           else
             CL_NestFieldKind_reflexive (i - ctx.nP))
          w)
       [])
[CL_PosD_frameHole:]
  (!(prog:CL_NestHole list) (dep:num) (kb:num) (e:CL_Expr) (w:CL_Expr) (i:num) (ty:CL_Expr) (h:CL_NestHole).
     ops.whnf env dep e = CL_Except_ok w /\
     CL_Expr_nestOcc ctx.names ctx.nP (CL_NestCtx_hiAt ctx (LENGTH prog)) w /\
     CL_Expr_getAppFn w = CL_Expr_fvar i ty /\
     CL_NestCtx_hiAt ctx 0 <= i /\
     i < CL_NestCtx_hiAt ctx (LENGTH prog) /\
     oEL (i - CL_NestCtx_hiAt ctx 0) (REVERSE prog) = SOME h /\
     (!(x:CL_Expr).
        MEM x (CL_Expr_getAppArgs w) ==>
        ~CL_Expr_nestOcc ctx.names ctx.nP (CL_NestCtx_hiAt ctx (LENGTH prog)) x) /\
     LENGTH (CL_Expr_getAppArgs w) = h.nIdx ==>
     CL_PosD ops env ctx (CL_PosJ_field prog dep kb e CL_NestFieldKind_inProgress w) [])
[CL_PosD_contNew:]
  (!(prog:CL_NestHole list) (dep:num) (kb:num) (e:CL_Expr) (w:CL_Expr) (n:CL_Name) (us:CL_Level list) (L:(CL_ConstantVal # num) list) (nPc:num) (nI:num) (cty:CL_Expr) (grp:(CL_Name # CL_Expr) list) (ts:CL_PosTree list).
     ops.whnf env dep e = CL_Except_ok w /\
     CL_Expr_nestOcc ctx.names ctx.nP (CL_NestCtx_hiAt ctx (LENGTH prog)) w /\
     CL_Expr_getAppFn w = CL_Expr_const n us /\
     ~MEM n ctx.names /\
     CL_nestContainer ctx n = SOME (nPc, L) /\
     LENGTH (CL_Expr_getAppArgs w) = nPc + nI /\
     n <> CL_quotName /\
     (!(x:CL_Expr).
        MEM x (DROP nPc (CL_Expr_getAppArgs w)) ==>
        ~CL_Expr_nestOcc ctx.names ctx.nP (CL_NestCtx_hiAt ctx (LENGTH prog)) x) /\
     (!(x:CL_Expr).
        MEM x (TAKE nPc (CL_Expr_getAppArgs w)) ==>
        CL_Expr_bvarB x = 0 /\ CL_Expr_fvarB x <= CL_NestCtx_hiAt ctx (LENGTH prog)) /\
     (!(x:CL_Expr).
        MEM x (TAKE nPc (CL_Expr_getAppArgs w)) ==> CL_Expr_WScoped (CL_NestCtx_hiAt ctx (LENGTH prog)) x) /\
     CL_nestInstType_CheckM ctx ops env (CL_NestCtx_hiAt ctx (LENGTH prog))
       (<| cname := n ; lvls := us ; ds := TAKE nPc (CL_Expr_getAppArgs w) |> : CL_NestKey) =
       CL_Except_ok (nI, cty) /\
     CL_List_headQ grp = SOME (n, cty) /\
     CL_ProgScoped ctx prog /\
     CL_PosD ops env ctx (CL_PosJ_frame prog us (TAKE nPc (CL_Expr_getAppArgs w)) grp) ts ==>
     CL_PosD ops env ctx (CL_PosJ_field prog dep kb e (CL_NestFieldKind_nested (kb <> 0)) w)
       [CL_PosTree_node prog prog
          (<| cname := n ; lvls := us ; ds := TAKE nPc (CL_Expr_getAppArgs w) |> : CL_NestKey)
          grp
          ts])
[CL_PosD_contHit:]
  (!(prog:CL_NestHole list) (dep:num) (kb:num) (e:CL_Expr) (w:CL_Expr) (n:CL_Name) (us:CL_Level list) (L:(CL_ConstantVal # num) list) (nPc:num) (nI:num) (cty:CL_Expr) (grp:(CL_Name # CL_Expr) list) (ts:CL_PosTree list).
     ops.whnf env dep e = CL_Except_ok w /\
     CL_Expr_nestOcc ctx.names ctx.nP (CL_NestCtx_hiAt ctx (LENGTH prog)) w /\
     CL_Expr_getAppFn w = CL_Expr_const n us /\
     ~MEM n ctx.names /\
     CL_nestContainer ctx n = SOME (nPc, L) /\
     LENGTH (CL_Expr_getAppArgs w) = nPc + nI /\
     n <> CL_quotName /\
     (!(x:CL_Expr).
        MEM x (DROP nPc (CL_Expr_getAppArgs w)) ==>
        ~CL_Expr_nestOcc ctx.names ctx.nP (CL_NestCtx_hiAt ctx (LENGTH prog)) x) /\
     (!(x:CL_Expr).
        MEM x (TAKE nPc (CL_Expr_getAppArgs w)) ==>
        CL_Expr_bvarB x = 0 /\ CL_Expr_fvarB x <= CL_NestCtx_hiAt ctx 0) /\
     (!(x:CL_Expr). MEM x (TAKE nPc (CL_Expr_getAppArgs w)) ==> CL_Expr_WScoped (CL_NestCtx_hiAt ctx 0) x) /\
     CL_nestInstType_CheckM ctx ops env (CL_NestCtx_hiAt ctx (LENGTH prog))
       (<| cname := n ; lvls := us ; ds := TAKE nPc (CL_Expr_getAppArgs w) |> : CL_NestKey) =
       CL_Except_ok (nI, cty) /\
     MEM n (MAP (\(x:CL_Name # CL_Expr). FST x) grp) /\
     CL_PosD ops env ctx (CL_PosJ_frame [] us (TAKE nPc (CL_Expr_getAppArgs w)) grp) ts ==>
     CL_PosD ops env ctx (CL_PosJ_field prog dep kb e (CL_NestFieldKind_nested (kb <> 0)) w)
       [CL_PosTree_node prog []
          (<| cname := n ; lvls := us ; ds := TAKE nPc (CL_Expr_getAppArgs w) |> : CL_NestKey)
          grp
          ts])
[CL_PosD_frame:]
  (!(prog:CL_NestHole list) (us:CL_Level list) (ds:CL_Expr list) (grp:(CL_Name # CL_Expr) list) (ctors:(CL_ConstantVal # num) list) (ts:CL_PosTree list).
     grp <> [] /\
     (~MEM (FST (CL_List_headD grp (CL_instInhabitedName, CL_instInhabitedExpr))) ctx.names /\
      FST (CL_List_headD grp (CL_instInhabitedName, CL_instInhabitedExpr)) <> CL_quotName) /\
     (?(L:(CL_ConstantVal # num) list).
        CL_nestContainer ctx (FST (CL_List_headD grp (CL_instInhabitedName, CL_instInhabitedExpr))) =
          SOME (LENGTH ds, L)) /\
     ALL_DISTINCT (MAP (\(x:CL_Name # CL_Expr). FST x) grp) /\
     (!(p:CL_Name # CL_Expr).
        MEM p grp ==>
        (?(nI:num).
           CL_nestInstType_CheckM ctx ops env (CL_NestCtx_hiAt ctx (LENGTH prog))
             (<| cname := FST p ; lvls := us ; ds := ds |> : CL_NestKey) =
             CL_Except_ok (nI, SND p))) /\
     (!(p:CL_Name # CL_Expr).
        MEM p (TL grp) ==>
        MEM (FST p)
          (CL_nestBlockOf ctx (FST (CL_List_headD grp (CL_instInhabitedName, CL_instInhabitedExpr))))) /\
     MAP (\(x:CL_Name # CL_Expr). FST x) grp =
       FST (CL_List_headD grp (CL_instInhabitedName, CL_instInhabitedExpr)) ::
         CL_nestFrameMates ctx (FST (CL_List_headD grp (CL_instInhabitedName, CL_instInhabitedExpr))) /\
     CL_groupCtors ctx (LENGTH ds) (MAP (\(x:CL_Name # CL_Expr). FST x) grp) = SOME ctors /\
     (!(p:CL_Name # CL_Expr).
        MEM p grp ==>
        CL_familyKeyCheck_CheckM ops env ctx.findQ (CL_NestCtx_hiAt ctx (LENGTH prog)) (FST p) us ds =
          CL_Except_ok ()) /\
     CL_PosD ops env ctx
       (CL_PosJ_ctors (REVERSE (CL_grpNews us ds (CL_NestCtx_hiAt ctx (LENGTH prog)) grp) ++ prog)
          (CL_NestCtx_hiAt ctx (LENGTH prog) + LENGTH grp)
          us
          ds
          (MAP (\(x:CL_Name # CL_Expr). FST x) grp)
          (CL_grpHoles (CL_NestCtx_hiAt ctx (LENGTH prog)) grp)
          ctors)
       ts ==>
     CL_PosD ops env ctx (CL_PosJ_frame prog us ds grp) ts)
[CL_PosD_ctorsNil:]
  (!(prog:CL_NestHole list) (hi:num) (us:CL_Level list) (ds:CL_Expr list) (names:CL_Name list) (holes:CL_Expr list).
     CL_PosD ops env ctx (CL_PosJ_ctors prog hi us ds names holes []) [])
[CL_PosD_ctorsCons:]
  (!(prog:CL_NestHole list) (hi:num) (us:CL_Level list) (ds:CL_Expr list) (names:CL_Name list) (holes:CL_Expr list) (cv:CL_ConstantVal) (nF:num) (cs:(CL_ConstantVal # num) list) (crest:CL_Expr) (ty:CL_Expr) (sv:CL_Level) (ks:CL_NestFieldKind list) (nds:CL_Expr list) (cur:CL_Expr) (ts:CL_PosTree list) (ts':CL_PosTree list).
     CL_Name_nodup cv.levelParams /\
     CL_nestCrest names us ds holes (CL_Expr_instantiateLevelParams cv.levelParams us cv.type) = SOME crest /\
     ops.inferType env hi crest = CL_Except_ok ty /\
     ops.ensureSort env hi ty = CL_Except_ok sv /\
     CL_PosD ops env ctx (CL_PosJ_tele prog hi nF 0 crest ks nds cur) ts /\
     ~EXISTS
        (\(i:num).
           CL_List_getD ks i CL_NestFieldKind_ordinary <> CL_NestFieldKind_ordinary /\
           CL_structUsedLater (CL_closeTelescope nds hi cur) 0 i)
        (COUNT_LIST nF) /\
     CL_nestResHead cur /\
     EVERY (\(x:CL_Expr). ~CL_Expr_nestOcc ctx.names ctx.nP hi x) (CL_Expr_getAppArgs cur) /\
     CL_PosD ops env ctx (CL_PosJ_ctors prog hi us ds names holes cs) ts' ==>
     CL_PosD ops env ctx (CL_PosJ_ctors prog hi us ds names holes ((cv, nF) :: cs)) (ts ++ ts'))
[CL_PosD_teleNil:]
  (!(prog:CL_NestHole list) (base:num) (j:num) (cur:CL_Expr).
     CL_PosD ops env ctx (CL_PosJ_tele prog base 0 j cur [] [] cur) [])
[CL_PosD_teleCons:]
  (!(prog:CL_NestHole list) (base:num) (nF:num) (j:num) (a:CL_Expr) (b:CL_Expr) (k:CL_NestFieldKind) (nd:CL_Expr) (ks:CL_NestFieldKind list) (nds:CL_Expr list) (res:CL_Expr) (ts:CL_PosTree list) (ts':CL_PosTree list).
     CL_PosD ops env ctx (CL_PosJ_field prog (base + j) 0 a k nd) ts /\
     CL_PosD ops env ctx
       (CL_PosJ_tele prog base nF (j + 1) (CL_Expr_instantiate1 b (CL_Expr_fvar (base + j) a) 0) ks nds res)
       ts' ==>
     CL_PosD ops env ctx (CL_PosJ_tele prog base (nF + 1) j (CL_Expr_forallE a b) (k :: ks) (nd :: nds) res)
       (ts ++ ts'))
[CL_PosD_seed:]
  (!(n:CL_Name) (us:CL_Level list) (ds:CL_Expr list) (L:(CL_ConstantVal # num) list) (grp:(CL_Name # CL_Expr) list) (ts:CL_PosTree list).
     ~MEM n ctx.names /\
     n <> CL_quotName /\
     CL_nestContainer ctx n = SOME (LENGTH ds, L) /\
     (!(x:CL_Expr). MEM x ds ==> CL_Expr_bvarB x = 0 /\ CL_Expr_fvarB x <= CL_NestCtx_hiAt ctx 0) /\
     (!(x:CL_Expr). MEM x ds ==> CL_Expr_WScoped (CL_NestCtx_hiAt ctx 0) x) /\
     (!(x:CL_Expr). MEM x ds ==> CL_SeedLeaves ctx x) /\
     MEM n (MAP (\(x:CL_Name # CL_Expr). FST x) grp) /\
     CL_PosD ops env ctx (CL_PosJ_frame [] us ds grp) ts ==>
     CL_PosD ops env ctx (CL_PosJ_seed (<| cname := n ; lvls := us ; ds := ds |> : CL_NestKey))
       [CL_PosTree_node [] [] (<| cname := n ; lvls := us ; ds := ds |> : CL_NestKey) grp ts])
End

(* Lean: ConLeche.MemberCtorD  Verify_Inductives_PosDeriv.lean:368 *)
Definition CL_MemberCtorD_def:
  (CL_MemberCtorD : CL_CheckerOps_CheckM -> CL_Env -> CL_NestCtx -> num -> CL_Expr -> CL_NestFieldKind list -> CL_Expr -> CL_PosTree list -> bool)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (ctx:CL_NestCtx)
    (nF:num)
    (crest:CL_Expr)
    (ks:CL_NestFieldKind list)
    (tyN:CL_Expr)
    (ts:CL_PosTree list) <=>
    ?(nds:CL_Expr list) (cur:CL_Expr).
      CL_PosD ops env ctx (CL_PosJ_tele [] (CL_NestCtx_hiAt ctx 0) nF 0 crest ks nds cur) ts /\
      tyN = CL_closeTelescope nds (CL_NestCtx_hiAt ctx 0) cur /\
      ~EXISTS
         (\(i:num).
            CL_List_getD ks i CL_NestFieldKind_ordinary <> CL_NestFieldKind_ordinary /\
            CL_structUsedLater tyN 0 i)
         (COUNT_LIST nF) /\
      CL_nestResHead cur /\
      EVERY (\(a:CL_Expr). ~CL_Expr_nestOcc ctx.names ctx.nP (CL_NestCtx_hiAt ctx 0) a)
        (CL_Expr_getAppArgs cur)
End
