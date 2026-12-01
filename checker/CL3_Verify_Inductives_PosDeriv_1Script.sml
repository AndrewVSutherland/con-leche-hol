Theory CL3_Verify_Inductives_PosDeriv_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair indexedLists CLT_Prelude
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Kernel_Name CLT3_Kernel_Inductives_FieldTele CLT3_Kernel_Inductives_Positivity CLT_Kernel_Env
  CLT_Verify_Shift CLT_Kernel_ExprOps CLT3_Kernel_Error CLT3_Kernel_CheckerBase
  CL3_Kernel_Inductives_Positivity_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.grpNews  Verify_Inductives_PosDeriv.lean:77 *)
Definition CL_grpNews_def:
  (CL_grpNews : CL_Level list -> CL_Expr list -> num -> (CL_Name # CL_Expr) list -> CL_NestHole list)
    (us:CL_Level list)
    (ds:CL_Expr list)
    (hi:num)
    (grp:(CL_Name # CL_Expr) list) =
    MAP
      (\(p:CL_Name # CL_Expr).
         (<| key := (<| cname := FST p ; lvls := us ; ds := ds |> : CL_NestKey) ; base := hi ; nIdx := LENGTH (FST (CL_Expr_piBinders (SND p))) |> : CL_NestHole))
      grp
End

(* Lean: ConLeche.grpHoles  Verify_Inductives_PosDeriv.lean:82 *)
Definition CL_grpHoles_def:
  (CL_grpHoles : num -> (CL_Name # CL_Expr) list -> CL_Expr list) (hi:num) (grp:(CL_Name # CL_Expr) list) =
    MAPi (\(i:num) (x:CL_Name # CL_Expr). let (_, (ty:CL_Expr)) = x in CL_Expr_fvar (hi + i) ty) grp
End

(* Lean: ConLeche.groupCtors  Verify_Inductives_PosDeriv.lean:87 *)
Definition CL_groupCtors_def:
  (CL_groupCtors : CL_NestCtx -> num -> CL_Name list -> (CL_ConstantVal # num) list option) (ctx:CL_NestCtx)
    (nPc:num)
    [] =
    SOME [] /\
  (CL_groupCtors : CL_NestCtx -> num -> CL_Name list -> (CL_ConstantVal # num) list option) (ctx:CL_NestCtx)
    (nPc:num)
    ((c:CL_Name) :: (cs:CL_Name list)) =
    (case CL_nestContainer ctx c of
       SOME ((nP':num), (L:(CL_ConstantVal # num) list)) =>
           (if nP' = nPc \/ NULL L then
              OPTION_MAP (\(x:(CL_ConstantVal # num) list). L ++ x) (CL_groupCtors ctx nPc cs)
            else
              NONE)
     | NONE => NONE)
End

(* Lean: ConLeche.nestHoleAt_some  Verify_Inductives_PosDeriv.lean:100 *)
Theorem CL_nestHoleAt_some:
  !(ctx:CL_NestCtx) (prog:CL_NestHole list) (i:num) (h:CL_NestHole).
    CL_nestHoleAt ctx prog i = SOME h ==> ctx.nP <= i /\ i < CL_NestCtx_hiAt ctx (LENGTH prog)
Proof
  rpt gen_tac >> rw [CL_nestHoleAt_def, oEL_EQ_EL,
    CL_NestCtx_rootHoles_def, LENGTH_MAPi, CL_NestCtx_hiAt_def] >>
  decide_tac
QED

(* Lean: ConLeche.nestHoleAt_root  Verify_Inductives_PosDeriv.lean:111 *)
Theorem CL_nestHoleAt_root:
  !(ctx:CL_NestCtx) (prog:CL_NestHole list) (i:num) (h:CL_NestHole).
    CL_nestHoleAt ctx prog i = SOME h ==>
    i < CL_NestCtx_hiAt ctx 0 ==>
    h =
      (<| key := (<| cname := CL_List_getD ctx.names (i - ctx.nP) CL_Name_anonymous ; lvls := MAP CL_Level_param ctx.lps ; ds := ctx.params |> : CL_NestKey) ; base := ctx.nP ; nIdx := CL_List_getD ctx.nIdxs (i - ctx.nP) 0 |> : CL_NestHole)
Proof
  rpt strip_tac >> drule CL_nestHoleAt_some >> strip_tac >>
  fs [CL_nestHoleAt_def, CL_NestCtx_hiAt_def] >>
  ‘i - ctx.nP < LENGTH ctx.names’ by decide_tac >>
  fs [oEL_EQ_EL, CL_NestCtx_rootHoles_def, LENGTH_MAPi,
    EL_APPEND1, EL_MAPi, CL_List_getD_def, oEL_THM, CL_Option_getD_def]
QED

(* Lean: ConLeche.nestHoleAt_frame  Verify_Inductives_PosDeriv.lean:127 *)
Theorem CL_nestHoleAt_frame:
  !(ctx:CL_NestCtx) (prog:CL_NestHole list) (i:num) (h:CL_NestHole).
    CL_nestHoleAt ctx prog i = SOME h ==>
    CL_NestCtx_hiAt ctx 0 <= i ==>
    oEL (i - CL_NestCtx_hiAt ctx 0) (REVERSE prog) = SOME h
Proof
  rpt strip_tac >> drule CL_nestHoleAt_some >> strip_tac >>
  fs [CL_nestHoleAt_def, CL_NestCtx_hiAt_def] >>
  ‘LENGTH ctx.names <= i - ctx.nP’ by decide_tac >>
  ‘i - (ctx.nP + LENGTH ctx.names) = i - ctx.nP - LENGTH ctx.names’
    by decide_tac >>
  fs [oEL_EQ_EL, CL_NestCtx_rootHoles_def, LENGTH_MAPi, EL_APPEND2] >>
  decide_tac
QED

(* Lean: ConLeche.NestRootOk  Verify_Inductives_PosDeriv.lean:158 *)
Definition CL_NestRootOk_def:
  (CL_NestRootOk : CL_NestCtx -> bool) (ctx:CL_NestCtx) <=>
    LENGTH ctx.params = ctx.nP /\
    (!(x:CL_Expr). MEM x ctx.params ==> (?(i:num) (ty:CL_Expr). x = CL_Expr_fvar i ty /\ i < ctx.nP))
End

(* Lean: ConLeche.ProgScoped  Verify_Inductives_PosDeriv.lean:164 *)
Definition CL_ProgScoped_def:
  (CL_ProgScoped : CL_NestCtx -> CL_NestHole list -> bool) (ctx:CL_NestCtx) (prog:CL_NestHole list) <=>
    !(i:num) (hk:CL_NestHole).
      oEL i (REVERSE prog) = SOME hk ==>
      (!(x:CL_Expr). MEM x hk.key.ds ==> CL_Expr_WScoped (CL_NestCtx_hiAt ctx (LENGTH prog)) x)
End

(* Lean: ConLeche.SeedLeaves  Verify_Inductives_PosDeriv.lean:170 *)
Definition CL_SeedLeaves_def:
  (CL_SeedLeaves : CL_NestCtx -> CL_Expr -> bool) (ctx:CL_NestCtx) (x:CL_Expr) <=>
    !(hs:CL_Expr list).
      CL_nestHoles ctx = SOME hs ==>
      (!(l:num # CL_Expr).
         MEM l (CL_Expr_fvarLeaves x) ==>
         (?(a:CL_Expr). MEM a (ctx.params ++ hs) /\ MEM l (CL_Expr_fvarLeaves a)))
End

(* Lean: ConLeche.PosTree  Verify_Inductives_PosDeriv.lean:177 *)
Datatype:
  CL_PosTree =
    CL_PosTree_node (CL_NestHole list) (CL_NestHole list) CL_NestKey ((CL_Name # CL_Expr) list) (CL_PosTree list)
End

(* Lean: ConLeche.instInhabitedPosTree  Verify_Inductives_PosDeriv.lean:191 *)
Definition CL_instInhabitedPosTree_def:
  (CL_instInhabitedPosTree : CL_PosTree) = CL_PosTree_node [] [] CL_instInhabitedNestKey [] []
End

(* Lean: ConLeche.familyKeyChecks_ok  Verify_Inductives_PosDeriv.lean:193 *)
Theorem CL_familyKeyChecks_ok:
  !(ops:CL_CheckerOps_CheckM) (env:CL_Env) (findQ:CL_Name -> CL_ConstantInfo option) (d:num) (us:CL_Level list) (ds:CL_Expr list) (cs:CL_Name list).
    CL_familyKeyChecks_CheckM ops env findQ d us ds cs = CL_Except_ok () <=>
      (!(c:CL_Name). MEM c cs ==> CL_familyKeyCheck_CheckM ops env findQ d c us ds = CL_Except_ok ())
Proof
  rpt gen_tac >> Induct_on ‘cs’ >>
  simp [CL_familyKeyChecks_CheckM_def, CL_Except_bind_ok] >>
  metis_tac []
QED
