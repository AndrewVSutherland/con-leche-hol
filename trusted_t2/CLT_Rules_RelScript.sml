Theory CLT_Rules_Rel
Ancestors list option arithmetic words integer finite_map gcd string CLT_Prelude CLT_Kernel_Basis_Names CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Name CLT_Kernel_PropRead CLT_Kernel_PropWhen
Libs intLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Rules.Grade  ConLeche/Rules/Rel.lean:87-93 *)
Datatype:
  CL_Rules_Grade =
    CL_Rules_Grade_full
  | CL_Rules_Grade_io
End

(* Lean: ConLeche.Rules.natBinOpNames  ConLeche/Rules/Rel.lean:95-100 *)
Definition CL_Rules_natBinOpNames_def:
  CL_Rules_natBinOpNames =
    [CL_natAddName; CL_natSubName; CL_natMulName; CL_natPowName; CL_natBeqName; CL_natBleName] ++
      CL_natDivModNames
End

(* Lean: ConLeche.Rules.Red  ConLeche/Rules/Rel.lean:104-322 ; ConLeche.Rules.DefEq  ConLeche/Rules/Rel.lean:324-501 ; ConLeche.Rules.DefEqExpand  ConLeche/Rules/Rel.lean:503-513 ; ConLeche.Rules.UnitLike  ConLeche/Rules/Rel.lean:515-528 ; ConLeche.Rules.UnitFields  ConLeche/Rules/Rel.lean:530-545 ; ConLeche.Rules.DefEqLams  ConLeche/Rules/Rel.lean:547-586 ; ConLeche.Rules.Infer  ConLeche/Rules/Rel.lean:588-675 ; ConLeche.Rules.FormerSort  ConLeche/Rules/Rel.lean:677-685 ; ConLeche.Rules.IotaCase  ConLeche/Rules/Rel.lean:687-705 ; ConLeche.Rules.IotaCaseS  ConLeche/Rules/Rel.lean:707-714 ; ConLeche.Rules.GuardRows  ConLeche/Rules/Rel.lean:716-724 ; ConLeche.Rules.ProjGuard  ConLeche/Rules/Rel.lean:726-752 ; ConLeche.Rules.CertsF  ConLeche/Rules/Rel.lean:754-763 ; ConLeche.Rules.DefEqList  ConLeche/Rules/Rel.lean:765-770 *)
Inductive CL_Rules_Red:
[CL_Rules_Red_refl:]
  (!d e. CL_Rules_Red env d e e)
[CL_Rules_Red_trans:]
  (!d e1 e2 e3. CL_Rules_Red env d e1 e2 /\ CL_Rules_Red env d e2 e3 ==> CL_Rules_Red env d e1 e3)
[CL_Rules_Red_appFn:]
  (!d f f' a. CL_Rules_Red env d f f' ==> CL_Rules_Red env d (CL_Expr_app f a) (CL_Expr_app f' a))
[CL_Rules_Red_projArg:]
  (!d sn i e e'.
     CL_Rules_Red env d e e' ==> CL_Rules_Red env d (CL_Expr_proj sn i e) (CL_Expr_proj sn i e'))
[CL_Rules_Red_beta:]
  (!d ty body a. CL_Rules_Red env d (CL_Expr_app (CL_Expr_lam ty body) a) (CL_Expr_instantiate1 body a 0))
[CL_Rules_Red_zeta:]
  (!d ty v body. CL_Rules_Red env d (CL_Expr_letE ty v body) (CL_Expr_instantiate1 body v 0))
[CL_Rules_Red_delta:]
  (!d e e'. CL_unfoldDefinition env e = SOME e' ==> CL_Rules_Red env d e e')
[CL_Rules_Red_natLit:]
  (!d n.
     CL_natLitStored env ==>
     CL_Rules_Red env d (CL_Expr_lit (CL_Literal_natVal n)) (CL_natLitToConstructor n))
[CL_Rules_Red_strLit:]
  (!d s.
     CL_strLitStored env ==>
     CL_Rules_Red env d (CL_Expr_lit (CL_Literal_strVal s)) (CL_strLitToConstructor s))
[CL_Rules_Red_natSucc:]
  (!d a w n.
     CL_natLitStored env /\ CL_Rules_Red env d a w /\ CL_rawNatLitQ w = SOME n ==>
     CL_Rules_Red env d (CL_Expr_app (CL_Expr_const CL_natSuccName []) a)
       (CL_Expr_lit (CL_Literal_natVal (n + 1))))
[CL_Rules_Red_natOp:]
  (!d c a wa b wb r n1 n2.
     MEM c CL_Rules_natBinOpNames /\
     CL_Rules_Red env d a wa /\
     CL_rawNatLitQ wa = SOME n1 /\
     CL_Rules_Red env d b wb /\
     CL_rawNatLitQ wb = SOME n2 /\
     CL_natOpResult c n1 n2 = SOME r ==>
     CL_Rules_Red env d (CL_Expr_app (CL_Expr_app (CL_Expr_const c []) a) b) r)
[CL_Rules_Red_proj:]
  (!d sn i e (entry:CL_ProjEntry) us (cvC:CL_ConstantVal) nP nF induct.
     CL_Env_findProjQ env sn i = SOME entry /\
     CL_Expr_getAppFn e = CL_Expr_const entry.ctor us /\
     i < entry.numFields /\
     LENGTH (CL_Expr_getAppArgs e) = entry.numParams + entry.numFields /\
     LENGTH us = LENGTH entry.levelParams /\
     CL_Env_findQ env entry.ctor = SOME (CL_ConstantInfo_ctorInfo cvC nP nF induct) /\
     IS_SOME
       (CL_Expr_peelPis (LENGTH (CL_Expr_getAppArgs e))
          (CL_Expr_instantiateLevelParams cvC.levelParams us cvC.type)) ==>
     CL_Rules_Red env d (CL_Expr_proj sn i e)
       (CL_List_getD (CL_Expr_getAppArgs e) (entry.numParams + i) (CL_Expr_bvar 0)))
[CL_Rules_Red_iota:]
  (!d e c us (cv:CL_ConstantVal) mI rP isK (rules:CL_RecRule list) major cj usj (cvj:CL_ConstantVal) cnP cnF induct (rl:CL_RecRule) residual c3.
     CL_Expr_getAppFn e = CL_Expr_const c us /\
     CL_Env_findQ env c = SOME (CL_ConstantInfo_recInfo cv mI rP isK rules) /\
     LENGTH (CL_Expr_getAppArgs e) = mI + 1 /\
     LENGTH us = LENGTH cv.levelParams /\
     CL_Rules_Red env d (CL_List_getD (CL_Expr_getAppArgs e) mI (CL_Expr_bvar 0)) major /\
     CL_Expr_getAppFn major = CL_Expr_const cj usj /\
     CL_Env_findQ env cj = SOME (CL_ConstantInfo_ctorInfo cvj cnP cnF induct) /\
     FIND (\(r':CL_RecRule). r'.ctor = cj) rules = SOME rl /\
     LENGTH (CL_Expr_getAppArgs major) = cnP + rl.nfields /\
     CL_Rules_IotaCaseS env isK induct
       (FST (CL_recFireComparands rl cnP cv.levelParams us cvj.levelParams (CL_Expr_getAppArgs e) rP))
       c3 /\
     (c3 ==>
      CL_Level_isEquivList usj
        (FST (CL_recFireComparands rl cnP cv.levelParams us cvj.levelParams (CL_Expr_getAppArgs e) rP)) =
        SOME T) /\
     (c3 ==>
      CL_Rules_DefEqList env d (TAKE cnP (CL_Expr_getAppArgs major))
        (SND (CL_recFireComparands rl cnP cv.levelParams us cvj.levelParams (CL_Expr_getAppArgs e) rP))) /\
     IS_SOME
       (CL_Expr_peelPis (LENGTH (CL_Expr_getAppArgs e))
          (CL_Expr_instantiateLevelParams cv.levelParams us cv.type)) /\
     (c3 ==>
      CL_Rules_CertsF env d (CL_Expr_instantiateLevelParams cvj.levelParams usj cvj.type)
        (CL_Expr_getAppArgs major)) /\
     (c3 ==>
      mI <> rP ==>
      CL_piResidual (CL_Expr_instantiateLevelParams cvj.levelParams usj cvj.type) (CL_Expr_getAppArgs major) =
        SOME residual) /\
     (c3 ==>
      mI <> rP ==>
      CL_Rules_DefEqList env d (DROP cnP (CL_Expr_getAppArgs residual))
        (DROP rP (TAKE mI (CL_Expr_getAppArgs e)))) ==>
     CL_Rules_Red env d e
       (CL_RecRule_iotaReduct rl cv.levelParams us rP
          (TAKE rP (CL_Expr_getAppArgs e) ++ DROP cnP (CL_Expr_getAppArgs major))))
[CL_Rules_Red_rescueK:]
  (!d major tm tmaj fab tf tp ttp v recName (cv:CL_ConstantVal) mI rP isK (rl:CL_RecRule) (cvj:CL_ConstantVal) cnP cnF TT ust (cvT:CL_ConstantVal) caps.
     CL_Env_findQ env recName = SOME (CL_ConstantInfo_recInfo cv mI rP isK [rl]) /\
     isK /\
     CL_Env_findQ env rl.ctor = SOME (CL_ConstantInfo_ctorInfo cvj cnP cnF TT) /\
     CL_Env_findQ env TT = SOME (CL_ConstantInfo_indInfo cvT caps) /\
     CL_Rules_Infer env CL_Rules_Grade_io d major tm /\
     CL_Rules_Red env d tm tmaj /\
     CL_Expr_getAppFn tmaj = CL_Expr_const TT ust /\
     LENGTH cvj.levelParams = LENGTH ust /\
     cnP <= LENGTH (CL_Expr_getAppArgs tmaj) /\
     fab = CL_Expr_mkAppN (CL_Expr_const rl.ctor ust) (TAKE cnP (CL_Expr_getAppArgs tmaj)) /\
     CL_Expr_wscopedB d fab /\
     CL_Expr_looseBVarsBounded 0 fab /\
     EVERY (\l. MEM l (CL_Expr_fvarLeaves major)) (CL_Expr_fvarLeaves fab) /\
     CL_Rules_Infer env CL_Rules_Grade_io d fab tf /\
     CL_Rules_DefEq env d tmaj tf /\
     CL_Rules_Infer env CL_Rules_Grade_io d major tp /\
     CL_Rules_Infer env CL_Rules_Grade_io d tp ttp /\
     CL_Rules_Red env d ttp (CL_Expr_sort v) /\
     CL_Level_isEquiv v CL_Level_zero = SOME T ==>
     CL_Rules_Red env d major fab)
[CL_Rules_Red_rescueEta:]
  (!d major tm tmaj fab recName (cv:CL_ConstantVal) mI rP isK (rl:CL_RecRule) (cvj:CL_ConstantVal) cnP cnF TT ust (cvT:CL_ConstantVal) caps (tbl:CL_ProjTable).
     CL_Env_findQ env recName = SOME (CL_ConstantInfo_recInfo cv mI rP isK [rl]) /\
     CL_Env_findQ env rl.ctor = SOME (CL_ConstantInfo_ctorInfo cvj cnP cnF TT) /\
     CL_Env_findQ env TT = SOME (CL_ConstantInfo_indInfo cvT caps) /\
     CL_etaRescueTableQ (CL_Env_findTableQ env TT) rl.ctor cvj cvT caps = SOME tbl /\
     CL_Rules_Infer env CL_Rules_Grade_io d major tm /\
     CL_Rules_Red env d tm tmaj /\
     CL_Expr_getAppFn tmaj = CL_Expr_const TT ust /\
     LENGTH (CL_Expr_getAppArgs tmaj) = tbl.numParams /\
     LENGTH ust = LENGTH cvT.levelParams /\
     fab =
       CL_Expr_mkAppN (CL_Expr_const tbl.ctor ust)
         (CL_etaFabArgsE TT (CL_Expr_getAppArgs tmaj) major tbl.numFields) /\
     CL_Expr_wscopedB d fab /\
     CL_Expr_looseBVarsBounded 0 fab /\
     EVERY (\l. MEM l (CL_Expr_fvarLeaves major)) (CL_Expr_fvarLeaves fab) ==>
     CL_Rules_Red env d major fab)
[CL_Rules_Red_rescueAnd:]
  (!d major tm tmaj fab tf tp ttp v recName (cv:CL_ConstantVal) mI rP isK (rl:CL_RecRule) (cvj:CL_ConstantVal) cnP cnF ust (cvT:CL_ConstantVal) caps.
     CL_Env_findQ env recName = SOME (CL_ConstantInfo_recInfo cv mI rP isK [rl]) /\
     CL_Env_findQ env rl.ctor = SOME (CL_ConstantInfo_ctorInfo cvj cnP cnF CL_andName) /\
     CL_Env_findQ env CL_andName = SOME (CL_ConstantInfo_indInfo cvT caps) /\
     CL_Rules_Infer env CL_Rules_Grade_io d major tm /\
     CL_Rules_Red env d tm tmaj /\
     CL_Expr_getAppFn tmaj = CL_Expr_const CL_andName ust /\
     LENGTH (CL_Expr_getAppArgs tmaj) = cnP /\
     LENGTH cvj.levelParams = LENGTH ust /\
     CL_andRescueSlots env rl.ctor cnP /\
     fab =
       CL_Expr_mkAppN (CL_Expr_const rl.ctor ust)
         (CL_Expr_getAppArgs tmaj ++ [CL_Expr_proj CL_andName 0 major; CL_Expr_proj CL_andName 1 major]) /\
     CL_Expr_wscopedB d fab /\
     CL_Expr_looseBVarsBounded 0 fab /\
     EVERY (\l. MEM l (CL_Expr_fvarLeaves major)) (CL_Expr_fvarLeaves fab) /\
     CL_Rules_Infer env CL_Rules_Grade_io d fab tf /\
     CL_Rules_DefEq env d tmaj tf /\
     CL_Rules_Infer env CL_Rules_Grade_io d major tp /\
     CL_Rules_Infer env CL_Rules_Grade_io d tp ttp /\
     CL_Rules_Red env d ttp (CL_Expr_sort v) /\
     CL_Level_isEquiv v CL_Level_zero = SOME T ==>
     CL_Rules_Red env d major fab)
[CL_Rules_DefEq_refl:]
  (!d a. CL_Rules_DefEq env d a a)
[CL_Rules_DefEq_symm:]
  (!d a b. CL_Rules_DefEq env d a b ==> CL_Rules_DefEq env d b a)
[CL_Rules_DefEq_redL:]
  (!d a a' b. CL_Rules_Red env d a a' /\ CL_Rules_DefEq env d a' b ==> CL_Rules_DefEq env d a b)
[CL_Rules_DefEq_sort:]
  (!d u v. CL_Level_isEquiv u v = SOME T ==> CL_Rules_DefEq env d (CL_Expr_sort u) (CL_Expr_sort v))
[CL_Rules_DefEq_fvar:]
  (!d i ty1 ty2. CL_Rules_DefEq env d (CL_Expr_fvar i ty1) (CL_Expr_fvar i ty2))
[CL_Rules_DefEq_const:]
  (!d n us us'.
     CL_Level_isEquivList us us' = SOME T ==>
     CL_Rules_DefEq env d (CL_Expr_const n us) (CL_Expr_const n us'))
[CL_Rules_DefEq_natZero:]
  (!d. CL_Rules_DefEq env d (CL_Expr_lit (CL_Literal_natVal 0)) (CL_Expr_const CL_natZeroName []))
[CL_Rules_DefEq_natSucc:]
  (!d k x.
     CL_Rules_DefEq env d (CL_Expr_lit (CL_Literal_natVal k)) x ==>
     CL_Rules_DefEq env d (CL_Expr_lit (CL_Literal_natVal (k + 1)))
       (CL_Expr_app (CL_Expr_const CL_natSuccName []) x))
[CL_Rules_DefEq_forallE:]
  (!d ty1 body1 ty2 body2.
     CL_Rules_DefEq env d ty1 ty2 /\
     CL_Rules_DefEq env (d + 1) (CL_Expr_instantiate1 body1 (CL_Expr_fvar d ty2) 0)
       (CL_Expr_instantiate1 body2 (CL_Expr_fvar d ty2) 0) ==>
     CL_Rules_DefEq env d (CL_Expr_forallE ty1 body1) (CL_Expr_forallE ty2 body2))
[CL_Rules_DefEq_lams:]
  (!d a b. CL_Rules_DefEqLams env d a b ==> CL_Rules_DefEq env d a b)
[CL_Rules_DefEq_app:]
  (!d f1 a1 f2 a2.
     CL_Rules_DefEq env d f1 f2 /\ CL_Rules_DefEq env d a1 a2 ==>
     CL_Rules_DefEq env d (CL_Expr_app f1 a1) (CL_Expr_app f2 a2))
[CL_Rules_DefEq_proj:]
  (!d s i e1 e2.
     CL_Rules_DefEq env d e1 e2 ==> CL_Rules_DefEq env d (CL_Expr_proj s i e1) (CL_Expr_proj s i e2))
[CL_Rules_DefEq_eta:]
  (!d ty1 body1 b tb ty2 B t1.
     CL_Expr_ioNeutral b /\
     CL_Rules_Infer env CL_Rules_Grade_io d b tb /\
     CL_Rules_Red env d tb (CL_Expr_forallE ty2 B) /\
     CL_Rules_DefEq env d ty2 ty1 /\
     CL_Rules_DefEq env (d + 1) (CL_Expr_instantiate1 body1 (CL_Expr_fvar d ty1) 0)
       (CL_Expr_app b (CL_Expr_fvar d ty1)) /\
     CL_Rules_Infer env CL_Rules_Grade_full (d + 1) (CL_Expr_instantiate1 body1 (CL_Expr_fvar d ty1) 0) t1 /\
     CL_Rules_DefEq env (d + 1) t1 (CL_Expr_instantiate1 B (CL_Expr_fvar d ty1) 0) ==>
     CL_Rules_DefEq env d (CL_Expr_lam ty1 body1) b)
[CL_Rules_DefEq_proofFast:]
  (!d a b.
     CL_isProofFast (CL_Env_findQ env) (CL_Env_findTableQ env) a /\
     CL_isProofFast (CL_Env_findQ env) (CL_Env_findTableQ env) b ==>
     CL_Rules_DefEq env d a b)
[CL_Rules_DefEq_proofIrrel:]
  (!d a ta tta b tb ttb u v.
     CL_Rules_Infer env CL_Rules_Grade_io d a ta /\
     CL_Rules_Infer env CL_Rules_Grade_io d ta tta /\
     CL_Rules_Red env d tta (CL_Expr_sort u) /\
     CL_Level_isEquiv u CL_Level_zero = SOME T /\
     CL_Rules_Infer env CL_Rules_Grade_io d b tb /\
     CL_Rules_Infer env CL_Rules_Grade_io d tb ttb /\
     CL_Rules_Red env d ttb (CL_Expr_sort v) /\
     CL_Level_isEquiv v CL_Level_zero = SOME T ==>
     CL_Rules_DefEq env d a b)
[CL_Rules_DefEq_structEta:]
  (!d a b tb wtb c us (cvc:CL_ConstantVal) cnP cnF cT TT us' (cvT:CL_ConstantVal) caps (tbl:CL_ProjTable).
     CL_Rules_Infer env CL_Rules_Grade_io d b tb /\
     CL_Rules_Red env d tb wtb /\
     CL_Expr_getAppFn a = CL_Expr_const c us /\
     CL_Env_findQ env c = SOME (CL_ConstantInfo_ctorInfo cvc cnP cnF cT) /\
     LENGTH (CL_Expr_getAppArgs a) = cnP + cnF /\
     CL_Expr_getAppFn wtb = CL_Expr_const TT us' /\
     CL_Env_findQ env TT = SOME (CL_ConstantInfo_indInfo cvT caps) /\
     CL_Env_findTableQ env TT = SOME tbl /\
     caps.eta /\
     tbl.ctor = c /\
     LENGTH (CL_Expr_getAppArgs wtb) = tbl.numParams /\
     LENGTH us' = LENGTH cvT.levelParams /\
     cvc.levelParams = cvT.levelParams /\
     CL_Level_isEquivList us us' = SOME T /\
     CL_Rules_DefEqList env d (TAKE tbl.numParams (CL_Expr_getAppArgs a)) (CL_Expr_getAppArgs wtb) /\
     CL_Rules_DefEqList env d (DROP tbl.numParams (CL_Expr_getAppArgs a)) (CL_etaProjs TT b tbl.numFields) ==>
     CL_Rules_DefEq env d a b)
[CL_Rules_DefEq_unitLike:]
  (!d a ta wta b tb wtb.
     CL_Rules_Infer env CL_Rules_Grade_io d a ta /\
     CL_Rules_Red env d ta wta /\
     (CL_Expr_isForallE wta ==> CL_Expr_ioNeutral a) /\
     CL_Rules_UnitLike env d wta /\
     CL_Rules_Infer env CL_Rules_Grade_io d b tb /\
     CL_Rules_Red env d tb wtb /\
     (CL_Expr_isForallE wtb ==> CL_Expr_ioNeutral b) /\
     CL_Rules_DefEq env d wta wtb ==>
     CL_Rules_DefEq env d a b)
[CL_Rules_DefEq_etaExpand:]
  (!d a ta b tb.
     CL_Expr_ioNeutral a /\
     CL_Expr_ioNeutral b /\
     CL_Rules_Infer env CL_Rules_Grade_io d a ta /\
     CL_Rules_Infer env CL_Rules_Grade_io d b tb /\
     CL_Rules_DefEq env d tb ta /\
     CL_Rules_DefEqExpand env d a b ta ==>
     CL_Rules_DefEq env d a b)
[CL_Rules_DefEqExpand_done:]
  (!d a b TT. CL_Rules_DefEq env d a b ==> CL_Rules_DefEqExpand env d a b TT)
[CL_Rules_DefEqExpand_step:]
  (!d a b dom body.
     CL_Rules_DefEqExpand env (d + 1) (CL_Expr_app a (CL_Expr_fvar d dom))
       (CL_Expr_app b (CL_Expr_fvar d dom))
       (CL_Expr_instantiate1 body (CL_Expr_fvar d dom) 0) ==>
     CL_Rules_DefEqExpand env d a b (CL_Expr_forallE dom body))
[CL_Rules_UnitLike_pi:]
  (!d TT dom body.
     CL_Rules_Red env d TT (CL_Expr_forallE dom body) /\
     CL_Rules_UnitLike env (d + 1) (CL_Expr_instantiate1 body (CL_Expr_fvar d dom) 0) ==>
     CL_Rules_UnitLike env d TT)
[CL_Rules_UnitLike_struct:]
  (!d n TT w tele.
     CL_Rules_Red env d TT w /\ CL_unitLikeShape env w = SOME (tele, n) /\ CL_Rules_UnitFields env d tele n ==>
     CL_Rules_UnitLike env d TT)
[CL_Rules_UnitFields_nil:]
  (!d tele. CL_Rules_UnitFields env d tele 0)
[CL_Rules_UnitFields_prop:]
  (!d n dom body tt u.
     CL_Rules_Infer env CL_Rules_Grade_io d dom tt /\
     CL_Rules_Red env d tt (CL_Expr_sort u) /\
     CL_Level_isEquiv u CL_Level_zero = SOME T /\
     CL_Rules_UnitFields env (d + 1) (CL_Expr_instantiate1 body (CL_Expr_fvar d dom) 0) n ==>
     CL_Rules_UnitFields env d (CL_Expr_forallE dom body) (n + 1))
[CL_Rules_UnitFields_unit:]
  (!d n dom body.
     CL_Rules_UnitLike env d dom /\
     CL_Rules_UnitFields env (d + 1) (CL_Expr_instantiate1 body (CL_Expr_fvar d dom) 0) n ==>
     CL_Rules_UnitFields env d (CL_Expr_forallE dom body) (n + 1))
[CL_Rules_DefEqLams_refl:]
  (!d a. CL_Rules_DefEqLams env d a a)
[CL_Rules_DefEqLams_inner:]
  (!d ty1 body1 ty2 body2 t1 t2.
     CL_Rules_DefEq env d ty1 ty2 /\
     CL_Rules_DefEq env (d + 1) (CL_Expr_instantiate1 body1 (CL_Expr_fvar d ty2) 0)
       (CL_Expr_instantiate1 body2 (CL_Expr_fvar d ty2) 0) /\
     CL_Rules_Infer env CL_Rules_Grade_full (d + 1) (CL_Expr_instantiate1 body1 (CL_Expr_fvar d ty2) 0) t1 /\
     CL_Rules_Infer env CL_Rules_Grade_full (d + 1) (CL_Expr_instantiate1 body2 (CL_Expr_fvar d ty2) 0) t2 /\
     CL_Rules_DefEq env (d + 1) t1 t2 ==>
     CL_Rules_DefEqLams env d (CL_Expr_lam ty1 body1) (CL_Expr_lam ty2 body2))
[CL_Rules_DefEqLams_outer:]
  (!d ty1 body1 ty2 body2.
     CL_Rules_DefEq env d ty1 ty2 /\
     CL_Rules_DefEqLams env (d + 1) (CL_Expr_instantiate1 body1 (CL_Expr_fvar d ty2) 0)
       (CL_Expr_instantiate1 body2 (CL_Expr_fvar d ty2) 0) ==>
     CL_Rules_DefEqLams env d (CL_Expr_lam ty1 body1) (CL_Expr_lam ty2 body2))
[CL_Rules_Infer_sort:]
  (!g d u. CL_Rules_Infer env g d (CL_Expr_sort u) (CL_Expr_sort (CL_Level_succ u)))
[CL_Rules_Infer_fvar:]
  (!g d idx ty. idx < d ==> CL_Rules_Infer env g d (CL_Expr_fvar idx ty) ty)
[CL_Rules_Infer_const:]
  (!g d n us ci.
     CL_Env_findQ env n = SOME ci /\ LENGTH us = LENGTH (CL_ConstantInfo_toConstantVal ci).levelParams ==>
     CL_Rules_Infer env g d (CL_Expr_const n us)
       (CL_Expr_instantiateLevelParams (CL_ConstantInfo_toConstantVal ci).levelParams us
          (CL_ConstantInfo_toConstantVal ci).type))
[CL_Rules_Infer_natLit:]
  (!g d n.
     CL_natLitStored env ==>
     CL_Rules_Infer env g d (CL_Expr_lit (CL_Literal_natVal n)) (CL_Expr_const CL_natName []))
[CL_Rules_Infer_strLit:]
  (!g d s.
     CL_strLitStored env ==>
     CL_Rules_Infer env g d (CL_Expr_lit (CL_Literal_strVal s)) (CL_Expr_const CL_stringName []))
[CL_Rules_Infer_forallE:]
  (!g d ty body s bs u v.
     CL_Rules_Infer env g d ty s /\
     CL_Rules_Red env d s (CL_Expr_sort u) /\
     CL_Rules_Infer env g (d + 1) (CL_Expr_instantiate1 body (CL_Expr_fvar d ty) 0) bs /\
     CL_Rules_Red env (d + 1) bs (CL_Expr_sort v) ==>
     CL_Rules_Infer env g d (CL_Expr_forallE ty body) (CL_Expr_sort (CL_Level_imax u v)))
[CL_Rules_Infer_lam:]
  (!g d ty body s bt u.
     (g = CL_Rules_Grade_full ==> CL_Rules_Infer env CL_Rules_Grade_full d ty s) /\
     (g = CL_Rules_Grade_full ==> CL_Rules_Red env d s (CL_Expr_sort u)) /\
     CL_Rules_Infer env g (d + 1) (CL_Expr_instantiate1 body (CL_Expr_fvar d ty) 0) bt ==>
     CL_Rules_Infer env g d (CL_Expr_lam ty body) (CL_Expr_forallE ty (CL_Expr_abstract1 bt d 0)))
[CL_Rules_Infer_letE:]
  (!g d ty v body s tv t u.
     (g = CL_Rules_Grade_full ==> CL_Rules_Infer env CL_Rules_Grade_full d ty s) /\
     (g = CL_Rules_Grade_full ==> CL_Rules_Red env d s (CL_Expr_sort u)) /\
     (g = CL_Rules_Grade_full ==> CL_Rules_Infer env CL_Rules_Grade_full d v tv) /\
     (g = CL_Rules_Grade_full ==> CL_Rules_DefEq env d tv ty) /\
     CL_Rules_Infer env g d (CL_Expr_instantiate1 body v 0) t ==>
     CL_Rules_Infer env g d (CL_Expr_letE ty v body) t)
[CL_Rules_Infer_app:]
  (!g d f a tf ty body ta.
     CL_Rules_Infer env g d f tf /\
     CL_Rules_Red env d tf (CL_Expr_forallE ty body) /\
     (g = CL_Rules_Grade_full ==> CL_Rules_Infer env CL_Rules_Grade_full d a ta) /\
     (g = CL_Rules_Grade_full ==> CL_Rules_DefEq env d ta ty) ==>
     CL_Rules_Infer env g d (CL_Expr_app f a) (CL_Expr_instantiate1 body a 0))
[CL_Rules_Infer_proj:]
  (!g d sn i pe tpe te us (entry:CL_ProjEntry).
     CL_Rules_Infer env g d pe tpe /\
     CL_Rules_Red env d tpe te /\
     CL_Expr_getAppFn te = CL_Expr_const sn us /\
     CL_Env_findProjQ env sn i = SOME entry /\
     LENGTH (CL_Expr_getAppArgs te) = entry.numParams /\
     LENGTH us = LENGTH entry.levelParams /\
     CL_Rules_ProjGuard env entry us ==>
     CL_Rules_Infer env g d (CL_Expr_proj sn i pe) (CL_ProjEntry_typeAt entry us (CL_Expr_getAppArgs te) pe))
[CL_Rules_FormerSort_sort:]
  (!d e s. CL_Rules_Red env d e (CL_Expr_sort s) ==> CL_Rules_FormerSort env d 0 e s)
[CL_Rules_FormerSort_pi:]
  (!d n e dom b s.
     CL_Rules_Red env d e (CL_Expr_forallE dom b) /\
     CL_Rules_FormerSort env (d + 1) n (CL_Expr_instantiate1 b (CL_Expr_fvar d dom) 0) s ==>
     CL_Rules_FormerSort env d (n + 1) e s)
[CL_Rules_IotaCase_three:]
  (!isK induct us. CL_Rules_IotaCase env isK induct us T)
[CL_Rules_IotaCase_k:]
  (!induct us. CL_Rules_IotaCase env T induct us F)
[CL_Rules_IotaCase_never:]
  (!induct (cvT:CL_ConstantVal) caps us.
     CL_ctorFamily (CL_Env_findQ env) induct = SOME (cvT, caps) /\
     LENGTH cvT.levelParams = LENGTH us /\
     CL_formerNeverZero cvT us ==>
     CL_Rules_IotaCase env F induct us F)
[CL_Rules_IotaCase_walk:]
  (!induct (cvT:CL_ConstantVal) caps us s.
     CL_ctorFamily (CL_Env_findQ env) induct = SOME (cvT, caps) /\
     LENGTH cvT.levelParams = LENGTH us /\
     CL_formerResSort cvT.type = NONE /\
     CL_Rules_FormerSort env 0 (caps.nparams + caps.nIdx)
       (CL_Expr_instantiateLevelParams cvT.levelParams us cvT.type)
       s /\
     CL_PropWhen_isNever (CL_Level_zeronessOf s) ==>
     CL_Rules_IotaCase env F induct us F)
[CL_Rules_IotaCaseS_stored:]
  (!isK induct us.
     CL_iotaNoCert (CL_Env_findQ env) isK induct (LENGTH us) ==> CL_Rules_IotaCaseS env isK induct us F)
[CL_Rules_IotaCaseS_use:]
  (!isK induct us c3. CL_Rules_IotaCase env isK induct us c3 ==> CL_Rules_IotaCaseS env isK induct us c3)
[CL_Rules_GuardRows_nil:]
  (!guardSort. CL_Rules_GuardRows env guardSort [])
[CL_Rules_GuardRows_row:]
  (!guardSort d dom t u rest.
     CL_Rules_Infer env CL_Rules_Grade_io d dom t /\
     CL_Rules_Red env d t (CL_Expr_sort u) /\
     CL_Level_zeroWhereZero guardSort u /\
     CL_Rules_GuardRows env guardSort rest ==>
     CL_Rules_GuardRows env guardSort ((d, dom) :: rest))
[CL_Rules_ProjGuard_notProp:]
  (!(entry:CL_ProjEntry) us (cvT:CL_ConstantVal) caps s.
     CL_Env_findQ env entry.structName = SOME (CL_ConstantInfo_indInfo cvT caps) /\
     CL_formerResSort cvT.type = SOME s /\
     ~CL_Level_isAlwaysZero s ==>
     CL_Rules_ProjGuard env entry us)
[CL_Rules_ProjGuard_prop:]
  (!(entry:CL_ProjEntry) us (cvT:CL_ConstantVal) caps s rows.
     CL_Env_findQ env entry.structName = SOME (CL_ConstantInfo_indInfo cvT caps) /\
     CL_formerResSort cvT.type = SOME s /\
     CL_Level_isAlwaysZero s /\
     CL_projGuardRows (CL_Env_findQ env) entry us = SOME rows /\
     CL_Rules_GuardRows env CL_Level_zero rows ==>
     CL_Rules_ProjGuard env entry us)
[CL_Rules_ProjGuard_never:]
  (!(entry:CL_ProjEntry) us (cvT:CL_ConstantVal) caps s.
     CL_Env_findQ env entry.structName = SOME (CL_ConstantInfo_indInfo cvT caps) /\
     CL_formerResSort cvT.type = NONE /\
     CL_Rules_FormerSort env 0 (caps.nparams + caps.nIdx)
       (CL_Expr_instantiateLevelParams cvT.levelParams us cvT.type)
       s /\
     CL_PropWhen_isNever (CL_Level_zeronessOf s) ==>
     CL_Rules_ProjGuard env entry us)
[CL_Rules_ProjGuard_mayVanish:]
  (!(entry:CL_ProjEntry) us (cvT:CL_ConstantVal) caps s rows.
     CL_Env_findQ env entry.structName = SOME (CL_ConstantInfo_indInfo cvT caps) /\
     CL_formerResSort cvT.type = NONE /\
     CL_Rules_FormerSort env 0 (caps.nparams + caps.nIdx)
       (CL_Expr_instantiateLevelParams cvT.levelParams us cvT.type)
       s /\
     ~CL_PropWhen_isNever (CL_Level_zeronessOf s) /\
     CL_projGuardRows (CL_Env_findQ env) entry us = SOME rows /\
     CL_Rules_GuardRows env s rows ==>
     CL_Rules_ProjGuard env entry us)
[CL_Rules_CertsF_nil:]
  (!d TT. CL_Rules_CertsF env d TT [])
[CL_Rules_CertsF_cert:]
  (!d ty body arg ta rest.
     CL_Rules_Infer env CL_Rules_Grade_full d arg ta /\
     CL_Rules_DefEq env d ta ty /\
     CL_Rules_CertsF env d (CL_Expr_instantiate1 body arg 0) rest ==>
     CL_Rules_CertsF env d (CL_Expr_forallE ty body) (arg :: rest))
[CL_Rules_DefEqList_nil:]
  (!d. CL_Rules_DefEqList env d [] [])
[CL_Rules_DefEqList_cons:]
  (!d a b ass bs.
     CL_Rules_DefEq env d a b /\ CL_Rules_DefEqList env d ass bs ==>
     CL_Rules_DefEqList env d (a :: ass) (b :: bs))
End
