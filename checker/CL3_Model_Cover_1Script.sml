Theory CL3_Model_Cover_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_ExprOps CLT3_Kernel_Inductives_Positivity CLT_Term_Syntax
  CL_Kernel_Name_1 CL3_Kernel_Inductives_Positivity_1 CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3
  CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4
  CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.ctorEntry  Model_Cover.lean:62 *)
Definition CL_Model_ctorEntry_def:
  (CL_Model_ctorEntry : CL_Name -> CL_ConstantInfo -> (CL_ConstantVal # (num # num)) option) (CC:CL_Name)
    (CL_ConstantInfo_ctorInfo cv nPc nF _) =
    (case CL_Expr_stripPis (nPc + nF) cv.type of
       SOME (_, (body:CL_Expr)) =>
           (case CL_Expr_getAppFn body of
              CL_Expr_const n _ => (if n = CC then SOME (cv, (nPc, nF)) else NONE)
            | _ => NONE)
     | NONE => NONE) /\
  (CL_Model_ctorEntry : CL_Name -> CL_ConstantInfo -> (CL_ConstantVal # (num # num)) option) (CC:CL_Name) _ =
    NONE
End

(* Lean: ConLeche.Model.envCtx  Model_Cover.lean:74 *)
Definition CL_Model_envCtx_def:
  (CL_Model_envCtx : CL_Env -> CL_NestCtx) (env:CL_Env) =
    (<| names := [] ; lps := [] ; nP := 0 ; nIdxs := [] ; params := [] ; sort := CL_Level_zero ; findQ := CL_Env_findQ env ; formers := [] |> : CL_NestCtx)
End

(* Lean: ConLeche.Model.nestPick  Model_Cover.lean:86 *)
Definition CL_Model_nestPick_def:
  (CL_Model_nestPick : CL_IndCaps -> (CL_ConstantVal # (num # num)) list -> (num # (CL_ConstantVal # num) list) option)
    (caps:CL_IndCaps)
    [] =
    SOME (caps.nparams, []) /\
  (CL_Model_nestPick : CL_IndCaps -> (CL_ConstantVal # (num # num)) list -> (num # (CL_ConstantVal # num) list) option)
    (caps:CL_IndCaps)
    (((fst:CL_ConstantVal), ((nPc:num), (snd:num))) :: (tail:(CL_ConstantVal # (num # num)) list)) =
    SOME (nPc, MAP (\(c:CL_ConstantVal # (num # num)). (FST c, SND (SND c))) ((fst, (nPc, snd)) :: tail))
End

(* Lean: ConLeche.Model.ctorLook  Model_Cover.lean:93 *)
Definition CL_Model_ctorLook_def:
  (CL_Model_ctorLook : (CL_Name -> CL_ConstantInfo option) -> CL_Name -> CL_Name -> (CL_ConstantVal # (num # num)) option)
    (findQ:CL_Name -> CL_ConstantInfo option)
    (CC:CL_Name)
    (n:CL_Name) =
    case findQ n of NONE => NONE | SOME v => CL_Model_ctorEntry CC v
End

(* Lean: ConLeche.Model.filterMap_ext'  Model_Cover.lean:98 *)
Theorem CL_Model_filterMap_ext':
  !(f:'alpha -> 'beta option) (g:'alpha -> 'beta option).
    (!(a:'alpha). f a = g a) ==> (!(l:'alpha list). CL_List_filterMap f l = CL_List_filterMap g l)
Proof
  simp [GSYM FUN_EQ_THM]
QED

(* Lean: ConLeche.Model.nestContainer_eq  Model_Cover.lean:102 *)
Theorem CL_Model_nestContainer_eq:
  !(ctx:CL_NestCtx) (CC:CL_Name).
    CL_nestContainer ctx CC =
      (case ctx.findQ CC of
         SOME (CL_ConstantInfo_indInfo _ caps) =>
             CL_Model_nestPick caps (CL_List_filterMap (CL_Model_ctorLook ctx.findQ CC) caps.ctors)
       | _ => NONE)
Proof
  rpt gen_tac >>
  ‘CL_nestCtorEntry CC = CL_Model_ctorEntry CC’ by
    (rw [FUN_EQ_THM] >> Cases_on ‘x’ >>
     simp [CL_nestCtorEntry_def, CL_Model_ctorEntry_def]) >>
  ‘!caps cs. (case cs of
       [] => SOME (caps.nparams, [])
     | (_, (np, _))::_ => SOME (np, MAP
          (\(c:CL_ConstantVal # (num # num)). (FST c, SND (SND c))) cs)) =
       CL_Model_nestPick caps cs’ by
    (gen_tac >> Cases >- simp [CL_Model_nestPick_def] >>
     rename1 ‘CL_Model_nestPick caps (entry::rest)’ >>
     PairCases_on ‘entry’ >> simp [CL_Model_nestPick_def]) >>
  ‘(\n. case ctx.findQ n of NONE => NONE | SOME v => CL_Model_ctorEntry CC v) =
   CL_Model_ctorLook ctx.findQ CC’ by simp [FUN_EQ_THM, CL_Model_ctorLook_def] >>
  simp [CL_nestContainer_def]
QED

(* Lean: ConLeche.Model.nestContainer_find_congr  Model_Cover.lean:123 *)
Theorem CL_Model_nestContainer_find_congr:
  !(ctx:CL_NestCtx) (ctx':CL_NestCtx).
    (!(n:CL_Name). ctx.findQ n = ctx'.findQ n) ==>
    (!(CC:CL_Name). CL_nestContainer ctx CC = CL_nestContainer ctx' CC)
Proof
  rpt gen_tac >> strip_tac >>
  ‘ctx.findQ = ctx'.findQ’ by simp [FUN_EQ_THM] >>
  simp [CL_Model_nestContainer_eq]
QED

(* Lean: ConLeche.Model.nestContainer_ctx  Model_Cover.lean:130 *)
Theorem CL_Model_nestContainer_ctx:
  !(env:CL_Env) (ctx:CL_NestCtx).
    (!(n:CL_Name). ctx.findQ n = CL_Env_findQ env n) ==>
    (!(CC:CL_Name). CL_nestContainer ctx CC = CL_nestContainer (CL_Model_envCtx env) CC)
Proof
  rpt strip_tac >> irule CL_Model_nestContainer_find_congr >>
  simp [CL_Model_envCtx_def]
QED

(* Lean: ConLeche.Model.nestContainer_congr  Model_Cover.lean:136 *)
Theorem CL_Model_nestContainer_congr:
  !(env:CL_Env) (env':CL_Env) (CC:CL_Name).
    CL_Env_findQ env' CC = CL_Env_findQ env CC ==>
    (!(n:CL_Name). CL_Model_ctorLook (CL_Env_findQ env') CC n = CL_Model_ctorLook (CL_Env_findQ env) CC n) ==>
    CL_nestContainer (CL_Model_envCtx env') CC = CL_nestContainer (CL_Model_envCtx env) CC
Proof
  rpt strip_tac >>
  ‘CL_Model_ctorLook (CL_Env_findQ env') CC =
   CL_Model_ctorLook (CL_Env_findQ env) CC’ by simp [FUN_EQ_THM] >>
  simp [CL_Model_nestContainer_eq, CL_Model_envCtx_def]
QED

(* Lean: ConLeche.Model.nestContainer_cons  Model_Cover.lean:151 *)
Theorem CL_Model_nestContainer_cons:
  !(env:CL_Env) (c0:CL_ConstantInfo) (CC:CL_Name).
    CL_Env_findQ env (CL_ConstantInfo_name c0) = NONE ==>
    IS_SOME (CL_Env_findQ env CC) ==>
    CL_Model_ctorEntry CC c0 = NONE ==>
    CL_nestContainer (CL_Model_envCtx <| consts := (c0 :: env.consts) ; tables := env.tables |>) CC =
      CL_nestContainer (CL_Model_envCtx env) CC
Proof
  rpt strip_tac >> irule CL_Model_nestContainer_congr >> conj_tac
  >- (gen_tac >> Cases_on ‘CL_ConstantInfo_name c0 = n’ >>
      gvs [CL_Model_ctorLook_def, CL_Env_findQ_def, FIND_thm]) >>
  Cases_on ‘CL_ConstantInfo_name c0 = CC’ >> gvs [CL_Env_findQ_def, FIND_thm]
QED

(* Lean: ConLeche.Model.LfpOwn  Model_Cover.lean:165 *)
Definition CL_Model_LfpOwn_def:
  CL_Model_LfpOwn (env:CL_Env) (D:'V CL_Model_LfpDatum) <=>
    (!(c:num).
       c < D.k ==>
       (?(nP':num) (L:(CL_ConstantVal # num) list).
          CL_nestContainer (CL_Model_envCtx env) (CL_Model_LfpDatum_member D c) = SOME (nP', L) /\
          LENGTH L = D.nctors c /\
          (!(j:num).
             j < LENGTH L ==>
             (?(iT:CL_Name).
                CL_Env_findQ env (D.ctorName c j) =
                  SOME (CL_ConstantInfo_ctorInfo (FST (EL j L)) nP' (SND (EL j L)) iT))))) /\
    (!(c:num).
       c < D.k ==>
       (!(nP':num).
          CL_nestContainer (CL_Model_envCtx env) (CL_Model_LfpDatum_member D c) = SOME (nP', []) ==>
          (?(cv:CL_ConstantVal) (caps:CL_IndCaps).
             CL_Env_findQ env (CL_Model_LfpDatum_member D c) = SOME (CL_ConstantInfo_indInfo cv caps) /\
             ALL_DISTINCT cv.levelParams /\
             (!(psi:CL_Name -> num). LENGTH (D.params psi) = nP') /\
             (!(mm:num).
                mm < D.k ==>
                (?(cvm:CL_ConstantVal) (capsm:CL_IndCaps).
                   CL_Env_findQ env (CL_Model_LfpDatum_member D mm) =
                     SOME (CL_ConstantInfo_indInfo cvm capsm) /\
                   cvm.levelParams = cv.levelParams))))) /\
    (!(c:num).
       c < D.k ==>
       (?(cv:CL_ConstantVal) (caps:CL_IndCaps).
          CL_Env_findQ env (CL_Model_LfpDatum_member D c) = SOME (CL_ConstantInfo_indInfo cv caps) /\
          ALL_DISTINCT cv.levelParams)) /\
    (!(c:num).
       c < D.k ==>
       (!(j:num).
          j < D.nctors c ==>
          (?(cv:CL_ConstantVal) (nPc:num) (nF:num) (iT:CL_Name).
             CL_Env_findQ env (D.ctorName c j) = SOME (CL_ConstantInfo_ctorInfo cv nPc nF iT) /\
             (?(bs:CL_Expr list) (args:CL_Expr list).
                CL_Expr_stripPis (nPc + nF) cv.type =
                  SOME
                    (bs,
                     CL_Expr_mkAppN
                       (CL_Expr_const (CL_Model_LfpDatum_member D c) (MAP CL_Level_param cv.levelParams))
                       args) /\
                (!(psi:CL_Name -> num). LENGTH args = nPc + LENGTH (D.ids c psi))))))
End

(* Lean: ConLeche.Model.LfpOwn.monoOn  Model_Cover.lean:197 *)
Theorem CL_Model_LfpOwn_monoOn:
  !(env:CL_Env) (env':CL_Env) (D:'V CL_Model_LfpDatum).
    CL_Model_LfpOwn env D ==>
    (!(c:num).
       c < D.k ==>
       CL_Env_findQ env' (CL_Model_LfpDatum_member D c) = CL_Env_findQ env (CL_Model_LfpDatum_member D c)) ==>
    (!(c:num).
       c < D.k ==>
       (!(j:num). j < D.nctors c ==> CL_Env_findQ env' (D.ctorName c j) = CL_Env_findQ env (D.ctorName c j))) ==>
    (!(c:num).
       c < D.k ==>
       CL_nestContainer (CL_Model_envCtx env') (CL_Model_LfpDatum_member D c) =
         CL_nestContainer (CL_Model_envCtx env) (CL_Model_LfpDatum_member D c)) ==>
    CL_Model_LfpOwn env' D
Proof
  rpt gen_tac >> simp [CL_Model_LfpOwn_def] >> rpt disch_tac >>
  qpat_x_assum ‘_ /\ _’ strip_assume_tac >> rpt strip_tac >>
  qpat_x_assum ‘!c. _ ==> ?np ls. CL_nestContainer (CL_Model_envCtx env) _ = SOME (np,ls) /\ _’
    (drule_then strip_assume_tac) >>
  rename1 ‘LENGTH ls = D.nctors c’ >>
  rename1 ‘_ = SOME (np,ls)’ >>
  qexistsl_tac [‘np’,‘ls’] >> simp [] >> rpt strip_tac >>
  qpat_x_assum ‘!j. _ ==> ?iT. _’ (drule_then strip_assume_tac) >>
  metis_tac []
QED

(* Lean: ConLeche.Model.LfpOwn.mono  Model_Cover.lean:221 *)
Theorem CL_Model_LfpOwn_mono:
  !(env:CL_Env) (env':CL_Env) (D:'V CL_Model_LfpDatum).
    CL_Model_LfpOwn env D ==>
    (!(n:CL_Name) (ci:CL_ConstantInfo). CL_Env_findQ env n = SOME ci ==> CL_Env_findQ env' n = SOME ci) ==>
    (!(c:num).
       c < D.k ==>
       CL_nestContainer (CL_Model_envCtx env') (CL_Model_LfpDatum_member D c) =
         CL_nestContainer (CL_Model_envCtx env) (CL_Model_LfpDatum_member D c)) ==>
    CL_Model_LfpOwn env' D
Proof
  rpt strip_tac >> irule CL_Model_LfpOwn_monoOn >>
  qexists_tac ‘env’ >> simp [] >>
  fs [CL_Model_LfpOwn_def] >> conj_tac >> rpt strip_tac
  >- (qpat_x_assum ‘!c. _ ==> ?cv caps. _’ (drule_then strip_assume_tac) >>
      metis_tac []) >>
  qpat_x_assum ‘!c. _ ==> !j. j < D.nctors c ==> _’ (qspec_then ‘c’ mp_tac) >>
  simp [] >> disch_then (qspec_then ‘j’ mp_tac) >> simp [] >>
  strip_tac >> metis_tac []
QED

(* Lean: ConLeche.Model.ctorEntry_self  Model_Cover.lean:245 *)
Theorem CL_Model_ctorEntry_self:
  !(c0:CL_ConstantInfo) (cv:CL_ConstantVal) (nPc:num) (nF:num) (bs:CL_Expr list) (body:CL_Expr) (TT:CL_Name) (iT:CL_Name) (us:CL_Level list).
    c0 = CL_ConstantInfo_ctorInfo cv nPc nF iT ==>
    CL_Expr_stripPis (nPc + nF) cv.type = SOME (bs, body) ==>
    CL_Expr_getAppFn body = CL_Expr_const TT us ==>
    CL_Model_ctorEntry TT c0 = SOME (cv, (nPc, nF))
Proof
  rw [CL_Model_ctorEntry_def]
QED

(* Lean: ConLeche.Model.ctorEntry_head  Model_Cover.lean:253 *)
Theorem CL_Model_ctorEntry_head:
  !(c0:CL_ConstantInfo) (cv:CL_ConstantVal) (nPc:num) (nF:num) (bs:CL_Expr list) (body:CL_Expr) (TT:CL_Name) (iT:CL_Name) (us:CL_Level list).
    c0 = CL_ConstantInfo_ctorInfo cv nPc nF iT ==>
    CL_Expr_stripPis (nPc + nF) cv.type = SOME (bs, body) ==>
    CL_Expr_getAppFn body = CL_Expr_const TT us ==>
    (!(CC:CL_Name). IS_SOME (CL_Model_ctorEntry CC c0) ==> CC = TT)
Proof
  rpt strip_tac >> Cases_on ‘TT = CC’ >> gvs [CL_Model_ctorEntry_def]
QED

(* Lean: ConLeche.Model.hhead_ctor  Model_Cover.lean:266 *)
Theorem CL_Model_hhead_ctor:
  !(env:CL_Env) (ex:CL_Name list) (c0:CL_ConstantInfo) (cv:CL_ConstantVal) (nPc:num) (nF:num) (bs:CL_Expr list) (body:CL_Expr) (TT:CL_Name) (iT0:CL_Name) (us:CL_Level list).
    c0 = CL_ConstantInfo_ctorInfo cv nPc nF iT0 ==>
    CL_Expr_stripPis (nPc + nF) cv.type = SOME (bs, body) ==>
    CL_Expr_getAppFn body = CL_Expr_const TT us ==>
    MEM TT ex \/
    (?(cv1:CL_ConstantVal) (caps:CL_IndCaps).
       CL_Env_findQ env TT = SOME (CL_ConstantInfo_indInfo cv1 caps) /\ caps.all = []) ==>
    (!(cv1:CL_ConstantVal) (nPc1:num) (nF1:num) (iT:CL_Name).
       c0 = CL_ConstantInfo_ctorInfo cv1 nPc1 nF1 iT ==>
       (!(CC:CL_Name).
          IS_SOME (CL_Model_ctorEntry CC c0) ==>
          MEM CC ex \/
          (?(cv2:CL_ConstantVal) (caps:CL_IndCaps).
             CL_Env_findQ env CC = SOME (CL_ConstantInfo_indInfo cv2 caps) /\ caps.all = [])))
Proof
  rpt gen_tac >> rpt disch_tac >> rpt gen_tac >> disch_tac >> gen_tac >>
  disch_tac >>
  ‘CC = TT’ by metis_tac [CL_Model_ctorEntry_head] >> gvs []
QED

(* Lean: ConLeche.Model.lfpOwn_one  Model_Cover.lean:280 *)
Theorem CL_Model_lfpOwn_one:
  !(env:CL_Env) (D:'V CL_Model_LfpDatum) (TT:CL_Name) (cv:CL_ConstantVal) (caps:CL_IndCaps) (cs:(CL_ConstantVal # (num # num)) list).
    D.k = 1 ==>
    CL_Model_LfpDatum_member D 0 = TT ==>
    CL_Env_findQ env TT = SOME (CL_ConstantInfo_indInfo cv caps) ==>
    CL_List_filterMap (CL_Model_ctorLook (CL_Env_findQ env) TT) caps.ctors = cs ==>
    (?(nP':num) (L:(CL_ConstantVal # num) list).
       CL_Model_nestPick caps cs = SOME (nP', L) /\
       LENGTH L = D.nctors 0 /\
       (!(j:num).
          j < LENGTH L ==>
          (?(iT:CL_Name).
             CL_Env_findQ env (D.ctorName 0 j) =
               SOME (CL_ConstantInfo_ctorInfo (FST (EL j L)) nP' (SND (EL j L)) iT)))) ==>
    (!(nP':num).
       CL_Model_nestPick caps cs = SOME (nP', []) ==>
       ALL_DISTINCT cv.levelParams /\ (!(psi:CL_Name -> num). LENGTH (D.params psi) = nP')) ==>
    ALL_DISTINCT cv.levelParams ==>
    (!(nP':num) (L:(CL_ConstantVal # num) list).
       CL_Model_nestPick caps cs = SOME (nP', L) ==>
       (!(j:num).
          j < LENGTH L ==>
          (?(bs:CL_Expr list) (args:CL_Expr list).
             CL_Expr_stripPis (nP' + SND (EL j L)) (FST (EL j L)).type =
               SOME
                 (bs,
                  CL_Expr_mkAppN (CL_Expr_const TT (MAP CL_Level_param (FST (EL j L)).levelParams)) args) /\
             (!(psi:CL_Name -> num). LENGTH args = nP' + LENGTH (D.ids 0 psi))))) ==>
    CL_Model_LfpOwn env D
Proof
  rpt strip_tac >>
  ‘CL_nestContainer (CL_Model_envCtx env) TT = CL_Model_nestPick caps cs’ by
    simp [CL_Model_nestContainer_eq, CL_Model_envCtx_def] >>
  ‘!c. c < D.k <=> c = 0’ by simp [] >>
  fs [CL_Model_LfpOwn_def] >> rpt strip_tac >>
  ‘j < LENGTH L’ by simp [] >>
  qpat_x_assum ‘!j. _ ==> ?iT. _’ (drule_then strip_assume_tac) >>
  qpat_x_assum ‘!np ls. CL_Model_nestPick _ _ = SOME (np,ls) ==> _’
    (qspecl_then [‘nP'’,‘L’] mp_tac) >>
  simp [] >> disch_then (qspec_then ‘j’ mp_tac) >> simp [] >> strip_tac >>
  qexistsl_tac [‘FST (EL j L)’, ‘nP'’, ‘SND (EL j L)’, ‘iT’] >>
  simp [AC ADD_ASSOC ADD_COMM] >> metis_tac []
QED

(* Lean: ConLeche.Model.lfpOwn_former0  Model_Cover.lean:323 *)
Theorem CL_Model_lfpOwn_former0:
  !(env:CL_Env) (c0:CL_ConstantInfo) (cv:CL_ConstantVal) (caps:CL_IndCaps).
    c0 = CL_ConstantInfo_indInfo cv caps ==>
    caps.ctors = [] ==>
    (!(D:'V CL_Model_LfpDatum).
       D.k = 1 ==>
       CL_Model_LfpDatum_member D 0 = CL_ConstantInfo_name c0 ==>
       D.nctors 0 = 0 ==>
       ALL_DISTINCT cv.levelParams ==>
       (!(psi:CL_Name -> num). LENGTH (D.params psi) = caps.nparams) ==>
       CL_Model_LfpOwn <| consts := (c0 :: env.consts) ; tables := env.tables |> D)
Proof
  rpt strip_tac >> gvs [] >>
  qspecl_then [‘<| consts := CL_ConstantInfo_indInfo cv caps :: env.consts;
                   tables := env.tables |>’, ‘D’,
                ‘CL_ConstantInfo_name (CL_ConstantInfo_indInfo cv caps)’,
                ‘cv’, ‘caps’, ‘[]’] irule CL_Model_lfpOwn_one >>
  simp [CL_Env_findQ_def, FIND_thm, CL_Model_nestPick_def, CLT3_PreludeTheory.CL_List_filterMap_def]
QED
