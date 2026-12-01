Theory CL3_Verify_Inductives_PosDerivInv_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Name CLT3_Prelude
  CLT3_Kernel_Inductives_Positivity CLT_Kernel_Env CLT3_Kernel_Error CLT_Kernel_Expr CLT_Kernel_ExprOps
  CL_Verify_Shift_1 CLT3_Kernel_CheckerBase CLT_Verify_Shift CLT_Kernel_Level CLT_Kernel_CoreDefs
  CL3_Verify_Inductives_PosDeriv_1 CL3_Verify_Inductives_PosDeriv_2 CL3_Verify_Inductives_PosDeriv_3
  CL3_Kernel_Inductives_Positivity_1 CL3_Verify_Inductives_PosDerivFun_1 CL3_Verify_Inductives_PosDerivFun_2
  CL3_Verify_Inductives_PosDerivFun_3 CL3_Verify_Inductives_PosDerivInv_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.groupCtors_spec  Verify_Inductives_PosDerivInv.lean:201 *)
Theorem CL_groupCtors_spec:
  !(ctx:CL_NestCtx) (nPc:num) (cs:CL_Name list) (ctors:(CL_ConstantVal # num) list).
    CL_groupCtors ctx nPc cs = SOME ctors ==>
    (!(x:CL_ConstantVal # num).
       MEM x ctors ==>
       (?(c:CL_Name).
          MEM c cs /\
          (?(nP':num) (L:(CL_ConstantVal # num) list).
             CL_nestContainer ctx c = SOME (nP', L) /\ (nP' = nPc \/ L = []) /\ MEM x L))) /\
    (!(c:CL_Name).
       MEM c cs ==>
       (?(nP':num) (L:(CL_ConstantVal # num) list).
          CL_nestContainer ctx c = SOME (nP', L) /\
          (nP' = nPc \/ L = []) /\
          (!(x:CL_ConstantVal # num). MEM x L ==> MEM x ctors)))
Proof
  rpt gen_tac >> qid_spec_tac `ctors` >> qid_spec_tac `cs` >>
  Induct >> simp [CL_groupCtors_def] >> gen_tac >>
  qspec_then `CL_nestContainer ctx h`
    (strip_assume_tac o SIMP_RULE bool_ss [EXISTS_PROD]) option_nchotomy >>
  asm_simp_tac (srw_ss()) [NULL_EQ] >>
  Cases_on `CL_groupCtors ctx nPc cs` >> simp [MEM_APPEND] >>
  disch_tac >>
  rename1 `CL_groupCtors ctx nPc cs = SOME rest` >>
  qpat_x_assum `!ctors. _` (qspec_then `rest` mp_tac) >> simp [] >>
  strip_tac >> conj_tac
  >- (rpt strip_tac
      >- (rename1 `CL_nestContainer ctx h = SOME (np,L)` >>
          qexists_tac `h` >> simp [] >> qexistsl_tac [`np`,`L`] >> simp [])
      >> first_x_assum drule >> metis_tac [])
  >> rpt strip_tac
  >- (rename1 `CL_nestContainer ctx h = SOME (np,L)` >>
      qexistsl_tac [`np`,`L`] >> simp [])
  >> first_x_assum drule >> metis_tac []
QED

(* Lean: ConLeche.nestFields_deriv  Verify_Inductives_PosDerivInv.lean:241 *)
Theorem CL_nestFields_deriv:
  !(ops:CL_CheckerOps_CheckM) (env:CL_Env) (ctx:CL_NestCtx) (rec:CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> (CL_CheckError, CL_NestFieldKind # (CL_Expr # CL_NestState)) CL_Except).
    CL_RunDeriv ops env ctx rec ==>
    (!(prog:CL_NestHole list) (base:num) (err:CL_CheckError).
       CL_NestCtx_hiAt ctx (LENGTH prog) <= base ==>
       CL_ProgScoped ctx prog ==>
       (!(nF:num) (j:num) (cur:CL_Expr) (st:CL_NestState) (ks:CL_NestFieldKind list) (nds:CL_Expr list) (res:CL_Expr) (st':CL_NestState).
          CL_nestFields_CheckM rec prog base err nF j cur st = CL_Except_ok (ks, (nds, (res, st'))) ==>
          CL_Expr_WScoped (base + j) cur ==>
          CL_DerivCache ops env ctx st ==>
          CL_DerivCache ops env ctx st' /\
          (?(ts:CL_PosTree list).
             CL_PosD ops env ctx (CL_PosJ_tele prog base nF j cur ks nds res) ts /\
             CL_NodesIn ops env ctx st st' ts)))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >> strip_tac >>
  Induct >> simp [CL_nestFields_CheckM_def]
  >- (rw [] >> qexists_tac `[]` >> simp [CL_PosD_teleNil, CL_NodesIn_nil]) >>
  rpt gen_tac >> Cases_on `cur` >> simp [] >>
  simp [Once CL_Except_bind_ok, EXISTS_PROD] >>
  simp [Once CL_Except_bind_ok, EXISTS_PROD] >>
  simp [CL_Expr_WScoped_def] >> rpt (disch_then strip_assume_tac) >>
  rename1 `rec prog (base+j) 0 a st = CL_Except_ok (k, nd, st1)` >>
  rename1 `CL_Expr_WScoped (base+j) b` >>
  `CL_NestCtx_hiAt ctx (LENGTH prog) <= base + j` by decide_tac >>
  `CL_Expr_WScoped (base + (j + 1))
    (CL_Expr_instantiate1 b (CL_Expr_fvar (base+j) a) 0)` by
    (`base + (j+1) = (base+j)+1` by decide_tac >>
     asm_rewrite_tac [] >> irule CL_Expr_WScoped_instantiate1 >> simp []) >>
  fs [CL_RunDeriv_def] >>
  qpat_x_assum `!p d kb e s k1 nf s1. _` (drule_all_then strip_assume_tac) >>
  qpat_x_assum `!j cur st ks nds res st1. _` (drule_all_then strip_assume_tac) >>
  simp [] >> qexists_tac `ts ++ ts'` >>
  conj_tac
  >- (once_rewrite_tac [ADD1] >> gvs [] >> irule CL_PosD_teleCons >> simp []) >>
  irule CL_NodesIn_trans >> qexists_tac `st1` >> simp []
QED

Theorem eraseDups_loop_distinct:
  !l bs. ALL_DISTINCT bs ==> ALL_DISTINCT (CL_List_eraseDups_loop l bs)
Proof
  Induct >> rw [CL_List_eraseDups_loop_def] >> simp []
QED

(* Lean: ConLeche.posD_nodup_eraseDups  Verify_Inductives_PosDerivInv.lean:290 *)
Theorem CL_posD_nodup_eraseDups:
  !(l:'alpha list). ALL_DISTINCT (CL_List_eraseDups l)
Proof
  simp [CL_List_eraseDups_def, eraseDups_loop_distinct]
QED

(* Lean: ConLeche.nestGrowGroup_inv'  Verify_Inductives_PosDerivInv.lean:303 *)
Theorem CL_nestGrowGroup_inv':
  !(ops:CL_CheckerOps_CheckM) (env:CL_Env) (ctx:CL_NestCtx) (hi:num) (us:CL_Level list) (ds:CL_Expr list) (cs:CL_Name list) (grp:(CL_Name # CL_Expr) list) (grp':(CL_Name # CL_Expr) list).
    CL_nestGrowGroup_CheckM ctx ops env hi us ds cs grp = CL_Except_ok grp' ==>
    (?(ext:(CL_Name # CL_Expr) list).
       grp' = grp ++ ext /\
       MAP (\(x:CL_Name # CL_Expr). FST x) ext = cs /\
       (!(p:CL_Name # CL_Expr).
          MEM p ext ==>
          (?(nI:num).
             CL_nestInstType_CheckM ctx ops env hi
               (<| cname := FST p ; lvls := us ; ds := ds |> : CL_NestKey) =
               CL_Except_ok (nI, SND p))))
Proof
  rpt gen_tac >> qid_spec_tac `grp'` >> qid_spec_tac `grp` >>
  qid_spec_tac `cs` >> Induct >> simp [CL_nestGrowGroup_CheckM_def] >>
  rw [CL_Except_bind_ok, EXISTS_PROD] >>
  first_x_assum drule >> strip_tac >>
  rename1 `CL_nestInstType_CheckM _ _ _ _ _ = CL_Except_ok (nI,cty)` >>
  qexists_tac `(h,cty)::ext` >> conj_tac
  >- (qpat_x_assum `grp' = _` SUBST1_TAC >>
      once_rewrite_tac [GSYM APPEND_ASSOC] >> simp []) >>
  simp [] >> rpt strip_tac
  >- (qexists_tac `nI` >> simp []) >>
  first_x_assum drule >> simp []
QED

(* Lean: ConLeche.CtorOut  Verify_Inductives_PosDerivInv.lean:331 *)
Definition CL_CtorOut_def:
  (CL_CtorOut : CL_CheckerOps_CheckM -> CL_Env -> CL_NestCtx -> CL_NestCtorNf list -> CL_NestHole list -> num -> CL_Level list -> CL_Expr list -> CL_Name list -> CL_Expr list -> CL_ConstantVal # num -> CL_NestFieldKind list # CL_Expr -> bool)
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
    (ctor:CL_ConstantVal # num)
    (oo:CL_NestFieldKind list # CL_Expr) <=>
    ?(crest:CL_Expr) (nds:CL_Expr list) (cur:CL_Expr) (ts:CL_PosTree list).
      CL_nestCrest names us ds holes
        (CL_Expr_instantiateLevelParams (FST ctor).levelParams us (FST ctor).type) =
        SOME crest /\
      (?(ty:CL_Expr). ops.inferType env hi crest = CL_Except_ok ty) /\
      CL_PosD ops env ctx (CL_PosJ_tele prog hi (SND ctor) 0 crest (FST oo) nds cur) ts /\
      SND oo = CL_closeTelescope nds hi cur /\
      ~EXISTS
         (\(i:num).
            CL_List_getD (FST oo) i CL_NestFieldKind_ordinary <> CL_NestFieldKind_ordinary /\
            CL_structUsedLater (CL_closeTelescope nds hi cur) 0 i)
         (COUNT_LIST (SND ctor)) /\
      CL_nestResHead cur /\
      EVERY (\(x:CL_Expr). ~CL_Expr_nestOcc ctx.names ctx.nP hi x) (CL_Expr_getAppArgs cur) /\
      CL_TreeRec ops env ctx tbl ts
End

(* Lean: ConLeche.CtorOut.mono  Verify_Inductives_PosDerivInv.lean:351 *)
Theorem CL_CtorOut_mono:
  !(ops:CL_CheckerOps_CheckM) (env:CL_Env) (ctx:CL_NestCtx) (tbl:CL_NestCtorNf list) (tbl':CL_NestCtorNf list).
    (!(e:CL_NestCtorNf). MEM e tbl ==> MEM e tbl') ==>
    (!(prog:CL_NestHole list) (hi:num) (us:CL_Level list) (ds:CL_Expr list) (names:CL_Name list) (holes:CL_Expr list) (ctor:CL_ConstantVal # num) (oo:CL_NestFieldKind list # CL_Expr).
       CL_CtorOut ops env ctx tbl prog hi us ds names holes ctor oo ==>
       CL_CtorOut ops env ctx tbl' prog hi us ds names holes ctor oo)
Proof
  rw [CL_CtorOut_def] >> metis_tac [CL_TreeRec_mono]
QED
