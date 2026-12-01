Theory CLT_Model_Env_Laws
Ancestors list option arithmetic words integer finite_map gcd string CLT_Prelude CLT_Kernel_Basis_Names CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Inductives_IotaEq CLT_Kernel_Level CLT_Kernel_Name CLT_Model_Currency CLT_Model_Env_EnvModel CLT_Semantics_Interp CLT_Semantics_Sat CLT_Semantics_Tower_TowerKit CLT_Semantics_WellDenoted CLT_SetModel_Ops CLT_SetModel_Tower CLT_SetModel_TupleTower CLT_SetTheory_Core CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_Pt CLT_SetTheory_Derive_TypeU CLT_SetTheory_Derive_Univ CLT_Term_Subst CLT_Term_Syntax CLT_Verify_Denote CLT_Verify_Denote_OpenVars CLT_Verify_Level CLT_Verify_ProjTele
Libs intLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.ctorTypeFamily  ConLeche/Model/Env/Laws.lean:445-453 *)
Definition CL_Model_ctorTypeFamily_def:
  CL_Model_ctorTypeFamily findQ (cvj:CL_ConstantVal) =
    case CL_Expr_getAppFn (CL_Expr_piResult cvj.type) of
      CL_Expr_const TT _ => CL_ctorFamily findQ TT
    | _ => NONE
End

(* Lean: ConLeche.Model.RecRuleLevels  ConLeche/Model/Env/Laws.lean:715-722 *)
Definition CL_Model_RecRuleLevels_def:
  CL_Model_RecRuleLevels env (rl:CL_RecRule) <=>
    !(cvj:CL_ConstantVal) cnP cnF iT.
      CL_Env_findQ env rl.ctor = SOME (CL_ConstantInfo_ctorInfo cvj cnP cnF iT) ==>
      CL_recFireLevelCount rl cvj.levelParams = LENGTH cvj.levelParams
End

(* Lean: ConLeche.Model.TeleFit  ConLeche/Model/Env/Laws.lean:195-206 *)
Inductive CL_Model_TeleFit:
[CL_Model_TeleFit_nil:]
  (!rho TT. CL_Model_TeleFit L rho TT [] (CL_Semantics_interp L rho TT))
[CL_Model_TeleFit_cons:]
  (!rho A B a ass rest.
     L.Mem a (CL_Semantics_interp L rho A) /\ CL_Model_TeleFit L (CL_Semantics_cons a rho) B ass rest ==>
     CL_Model_TeleFit L rho (CL_Term_Term_pi A B) (a :: ass) rest)
End

(* Lean: ConLeche.Model.TeleSkipFit  ConLeche/Model/Env/Laws.lean:228-236 *)
Inductive CL_Model_TeleSkipFit:
[CL_Model_TeleSkipFit_fit:]
  (!rho TT fs rest. CL_Model_TeleFit L rho TT fs rest ==> CL_Model_TeleSkipFit L rho TT [] fs rest)
[CL_Model_TeleSkipFit_skip:]
  (!rho A B p ps fs rest.
     CL_Model_TeleSkipFit L (CL_Semantics_cons p rho) B ps fs rest ==>
     CL_Model_TeleSkipFit L rho (CL_Term_Term_pi A B) (p :: ps) fs rest)
End

(* Lean: ConLeche.Model.LeafReads  ConLeche/Model/Env/Laws.lean:1143-1150 *)
Definition CL_Model_LeafReads_def:
  CL_Model_LeafReads L leaf t <=>
    t = leaf \/
    leaf = CL_Term_Term_prf /\
    (!rho. CL_Semantics_WellDenoted L rho t /\ CL_Semantics_interp L rho t = CL_SetTheory_pt L)
End

(* Lean: ConLeche.Model.TeleFitPA  ConLeche/Model/Env/Laws.lean:370-380 *)
Inductive CL_Model_TeleFitPA:
[CL_Model_TeleFitPA_nil:]
  (!TT. CL_Model_TeleFitPA L rho TT [] TT)
[CL_Model_TeleFitPA_cons:]
  (!A B rest a ass.
     L.Mem (CL_Semantics_interp L rho a) (CL_Semantics_interp L rho A) /\
     CL_Model_TeleFitPA L rho (CL_Term_Term_inst B a 0) ass rest ==>
     CL_Model_TeleFitPA L rho (CL_Term_Term_pi A B) (a :: ass) rest)
End

(* Lean: ConLeche.Term.Term.instRevChain  ConLeche/Model/Env/Laws.lean:410-417 *)
Definition CL_Term_Term_instRevChain_def:
  CL_Term_Term_instRevChain [] X = X /\
  CL_Term_Term_instRevChain (v :: vs) X =
    CL_Term_Term_instRevChain vs (CL_Term_Term_inst X (CL_Term_Term_liftN (LENGTH vs) v 0) 0)
End

(* Lean: ConLeche.Term.Term.peelPis  ConLeche/Model/Env/Laws.lean:918-923 *)
Definition CL_Term_Term_peelPis_def:
  CL_Term_Term_peelPis TT [] = SOME TT /\
  CL_Term_Term_peelPis (CL_Term_Term_pi _ B) (a :: ass) = CL_Term_Term_peelPis (CL_Term_Term_inst B a 0) ass /\
  CL_Term_Term_peelPis _ (_ :: _) = NONE
End

(* Lean: ConLeche.Model.TowerRowsAt  ConLeche/Model/Env/Laws.lean:973-982 *)
Definition CL_Model_TowerRowsAt_def:
  CL_Model_TowerRowsAt L w cty nP idx ds <=>
    !j.
      j <= idx ==>
      j = idx \/ CL_structUsedLater cty nP j ==>
      (!rho.
         CL_Semantics_Sat L (REVERSE (TAKE (nP + j) ds)) rho ==>
         L.Mem (CL_Semantics_interp L rho (CL_List_getD ds (nP + j) CL_Term_instInhabitedTerm))
           (CL_SetTheory_univ L w))
End

(* Lean: ConLeche.Model.FamFit  ConLeche/Model/Env/Laws.lean:238-244 *)
Definition CL_Model_FamFit_def:
  CL_Model_FamFit L rho L1 ts <=>
    ?vs.
      ts = MAP (CL_Semantics_interp L rho) vs /\
      CL_Semantics_WellDenoted L rho (CL_Term_Term_mkAppN L1 vs) /\
      CL_Semantics_interp L rho (CL_Term_Term_mkAppN L1 vs) <> CL_SetTheory_pt L
End

(* Lean: ConLeche.Model.IotaIndexPin  ConLeche/Model/Env/Laws.lean:419-429 *)
Definition CL_Model_IotaIndexPin_def:
  CL_Model_IotaIndexPin L rho restC cnP mI rP xs <=>
    ?Ha cargsa.
      restC = CL_Term_Term_mkAppN Ha cargsa /\
      (mI = rP \/ LENGTH cargsa = cnP + (mI - rP)) /\
      (!i.
         i < mI - rP ==>
         CL_Semantics_interp L rho (CL_List_getD cargsa (cnP + i) CL_Term_instInhabitedTerm) =
           CL_Semantics_interp L rho (CL_List_getD xs (rP + i) CL_Term_instInhabitedTerm))
End

(* Lean: ConLeche.Model.IotaIndexPinC  ConLeche/Model/Env/Laws.lean:431-443 *)
Definition CL_Model_IotaIndexPinC_def:
  CL_Model_IotaIndexPinC L rho restC cnP mI rP xs <=>
    ?Ha cargsa.
      restC = CL_Term_Term_mkAppN Ha cargsa /\
      (mI = rP \/ LENGTH cargsa = cnP + (mI - rP)) /\
      (!i.
         i < mI - rP ==>
         CL_Semantics_interp L rho (CL_List_getD cargsa (cnP + i) CL_Term_instInhabitedTerm) <>
           CL_SetTheory_pt L ==>
         CL_Semantics_interp L rho (CL_List_getD xs (rP + i) CL_Term_instInhabitedTerm) <> CL_SetTheory_pt L ==>
         CL_Semantics_interp L rho (CL_List_getD cargsa (cnP + i) CL_Term_instInhabitedTerm) =
           CL_Semantics_interp L rho (CL_List_getD xs (rP + i) CL_Term_instInhabitedTerm))
End

(* Lean: ConLeche.Model.FamNZ  ConLeche/Model/Env/Laws.lean:462-477 *)
Definition CL_Model_FamNZ_def:
  CL_Model_FamNZ L acval env phi (cvj:CL_ConstantVal) us <=>
    ?(cvT:CL_ConstantVal) caps.
      CL_Model_ctorTypeFamily (CL_Env_findQ env) cvj = SOME (cvT, caps) /\
      LENGTH cvT.levelParams = LENGTH us /\
      (CL_formerNeverZero cvT us \/
       (CL_formerResSort cvT.type = NONE \/ ~MEM cvT.name CL_reservedBasisNames) /\
       (?w.
          w <> 0 /\
          (!ta.
             CL_Verify_denote acval env phi 0 (CL_Expr_instantiateLevelParams cvT.levelParams us cvT.type) =
               SOME ta ==>
             (!rho. CL_SetModel_TowerEndsPt L (caps.nparams + caps.nIdx) (CL_Semantics_interp L rho ta) w))))
End

(* Lean: ConLeche.Model.EtaCoherent  ConLeche/Model/Env/Laws.lean:246-270 *)
Definition CL_Model_EtaCoherent_def:
  CL_Model_EtaCoherent L env m phi TT CC lps us nP fab <=>
    !(cvC:CL_ConstantVal) nPc nFc iT.
      CL_Env_findQ env CC = SOME (CL_ConstantInfo_ctorInfo cvC nPc nFc iT) ==>
      (?TCa.
         CL_Verify_denote m env phi 0 (CL_Expr_instantiateLevelParams cvC.levelParams us cvC.type) =
           SOME TCa /\
         (!rho ts x.
            LENGTH ts = nP ==>
            CL_Model_FamFit L rho (m TT (CL_Level_substFn phi lps us)) ts ==>
            L.Mem x
              (FOLDL (CL_SetTheory_app L) (CL_Semantics_interp L rho (m TT (CL_Level_substFn phi lps us))) ts) ==>
            x <> CL_SetTheory_pt L ==>
            (?restC. CL_Model_TeleFit L rho TCa (fab rho ts x) restC)))
End

(* Lean: ConLeche.Model.RecRuleExtra  ConLeche/Model/Env/Laws.lean:516-664 *)
Definition CL_Model_RecRuleExtra_def:
  CL_Model_RecRuleExtra L env m phi n (cv:CL_ConstantVal) mI rP isK (rl:CL_RecRule) <=>
    !us.
      LENGTH us = LENGTH cv.levelParams ==>
      (!TVa.
         CL_Verify_denote m env phi 0 (CL_Expr_instantiateLevelParams cv.levelParams us cv.type) = SOME TVa ==>
         (isK ==>
          rl.nfields = 0 /\
          (!Ra.
             CL_Verify_denote m env phi 0 (CL_Expr_instantiateLevelParams cv.levelParams us rl.rhs) =
               SOME Ra ==>
             (!rho xs a restR.
                LENGTH xs = mI ==>
                CL_Model_TeleFitPA L rho TVa (xs ++ [a]) restR ==>
                (!x. MEM x xs ==> CL_Semantics_WellDenoted L rho x) ==>
                CL_Semantics_interp L rho
                  (CL_Term_Term_mkAppN (m n (CL_Level_substFn phi cv.levelParams us)) (xs ++ [a])) =
                  CL_Semantics_interp L rho (CL_Term_Term_mkAppN Ra (TAKE rP xs)) /\
                ((!x. MEM x xs ==> CL_Semantics_WellDenoted L rho x) ==>
                 CL_Semantics_WellDenoted L rho (CL_Term_Term_mkAppN Ra (TAKE rP xs)))))) /\
         (!(cvj:CL_ConstantVal) cnP cnF iT.
            CL_Env_findQ env rl.ctor = SOME (CL_ConstantInfo_ctorInfo cvj cnP cnF iT) ==>
            IS_SOME (CL_Expr_stripPis (cnP + rl.nfields) cvj.type) /\
            (~isK ==>
             (CL_Model_FamNZ L m env phi cvj
                (FST (CL_recFireComparands rl cnP cv.levelParams us cvj.levelParams [] rP)) ==>
              (!rho xs a restR.
                 LENGTH xs = mI ==>
                 CL_Model_TeleFitPA L rho TVa (xs ++ [a]) restR ==>
                 CL_Semantics_interp L rho a <> CL_SetTheory_pt L)) /\
             (CL_Model_FamNZ L m env phi cvj
                (FST (CL_recFireComparands rl cnP cv.levelParams us cvj.levelParams [] rP)) ==>
              (!usj.
                 LENGTH usj = LENGTH cvj.levelParams ==>
                 (!TVja.
                    CL_Verify_denote m env phi 0
                      (CL_Expr_instantiateLevelParams cvj.levelParams usj cvj.type) =
                      SOME TVja ==>
                    (!rho xs ys restR restC.
                       LENGTH xs = mI ==>
                       LENGTH ys = cnP + rl.nfields ==>
                       CL_Model_TeleFitPA L rho TVa
                         (xs ++
                            [CL_Term_Term_mkAppN (m rl.ctor (CL_Level_substFn phi cvj.levelParams usj)) ys])
                         restR ==>
                       CL_Model_TeleFitPA L rho TVja ys restC ==>
                       (!x. MEM x xs ==> CL_Semantics_WellDenoted L rho x) ==>
                       (!y. MEM y ys ==> CL_Semantics_WellDenoted L rho y) ==>
                       CL_Semantics_interp L rho
                         (CL_Term_Term_mkAppN (m rl.ctor (CL_Level_substFn phi cvj.levelParams usj)) ys) <>
                         CL_SetTheory_pt L ==>
                       (?usj' ys' TVja' restC'.
                          LENGTH usj' = LENGTH cvj.levelParams /\
                          CL_Level_substFn phi cvj.levelParams usj' =
                            CL_Level_substFn phi cvj.levelParams
                              (FST (CL_recFireComparands rl cnP cv.levelParams us cvj.levelParams [] rP)) /\
                          CL_Verify_denote m env phi 0
                            (CL_Expr_instantiateLevelParams cvj.levelParams usj' cvj.type) =
                            SOME TVja' /\
                          LENGTH ys' = LENGTH ys /\
                          DROP cnP ys' = DROP cnP ys /\
                          (!y. MEM y ys' ==> CL_Semantics_WellDenoted L rho y) /\
                          CL_Model_TeleFitPA L rho TVja' ys' restC' /\
                          CL_Semantics_interp L rho
                            (CL_Term_Term_mkAppN (m rl.ctor (CL_Level_substFn phi cvj.levelParams usj')) ys') =
                            CL_Semantics_interp L rho
                              (CL_Term_Term_mkAppN (m rl.ctor (CL_Level_substFn phi cvj.levelParams usj)) ys)))))) /\
             (!usj.
                LENGTH usj = LENGTH cvj.levelParams ==>
                CL_Level_substFn phi cvj.levelParams usj =
                  CL_Level_substFn phi cvj.levelParams
                    (FST (CL_recFireComparands rl cnP cv.levelParams us cvj.levelParams [] rP)) ==>
                (!TVja.
                   CL_Verify_denote m env phi 0
                     (CL_Expr_instantiateLevelParams cvj.levelParams usj cvj.type) =
                     SOME TVja ==>
                   (!rho xs a restR.
                      LENGTH xs = mI ==>
                      CL_Model_TeleFitPA L rho TVa (xs ++ [a]) restR ==>
                      CL_Semantics_interp L rho a = CL_SetTheory_pt L ==>
                      (!ys restC.
                         CL_Model_TeleFitPA L rho TVja ys restC ==>
                         LENGTH ys = cnP + rl.nfields ==>
                         (!y. MEM y ys ==> CL_Semantics_WellDenoted L rho y) ==>
                         CL_Semantics_interp L rho
                           (CL_Term_Term_mkAppN (m rl.ctor (CL_Level_substFn phi cvj.levelParams usj)) ys) =
                           CL_SetTheory_pt L)) /\
                   (!rho xs ys restR restC.
                      LENGTH xs = mI ==>
                      LENGTH ys = cnP + rl.nfields ==>
                      CL_Model_TeleFitPA L rho TVa
                        (xs ++
                           [CL_Term_Term_mkAppN (m rl.ctor (CL_Level_substFn phi cvj.levelParams usj)) ys])
                        restR ==>
                      CL_Model_TeleFitPA L rho TVja ys restC ==>
                      (!x. MEM x xs ==> CL_Semantics_WellDenoted L rho x) ==>
                      (!y. MEM y ys ==> CL_Semantics_WellDenoted L rho y) ==>
                      (rl.fire = CL_RecRuleFire_plain ==>
                       CL_Semantics_interp L rho
                         (CL_Term_Term_mkAppN (m rl.ctor (CL_Level_substFn phi cvj.levelParams usj)) ys) =
                         CL_SetTheory_pt L ==>
                       (!i.
                          i < cnP ==>
                          i < mI ==>
                          CL_Semantics_interp L rho (CL_List_getD ys i CL_Term_instInhabitedTerm) <>
                            CL_SetTheory_pt L ==>
                          CL_Semantics_interp L rho (CL_List_getD xs i CL_Term_instInhabitedTerm) <>
                            CL_SetTheory_pt L ==>
                          CL_Semantics_interp L rho (CL_List_getD ys i CL_Term_instInhabitedTerm) =
                            CL_Semantics_interp L rho (CL_List_getD xs i CL_Term_instInhabitedTerm))) ==>
                      (!lvls pins.
                         rl.fire = CL_RecRuleFire_nested lvls pins ==>
                         CL_Semantics_interp L rho
                           (CL_Term_Term_mkAppN (m rl.ctor (CL_Level_substFn phi cvj.levelParams usj)) ys) =
                           CL_SetTheory_pt L ==>
                         (!i.
                            i < cnP ==>
                            (!vpa.
                               CL_Verify_denote m env phi rP
                                 (CL_Verify_openRev 0 rP
                                    (CL_Expr_instantiateLevelParams cv.levelParams us
                                       (CL_List_getD pins i CL_instInhabitedExpr))) =
                                 SOME vpa ==>
                               CL_Semantics_interp L rho (CL_List_getD ys i CL_Term_instInhabitedTerm) <>
                                 CL_SetTheory_pt L ==>
                               CL_Semantics_interp L rho (CL_Term_Term_instRevChain (TAKE rP xs) vpa) <>
                                 CL_SetTheory_pt L ==>
                               CL_Semantics_interp L rho (CL_List_getD ys i CL_Term_instInhabitedTerm) =
                                 CL_Semantics_interp L rho (CL_Term_Term_instRevChain (TAKE rP xs) vpa)))) ==>
                      (CL_Semantics_interp L rho
                         (CL_Term_Term_mkAppN (m rl.ctor (CL_Level_substFn phi cvj.levelParams usj)) ys) =
                         CL_SetTheory_pt L ==>
                       CL_Model_IotaIndexPinC L rho restC cnP mI rP xs) ==>
                      CL_Semantics_interp L rho
                        (CL_Term_Term_mkAppN (m rl.ctor (CL_Level_substFn phi cvj.levelParams usj)) ys) =
                        CL_SetTheory_pt L ==>
                      CL_Model_IotaIndexPin L rho restC cnP mI rP xs))))))
End

(* Lean: ConLeche.Model.RuleParamsRead  ConLeche/Model/Env/Laws.lean:666-680 *)
Definition CL_Model_RuleParamsRead_def:
  CL_Model_RuleParamsRead L env m phi (cv:CL_ConstantVal) rP cnP us (rl:CL_RecRule) rho xs ps <=>
    LENGTH ps = cnP /\
    (!i.
       i < cnP ==>
       (case rl.fire of
          CL_RecRuleFire_nested _ pins =>
              (!vpa.
                 CL_Verify_denote m env phi rP
                   (CL_Verify_openRev 0 rP
                      (CL_Expr_instantiateLevelParams cv.levelParams us
                         (CL_List_getD pins i CL_instInhabitedExpr))) =
                   SOME vpa ==>
                 CL_Semantics_interp L rho (CL_List_getD ps i CL_Term_instInhabitedTerm) =
                   CL_Semantics_interp L rho (CL_Term_Term_instRevChain xs vpa))
        | _ =>
              CL_Semantics_interp L rho (CL_List_getD ps i CL_Term_instInhabitedTerm) =
                CL_Semantics_interp L rho (CL_List_getD xs i CL_Term_instInhabitedTerm)))
End

(* Lean: ConLeche.Model.RecRuleFit  ConLeche/Model/Env/Laws.lean:730-787 *)
Definition CL_Model_RecRuleFit_def:
  CL_Model_RecRuleFit L env m phi (cv:CL_ConstantVal) mI rP (rl:CL_RecRule) <=>
    CL_Model_RecRuleLevels env rl /\
    (!us.
       LENGTH us = LENGTH cv.levelParams ==>
       (!TVa.
          CL_Verify_denote m env phi 0 (CL_Expr_instantiateLevelParams cv.levelParams us cv.type) = SOME TVa ==>
          (!(cvj:CL_ConstantVal) cnP cnF iT.
             CL_Env_findQ env rl.ctor = SOME (CL_ConstantInfo_ctorInfo cvj cnP cnF iT) ==>
             (!usj.
                LENGTH usj = LENGTH cvj.levelParams ==>
                CL_Level_substFn phi cvj.levelParams usj =
                  CL_Level_substFn phi cvj.levelParams
                    (FST (CL_recFireComparands rl cnP cv.levelParams us cvj.levelParams [] rP)) ==>
                (!TVja.
                   CL_Verify_denote m env phi 0
                     (CL_Expr_instantiateLevelParams cvj.levelParams usj cvj.type) =
                     SOME TVja ==>
                   (!rho xs ps mid.
                      LENGTH xs = rP ==>
                      (!x. MEM x xs ==> CL_Semantics_WellDenoted L rho x) ==>
                      CL_Model_TeleFitPA L rho TVa xs mid ==>
                      (!p. MEM p ps ==> CL_Semantics_WellDenoted L rho p) ==>
                      CL_Model_RuleParamsRead L env m phi cv rP cnP us rl rho xs ps ==>
                      (!fs restF.
                         LENGTH fs = rl.nfields ==>
                         CL_Model_TeleSkipFit L rho TVja (MAP (CL_Semantics_interp L rho) ps) fs restF ==>
                         (?r. CL_Model_TeleFitPA L rho TVja ps r)) /\
                      (!fs is restC.
                         LENGTH fs = rl.nfields ==>
                         LENGTH is = mI - rP ==>
                         (!f. MEM f fs ==> CL_Semantics_WellDenoted L rho f) ==>
                         (!i. MEM i is ==> CL_Semantics_WellDenoted L rho i) ==>
                         CL_Model_TeleFitPA L rho TVja (ps ++ fs) restC ==>
                         CL_Model_IotaIndexPin L rho restC cnP mI rP (xs ++ is) ==>
                         (?restR.
                            CL_Model_TeleFitPA L rho TVa
                              (xs ++ is ++
                                 [CL_Term_Term_mkAppN (m rl.ctor (CL_Level_substFn phi cvj.levelParams usj))
                                    (ps ++ fs)])
                              restR /\
                            (!pre idx rest body u.
                               CL_Expr_stripPis rP
                                 (CL_Expr_instantiateLevelParams cv.levelParams us cv.type) =
                                 SOME (pre, rest) ==>
                               CL_Expr_stripPis (mI - rP + 1) rest = SOME (idx, body) ==>
                               CL_motiveLevelQ pre (mI - rP) body = SOME u ==>
                               L.Mem (CL_Semantics_interp L rho restR)
                                 (CL_SetTheory_univ L (CL_Level_eval phi u)))))))))))
End

(* Lean: ConLeche.Model.RecRuleLaw  ConLeche/Model/Env/Laws.lean:789-873 *)
Definition CL_Model_RecRuleLaw_def:
  CL_Model_RecRuleLaw L env m phi n (cv:CL_ConstantVal) mI rP isK (rl:CL_RecRule) <=>
    rP <= mI /\
    (!us.
       LENGTH us = LENGTH cv.levelParams ==>
       (?Ra.
          CL_Verify_denote m env phi 0 (CL_Expr_instantiateLevelParams cv.levelParams us rl.rhs) = SOME Ra /\
          (!rho. CL_Semantics_WellDenoted L rho Ra) /\
          (!lvls pins.
             rl.fire = CL_RecRuleFire_nested lvls pins ==>
             (!i.
                i < LENGTH pins ==>
                (?vpa.
                   CL_Verify_denote m env phi rP
                     (CL_Verify_openRev 0 rP
                        (CL_Expr_instantiateLevelParams cv.levelParams us
                           (CL_List_getD pins i CL_instInhabitedExpr))) =
                     SOME vpa /\
                   (!rho zs TVa restR.
                      LENGTH zs = rP ==>
                      (!z. MEM z zs ==> CL_Semantics_WellDenoted L rho z) ==>
                      CL_Verify_denote m env phi 0
                        (CL_Expr_instantiateLevelParams cv.levelParams us cv.type) =
                        SOME TVa ==>
                      CL_Model_TeleFitPA L rho TVa zs restR ==>
                      CL_Semantics_WellDenoted L rho (CL_Term_Term_instRevChain zs vpa))))) /\
          (!(cvj:CL_ConstantVal) cnP cnF iT.
             CL_Env_findQ env rl.ctor = SOME (CL_ConstantInfo_ctorInfo cvj cnP cnF iT) ==>
             (!usj rho xs ys TVa TVja restR restC.
                LENGTH xs = mI ==>
                LENGTH ys = cnP + rl.nfields ==>
                LENGTH usj = LENGTH cvj.levelParams ==>
                CL_Level_substFn phi cvj.levelParams usj =
                  CL_Level_substFn phi cvj.levelParams
                    (FST (CL_recFireComparands rl cnP cv.levelParams us cvj.levelParams [] rP)) ==>
                (!y. MEM y ys ==> CL_Semantics_WellDenoted L rho y) ==>
                (CL_Semantics_interp L rho
                   (CL_Term_Term_mkAppN (m rl.ctor (CL_Level_substFn phi cvj.levelParams usj)) ys) =
                   CL_SetTheory_pt L ==>
                 CL_Model_IotaIndexPin L rho restC cnP mI rP xs) ==>
                CL_Verify_denote m env phi 0 (CL_Expr_instantiateLevelParams cv.levelParams us cv.type) =
                  SOME TVa ==>
                CL_Verify_denote m env phi 0 (CL_Expr_instantiateLevelParams cvj.levelParams usj cvj.type) =
                  SOME TVja ==>
                CL_Model_TeleFitPA L rho TVa
                  (xs ++ [CL_Term_Term_mkAppN (m rl.ctor (CL_Level_substFn phi cvj.levelParams usj)) ys])
                  restR ==>
                CL_Model_TeleFitPA L rho TVja ys restC ==>
                CL_Semantics_interp L rho
                  (CL_Term_Term_mkAppN (m n (CL_Level_substFn phi cv.levelParams us))
                     (xs ++ [CL_Term_Term_mkAppN (m rl.ctor (CL_Level_substFn phi cvj.levelParams usj)) ys])) =
                  CL_Semantics_interp L rho (CL_Term_Term_mkAppN Ra (TAKE rP xs ++ DROP cnP ys)) /\
                ((!a. MEM a xs ==> CL_Semantics_WellDenoted L rho a) ==>
                 (!b. MEM b ys ==> CL_Semantics_WellDenoted L rho b) ==>
                 CL_Semantics_WellDenoted L rho (CL_Term_Term_mkAppN Ra (TAKE rP xs ++ DROP cnP ys))))))) /\
    CL_Model_RecRuleExtra L env m phi n cv mI rP isK rl /\
    CL_Model_RecRuleFit L env m phi cv mI rP rl
End

(* Lean: ConLeche.Model.RecRules  ConLeche/Model/Env/Laws.lean:875-881 *)
Definition CL_Model_RecRules_def:
  CL_Model_RecRules L env m phi <=>
    !n (cv:CL_ConstantVal) mI rP isK (rules:CL_RecRule list).
      CL_Env_findQ env n = SOME (CL_ConstantInfo_recInfo cv mI rP isK rules) ==>
      (!(rl:CL_RecRule). MEM rl rules ==> CL_Model_RecRuleLaw L env m phi n cv mI rP isK rl)
End

(* Lean: ConLeche.Model.TowerEtaLaw  ConLeche/Model/Env/Laws.lean:934-961 *)
Definition CL_Model_TowerEtaLaw_def:
  CL_Model_TowerEtaLaw L env m phi TT (tbl:CL_ProjTable) <=>
    !(cvT:CL_ConstantVal) capsT.
      CL_Env_findQ env TT = SOME (CL_ConstantInfo_indInfo cvT capsT) ==>
      (!us.
         LENGTH us = LENGTH tbl.levelParams ==>
         (!rho ts x.
            LENGTH ts = tbl.numParams ==>
            CL_Model_FamFit L rho (m TT (CL_Level_substFn phi tbl.levelParams us)) ts ==>
            L.Mem x
              (FOLDL (CL_SetTheory_app L)
                 (CL_Semantics_interp L rho (m TT (CL_Level_substFn phi tbl.levelParams us)))
                 ts) ==>
            x =
              FOLDL (CL_SetTheory_app L)
                (CL_Semantics_interp L rho (m tbl.ctor (CL_Level_substFn phi tbl.levelParams us)))
                (ts ++ MAP (\j. CL_SetTheory_Tower_projS L (j + 1) x) (COUNT_LIST tbl.numFields))) /\
         (capsT.eta ==>
          CL_Model_EtaCoherent L env m phi TT tbl.ctor tbl.levelParams us tbl.numParams
            (\x ts x1. ts ++ MAP (\j. CL_SetTheory_Tower_projS L (j + 1) x1) (COUNT_LIST tbl.numFields))))
End

(* Lean: ConLeche.Model.TowerTableLaw  ConLeche/Model/Env/Laws.lean:963-971 *)
Definition CL_Model_TowerTableLaw_def:
  CL_Model_TowerTableLaw L env m phi TT (tbl:CL_ProjTable) <=>
    (?(cvT:CL_ConstantVal) capsT.
       CL_Env_findQ env TT = SOME (CL_ConstantInfo_indInfo cvT capsT) /\ cvT.levelParams = tbl.levelParams) /\
    CL_Model_TowerEtaLaw L env m phi TT tbl
End

(* Lean: ConLeche.Model.RowsAt  ConLeche/Model/Env/Laws.lean:984-992 *)
Definition CL_Model_RowsAt_def:
  CL_Model_RowsAt L env m phi (entry:CL_ProjEntry) us (cvC:CL_ConstantVal) u <=>
    !ds b.
      CL_Verify_denote m env phi 0 (CL_Expr_instantiateLevelParams cvC.levelParams us cvC.type) =
        SOME (CL_Semantics_mkPisAV ds b) ==>
      entry.numParams + entry.idx < LENGTH ds ==>
      CL_Model_TowerRowsAt L u cvC.type entry.numParams entry.idx ds
End

(* Lean: ConLeche.Model.TowerGuardAt  ConLeche/Model/Env/Laws.lean:994-1008 *)
Definition CL_Model_TowerGuardAt_def:
  CL_Model_TowerGuardAt L env m phi (entry:CL_ProjEntry) us (cvC:CL_ConstantVal) <=>
    (?(cvT:CL_ConstantVal) caps s.
       CL_Env_findQ env entry.structName = SOME (CL_ConstantInfo_indInfo cvT caps) /\
       CL_formerResSort cvT.type = SOME s /\
       ~CL_Level_isAlwaysZero s) \/
    CL_Model_RowsAt L env m phi entry us cvC 0 \/
    (?(cvT:CL_ConstantVal) caps u.
       CL_Env_findQ env entry.structName = SOME (CL_ConstantInfo_indInfo cvT caps) /\
       (!ta.
          CL_Verify_denote m env phi 0 (CL_Expr_instantiateLevelParams cvT.levelParams us cvT.type) =
            SOME ta ==>
          (!rho. CL_SetModel_TowerEndsPt L (caps.nparams + caps.nIdx) (CL_Semantics_interp L rho ta) u)) /\
       (u <> 0 \/ CL_Model_RowsAt L env m phi entry us cvC u))
End

(* Lean: ConLeche.Model.ConstType  ConLeche/Model/Env/Laws.lean:1111-1126 *)
Definition CL_Model_ConstType_def:
  CL_Model_ConstType L env m phi <=>
    !d n ci us.
      CL_Env_findQ env n = SOME ci ==>
      LENGTH us = LENGTH (CL_ConstantInfo_toConstantVal ci).levelParams ==>
      (?ta.
         CL_Verify_denote m env phi d
           (CL_Expr_instantiateLevelParams (CL_ConstantInfo_toConstantVal ci).levelParams us
              (CL_ConstantInfo_toConstantVal ci).type) =
           SOME ta /\
         (!rho. CL_Model_WellDenotedTy L rho ta) /\
         (!rho.
            L.Mem
              (CL_Semantics_interp L rho
                 (m n (CL_Level_substFn phi (CL_ConstantInfo_toConstantVal ci).levelParams us)))
              (CL_Semantics_interp L rho ta)))
End

(* Lean: ConLeche.Model.NatHeads  ConLeche/Model/Env/Laws.lean:1128-1141 *)
Definition CL_Model_NatHeads_def:
  CL_Model_NatHeads L env m phi <=>
    CL_natLitSupported env ==>
    (!rho.
       L.Mem (CL_Semantics_interp L rho (m CL_natZeroName (CL_Level_substFn phi [] [])))
         (CL_Semantics_interp L rho (m CL_natName (CL_Level_substFn phi [] []))) /\
       L.Mem (CL_Semantics_interp L rho (m CL_natSuccName (CL_Level_substFn phi [] [])))
         (CL_SetModel_piR L 1 (CL_Semantics_interp L rho (m CL_natName (CL_Level_substFn phi [] [])))
            (\x. CL_Semantics_interp L rho (m CL_natName (CL_Level_substFn phi [] [])))) /\
       CL_SetTheory_IsTy L (CL_Semantics_interp L rho (m CL_natName (CL_Level_substFn phi [] []))))
End

(* Lean: ConLeche.Model.AcvalDefnInst  ConLeche/Model/Env/Laws.lean:1152-1166 *)
Definition CL_Model_AcvalDefnInst_def:
  CL_Model_AcvalDefnInst L env m <=>
    !psi (cv:CL_ConstantVal) value.
      (?(hint:CL_ReducibilityHint). MEM (CL_ConstantInfo_defnInfo cv value hint) env.consts) ==>
      (?t. CL_Verify_denote m env psi 0 value = SOME t /\ CL_Model_LeafReads L (m cv.name psi) t)
End

(* Lean: ConLeche.Model.TowerEntryLaw  ConLeche/Model/Env/Laws.lean:1028-1094 *)
Definition CL_Model_TowerEntryLaw_def:
  CL_Model_TowerEntryLaw L env m phi TT i (entry:CL_ProjEntry) <=>
    entry.structName = TT /\
    entry.idx = i /\
    i < entry.numFields /\
    (?(cvT:CL_ConstantVal) capsT.
       CL_Env_findQ env TT = SOME (CL_ConstantInfo_indInfo cvT capsT) /\ cvT.levelParams = entry.levelParams) /\
    (?(cvC:CL_ConstantVal) iT.
       CL_Env_findQ env entry.ctor = SOME (CL_ConstantInfo_ctorInfo cvC entry.numParams entry.numFields iT) /\
       cvC.levelParams = entry.levelParams /\
       (!us.
          LENGTH us = LENGTH entry.levelParams ==>
          (?Ta.
             CL_Verify_denote m env phi 0
               (CL_projTele (entry.numParams + 1)
                  (CL_Expr_instantiateLevelParams entry.levelParams us entry.body)) =
               SOME Ta /\
             (!rho vs x rest.
                LENGTH vs = entry.numParams ==>
                CL_Semantics_WellDenoted L rho
                  (CL_Term_Term_mkAppN (m TT (CL_Level_substFn phi entry.levelParams us)) vs) ==>
                CL_Semantics_interp L rho
                  (CL_Term_Term_mkAppN (m TT (CL_Level_substFn phi entry.levelParams us)) vs) <>
                  CL_SetTheory_pt L ==>
                CL_Semantics_WellDenoted L rho x ==>
                L.Mem (CL_Semantics_interp L rho x)
                  (CL_Semantics_interp L rho
                     (CL_Term_Term_mkAppN (m TT (CL_Level_substFn phi entry.levelParams us)) vs)) ==>
                CL_Term_Term_peelPis Ta (vs ++ [x]) = SOME rest ==>
                CL_Model_TowerGuardAt L env m phi entry us cvC \/
                CL_Semantics_interp L rho x <> CL_SetTheory_pt L ==>
                CL_Semantics_WellDenoted L rho (CL_Verify_projNV (i + 1) x) /\
                CL_Model_WellDenotedTy L rho rest /\
                L.Mem (CL_Semantics_interp L rho (CL_Verify_projNV (i + 1) x))
                  (CL_Semantics_interp L rho rest))) /\
          (?TCa.
             CL_Verify_denote m env phi 0 (CL_Expr_instantiateLevelParams cvC.levelParams us cvC.type) =
               SOME TCa /\
             (!rho ys rest.
                LENGTH ys = entry.numParams + entry.numFields ==>
                CL_Semantics_WellDenoted L rho
                  (CL_Term_Term_mkAppN (m entry.ctor (CL_Level_substFn phi entry.levelParams us)) ys) ==>
                CL_Model_TeleFit L rho TCa (MAP (CL_Semantics_interp L rho) ys) rest ==>
                CL_Semantics_interp L rho
                  (CL_Verify_projNV (i + 1)
                     (CL_Term_Term_mkAppN (m entry.ctor (CL_Level_substFn phi entry.levelParams us)) ys)) <>
                  CL_SetTheory_pt L ==>
                CL_Semantics_interp L rho
                  (CL_Verify_projNV (i + 1)
                     (CL_Term_Term_mkAppN (m entry.ctor (CL_Level_substFn phi entry.levelParams us)) ys)) =
                  CL_Semantics_interp L rho
                    (CL_List_getD ys (entry.numParams + i) CL_Term_instInhabitedTerm)))))
End

(* Lean: ConLeche.Model.TowerOk  ConLeche/Model/Env/Laws.lean:1096-1107 *)
Definition CL_Model_TowerOk_def:
  CL_Model_TowerOk L env m phi <=>
    (!TT (tbl:CL_ProjTable).
       CL_Env_findTableQ env TT = SOME tbl ==> CL_Model_TowerTableLaw L env m phi TT tbl) /\
    (!TT i (entry:CL_ProjEntry).
       CL_Env_findProjQ env TT i = SOME entry ==> CL_Model_TowerEntryLaw L env m phi TT i entry)
End
