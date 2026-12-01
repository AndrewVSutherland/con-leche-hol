Theory CL3_Model_Inductives_TargetNodeAdm_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_CheckerBase CLT3_Kernel_Inductives_Positivity
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Name CLT_Verify_Shift CLT_Model_Env_EnvModel
  CLT_Semantics_Sat CLT_SetTheory_Core CLT_SetTheory_Derive_Graphs CLT_Term_Syntax CLT_Verify_Denote
  CLT_Verify_Denote_Lemmas CL3_Kernel_Inductives_Positivity_1 CL3_Verify_Inductives_PosDeriv_1
  CL3_Verify_Inductives_PosDeriv_2 CL3_Verify_Inductives_PosDeriv_3 CL3_Verify_Inductives_PosNodes_1
  CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4
  CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8
  CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Model_Inductives_BlockAbsRead_1 CL3_Model_Inductives_BlockRep_1 CL3_Model_Inductives_BlockRep_2
  CL3_Model_Inductives_BlockRep_3 CL3_Model_Inductives_BlockRep_4 CL3_Model_Inductives_BlockRep_5
  CL3_Model_Inductives_ContN2_1 CL3_Model_Inductives_ContN2_2 CL3_Model_Inductives_ContN2_3
  CL3_Model_Inductives_ContN2_4 CL3_Model_Inductives_ContN2_5 CL3_Model_Inductives_ContN2_6
  CL3_Model_Inductives_ContN2_7 CL3_Model_Inductives_ContN2_8 CL3_Model_Inductives_ContN2_9
  CL3_Model_Inductives_ContN2_10 CL3_Model_Inductives_NestPosMono_1 CL3_Model_Inductives_NestPosMono_2
  CL3_Model_Inductives_NestPosMono_3 CL3_Model_Inductives_PosDerivNodes_1 CL3_Model_Inductives_PosDerivNodes_2
  CL3_Model_Inductives_PosDerivNodes_3 CL3_Model_Inductives_PosDerivNodes_4
  CL3_Model_Inductives_PosDerivNodes_5 CL3_Model_Inductives_TargetNodeList_1
  CL3_Model_Inductives_TargetNodeList_2 CL3_Model_Inductives_TargetNodeList_3
  CL3_Model_Inductives_TargetNodeList_4 CL3_Model_Inductives_TargetNodeList_5
  CL3_Model_Inductives_TargetNodeList_6 CL3_Model_Inductives_TargetNodeList_8
  CL3_Model_Inductives_TargetNodeList_9 CL3_Model_Inductives_TargetNodeTie_1
  CL3_Model_Inductives_TargetNodeTie_2 CL3_Semantics_NoBVar_1 CL3_Semantics_Tower_FixTower_1
  CL3_Semantics_Tower_FixTower_2 CL3_Semantics_Tower_FixTower_3 CL3_Semantics_Tower_FixTower_4
  CL3_Semantics_Tower_FixTower_5 CL3_Semantics_Tower_FixTower_6 CL3_Semantics_Tower_FixTower_7
  CL3_Semantics_Tower_FixTower_8 CL3_Semantics_Tower_FixTower_9 CL3_Semantics_Tower_FixTower_10
  CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3
  CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6
  CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9
  CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12
  CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14 CL3_Model_Inductives_TargetNodeAdm_1
  CL3_Model_Inductives_TargetNodeAdm_2 CL3_Model_Inductives_TargetNodeAdm_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.AdmVal  Model_Inductives_TargetNodeAdm.lean:102 *)
Definition CL_Model_AdmVal_def:
  CL_Model_AdmVal (L:'V CL_SetTheory_ops) (envI:CL_Env) (envC:CL_Env)
    (mk:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)
    (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)
    (ctx:CL_NestCtx)
    (d:'V CL_Model_BlockData)
    (ns:CL_PosTree list)
    (psi:CL_Name -> num)
    (rho:num -> 'V)
    (xs:'V list)
    (own:num -> num)
    (G:num -> num -> 'V -> 'V -> bool)
    (prog:CL_NestHole list)
    (sigma:num -> 'V) <=>
    CL_Semantics_Sat L
      (CL_Model_stackCtx L envI (FST mk) psi ctx prog (REVERSE (CL_Model_BlockData_holeCtx d psi)))
      sigma /\
    CL_Semantics_AgreeOff
      (CL_Model_holeP (CL_NestCtx_hiAt ctx (LENGTH prog)) ctx.nP (CL_NestCtx_hiAt ctx (LENGTH prog)))
      sigma
      (CL_Model_trueVal L envC mpC ctx psi rho xs prog) /\
    (!(t:num).
       t < LENGTH ctx.names ==>
       (!(is:'V list).
          LENGTH is = CL_List_getD ctx.nIdxs t 0 ==>
          (!(y:'V).
             L.Mem y
               (FOLDL (CL_SetTheory_app L) (sigma (CL_NestCtx_hiAt ctx (LENGTH prog) - 1 - (ctx.nP + t))) is) ==>
             (CL_Semantics_SpineFit L (CL_Semantics_consList (TAKE ctx.nP xs) rho)
                ((CL_Model_BlockData_toLfp d).ids t psi)
                is ==>
              G 0 t (CL_Semantics_tupW L ((CL_Model_BlockData_toLfp d).u t psi) is) y) /\
             (~CL_Semantics_SpineFit L (CL_Semantics_consList (TAKE ctx.nP xs) rho)
                 ((CL_Model_BlockData_toLfp d).ids t psi)
                 is ==>
              L.Mem y
                (FOLDL (CL_SetTheory_app L)
                   (CL_Model_trueVal L envC mpC ctx psi rho xs prog
                      (CL_NestCtx_hiAt ctx (LENGTH prog) - 1 - (ctx.nP + t)))
                   is))))) /\
    (!(i:num) (hk:CL_NestHole).
       oEL i (REVERSE prog) = SOME hk ==>
       0 < own i /\
       own i <= LENGTH ns /\
       MEM hk
         (CL_grpNews (CL_PosTree_key (CL_List_getD ns (own i - 1) CL_instInhabitedPosTree)).lvls
            (CL_PosTree_key (CL_List_getD ns (own i - 1) CL_instInhabitedPosTree)).ds
            (CL_NestCtx_hiAt ctx
               (LENGTH (CL_PosTree_anc (CL_List_getD ns (own i - 1) CL_instInhabitedPosTree))))
            (CL_PosTree_grp (CL_List_getD ns (own i - 1) CL_instInhabitedPosTree))) /\
       (?(Y:CL_NestHole list).
          DROP (LENGTH prog - i) prog =
            Y ++ CL_PosTree_anc (CL_List_getD ns (own i - 1) CL_instInhabitedPosTree)) /\
       (!(dsa:CL_Term_Term list).
          CL_Verify_DenoteSpine (FST mk) envI psi (CL_NestCtx_hiAt ctx (LENGTH prog)) hk.key.ds dsa ==>
          CL_Model_keyFrame L dsa (CL_NestCtx_hiAt ctx (LENGTH prog))
            (CL_Model_trueVal L envC mpC ctx psi rho xs prog) =
            CL_Model_nlFr L envC mpC ctx d ns psi rho xs (own i)) /\
       (!(is:'V list).
          LENGTH is = hk.nIdx ==>
          (!(y:'V).
             L.Mem y
               (FOLDL (CL_SetTheory_app L)
                  (sigma (CL_NestCtx_hiAt ctx (LENGTH prog) - 1 - (CL_NestCtx_hiAt ctx 0 + i)))
                  is) ==>
             (CL_Model_nlLive L envC mpC ctx d ns psi rho xs (own i) /\
              CL_Semantics_SpineFit L (CL_Model_nlFr L envC mpC ctx d ns psi rho xs (own i))
                ((CL_Model_nlDb L envC mpC d ns (own i)).ids
                   (CL_Model_nlComp L envC mpC d ns (own i) hk.key.cname)
                   (CL_Model_nlpsi envC ns psi (own i)))
                is ==>
              G (own i) (CL_Model_nlComp L envC mpC d ns (own i) hk.key.cname)
                (CL_Semantics_tupW L
                   ((CL_Model_nlDb L envC mpC d ns (own i)).u
                      (CL_Model_nlComp L envC mpC d ns (own i) hk.key.cname)
                      (CL_Model_nlpsi envC ns psi (own i)))
                   is)
                y) /\
             (~(CL_Model_nlLive L envC mpC ctx d ns psi rho xs (own i) /\
                CL_Semantics_SpineFit L (CL_Model_nlFr L envC mpC ctx d ns psi rho xs (own i))
                  ((CL_Model_nlDb L envC mpC d ns (own i)).ids
                     (CL_Model_nlComp L envC mpC d ns (own i) hk.key.cname)
                     (CL_Model_nlpsi envC ns psi (own i)))
                  is) ==>
              L.Mem y
                (FOLDL (CL_SetTheory_app L)
                   (CL_Model_trueVal L envC mpC ctx psi rho xs prog
                      (CL_NestCtx_hiAt ctx (LENGTH prog) - 1 - (CL_NestCtx_hiAt ctx 0 + i)))
                   is)))))
End

(* Lean: ConLeche.Model.nodeDsaI  Model_Inductives_TargetNodeAdm.lean:150 *)
Definition CL_Model_nodeDsaI_def:
  (CL_Model_nodeDsaI : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list -> CL_NestCtx -> (CL_Name -> num) -> CL_PosTree -> CL_Term_Term list)
    (L:'V CL_SetTheory_ops)
    (envI:CL_Env)
    (mk:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)
    (ctx:CL_NestCtx)
    (psi:CL_Name -> num)
    (t:CL_PosTree) =
    MAP
      (\(x:CL_Expr).
         CL_Option_getD
           (CL_Verify_denote (FST mk) envI psi (CL_NestCtx_hiAt ctx (LENGTH (CL_PosTree_anc t))) x)
           CL_Term_instInhabitedTerm)
      (CL_PosTree_key t).ds
End

(* Lean: ConLeche.Model.nodeAdm  Model_Inductives_TargetNodeAdm.lean:155 *)
Definition CL_Model_nodeAdm_def:
  (CL_Model_nodeAdm : 'V CL_SetTheory_ops -> CL_Env -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list -> CL_NestCtx -> 'V CL_Model_BlockData -> CL_PosTree list -> (CL_Name -> num) -> (num -> 'V) -> 'V list -> (num -> num) -> num -> (num -> num -> 'V -> 'V -> bool) -> (num -> 'V) -> bool)
    (L:'V CL_SetTheory_ops)
    (envI:CL_Env)
    (envC:CL_Env)
    (mk:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)
    (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)
    (ctx:CL_NestCtx)
    (d:'V CL_Model_BlockData)
    (ns:CL_PosTree list)
    (psi:CL_Name -> num)
    (rho:num -> 'V)
    (xs:'V list)
    (par:num -> num)
    (b:num)
    (G:num -> num -> 'V -> 'V -> bool)
    (rho':num -> 'V) <=>
    if b = 0 then
      rho' = CL_Model_nlFr L envC mpC ctx d ns psi rho xs 0
    else
      CL_Model_nlLive L envC mpC ctx d ns psi rho xs b /\
      (?(sigma:num -> 'V).
         CL_Model_AdmVal L envI envC mk mpC ctx d ns psi rho xs (CL_Model_holeOwner ns par b) G
           (CL_PosTree_anc (CL_List_getD ns (b - 1) CL_instInhabitedPosTree))
           sigma /\
         rho' =
           CL_Model_keyFrame L
             (CL_Model_nodeDsaI L envI mk ctx psi (CL_List_getD ns (b - 1) CL_instInhabitedPosTree))
             (CL_NestCtx_hiAt ctx (LENGTH (CL_PosTree_anc (CL_List_getD ns (b - 1) CL_instInhabitedPosTree))))
             sigma)
End
