Theory CL3_Model_Inductives_PosDerivMono_5
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Level CLT3_Kernel_Error CLT3_Kernel_Name CLT_Kernel_Expr CLT3_Kernel_Inductives_Positivity
  CLT_Kernel_Name CLT_Kernel_ExprOps CLT_Kernel_Basis_Names CLT_Kernel_Level CLT_Kernel_Env CLT3_Kernel_ExprOps
  CLT3_Kernel_CheckerBase CLT_Verify_Shift CLT_Kernel_CoreDefs CL3_Kernel_Inductives_Positivity_1
  CL3_Verify_Inductives_PosDeriv_1 CL3_Verify_Inductives_PosDeriv_2 CL3_Verify_Inductives_PosDeriv_3
  CL3_Model_Inductives_PosDerivMono_1 CL3_Model_Inductives_PosDerivMono_2 CL3_Model_Inductives_PosDerivMono_3
  CL3_Model_Inductives_PosDerivMono_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.posD_frame_inv  Model_Inductives_PosDerivMono.lean:209 *)
Theorem CL_Model_posD_frame_inv:
  !(env:CL_Env) (ops:CL_CheckerOps_CheckM) (ctx:CL_NestCtx) (j:CL_PosJ) (ts:CL_PosTree list).
    CL_PosD ops env ctx j ts ==>
    (case j of
       CL_PosJ_frame prog us ds grp =>
           grp <> [] /\
           (~MEM (FST (CL_List_headD grp (CL_instInhabitedName, CL_instInhabitedExpr))) ctx.names /\
            FST (CL_List_headD grp (CL_instInhabitedName, CL_instInhabitedExpr)) <> CL_quotName) /\
           (?(L:(CL_ConstantVal # num) list).
              CL_nestContainer ctx (FST (CL_List_headD grp (CL_instInhabitedName, CL_instInhabitedExpr))) =
                SOME (LENGTH ds, L)) /\
           (!(p:CL_Name # CL_Expr).
              MEM p grp ==>
              (?(nI:num).
                 CL_nestInstType_CheckM ctx ops env (CL_NestCtx_hiAt ctx (LENGTH prog))
                   (<| cname := FST p ; lvls := us ; ds := ds |> : CL_NestKey) =
                   CL_Except_ok (nI, SND p))) /\
           (!(p:CL_Name # CL_Expr).
              MEM p (TL grp) ==>
              MEM (FST p)
                (CL_nestBlockOf ctx (FST (CL_List_headD grp (CL_instInhabitedName, CL_instInhabitedExpr)))))
     | _ => T)
Proof
  rpt gen_tac >> Cases_on `j` >> simp [] >>
  simp [Once CL_PosD_cases] >> metis_tac []
QED
