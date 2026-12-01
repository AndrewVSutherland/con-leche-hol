Theory CL3_Model_Inductives_PosDerivMono_7
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Level CLT3_Kernel_Error CLT3_Kernel_Name CLT_Kernel_Expr CLT3_Kernel_Inductives_Positivity
  CLT_Kernel_Name CLT_Kernel_ExprOps CLT_Kernel_Basis_Names CLT_Kernel_Level CLT_Kernel_Env CLT3_Kernel_ExprOps
  CLT3_Kernel_CheckerBase CLT_Verify_Shift CLT_Kernel_CoreDefs CL3_Kernel_Inductives_Positivity_1
  CL3_Verify_Inductives_PosDeriv_1 CL3_Verify_Inductives_PosDeriv_2 CL3_Verify_Inductives_PosDeriv_3
  CL3_Model_Inductives_PosDerivMono_1 CL3_Model_Inductives_PosDerivMono_2 CL3_Model_Inductives_PosDerivMono_3
  CL3_Model_Inductives_PosDerivMono_4 CL3_Model_Inductives_PosDerivMono_5 CL3_Model_Inductives_PosDerivMono_6
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.posD_frame_ctors  Model_Inductives_PosDerivMono.lean:244 *)
Theorem CL_Model_posD_frame_ctors:
  !(env:CL_Env) (ops:CL_CheckerOps_CheckM) (ctx:CL_NestCtx) (j:CL_PosJ) (ts:CL_PosTree list).
    CL_PosD ops env ctx j ts ==>
    (case j of
       CL_PosJ_frame _ _ ds grp =>
           (?(ctors:(CL_ConstantVal # num) list).
              CL_groupCtors ctx (LENGTH ds) (MAP (\(x:CL_Name # CL_Expr). FST x) grp) = SOME ctors /\
              (!(x:CL_ConstantVal # num). MEM x ctors ==> CL_Name_nodup (FST x).levelParams))
     | _ => T)
Proof
  rpt gen_tac >> Cases_on `j` >> simp [] >>
  simp [Once CL_PosD_cases] >> rpt strip_tac >>
  qmatch_assum_rename_tac `CL_groupCtors _ _ _ = SOME cs` >>
  qexists_tac `cs` >> simp [] >>
  qpat_x_assum `CL_PosD _ _ _ (CL_PosJ_ctors _ _ _ _ _ _ cs) _`
    (mp_tac o MATCH_MP CL_Model_posD_ctors_nodup) >> simp []
QED
