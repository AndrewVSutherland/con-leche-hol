Theory CLT3_Kernel_Install
Ancestors list option arithmetic words integer finite_map pred_set gcd string rich_list CLT_Prelude CLT3_Prelude CLT3_Kernel_CoreDefs CLT3_Kernel_Inductives_BlockInstall CLT3_Kernel_Inductives_BlockShape CLT3_Kernel_TrustAxioms CLT_Kernel_Basis_Names CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Name
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.blockCtors  ConLeche/Kernel/Install.lean:30-33 *)
Definition CL_blockCtors_def:
  CL_blockCtors (p:CL_BlockShape) =
    FLAT
      (MAP
         (\(g:CL_Name # (CL_ConstantVal # num) list).
            MAP (\(c:CL_ConstantVal # num). CL_ConstantInfo_ctorInfo (FST c) p.nP (SND c) (FST g)) (SND g))
         (CL_BlockShape_ctorGroups p))
End

(* Lean: ConLeche.blockFormers  ConLeche/Kernel/Install.lean:26-28 *)
Definition CL_blockFormers_def:
  CL_blockFormers (p:CL_BlockShape) isRec =
    MAP
      (\(x:CL_ConstantVal # num).
         let ((cv:CL_ConstantVal), i) = x in CL_ConstantInfo_indInfo cv (CL_blockCapsAt p i isRec))
      (CL_List_zipIdx (MAP (\(x:CL_MemberShape). x.declared) p.members) 0)
End

(* Lean: ConLeche.pinFootprint  ConLeche/Kernel/Install.lean:106-115 *)
Definition CL_pinFootprint_def:
  CL_pinFootprint n =
    (if MEM n CL_natOpNames \/ MEM n CL_natDivModNames then
       CL_natOpDeps n ++ [CL_natName; CL_natZeroName; CL_natSuccName] ++
         (if (n = CL_natBeqName \/ n = CL_natBleName) \/ MEM n CL_natDivModNames then
            [CL_boolName; CL_boolTrueName; CL_boolFalseName]
          else
            [])
     else
       []) ++
      (if MEM n CL_reduceOpNames then [CL_reduceElemName n] else [])
End
