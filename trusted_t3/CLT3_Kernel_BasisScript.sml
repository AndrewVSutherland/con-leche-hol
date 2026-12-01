Theory CLT3_Kernel_Basis
Ancestors list option arithmetic words integer finite_map pred_set gcd string rich_list CLT_Prelude CLT3_Prelude CLT3_Kernel_Basis_And CLT3_Kernel_Basis_Empty CLT3_Kernel_Basis_Eq CLT3_Kernel_Basis_False CLT3_Kernel_Basis_Nat CLT3_Kernel_Basis_Quot CLT3_Kernel_Canon CLT3_Kernel_Env CLT3_Kernel_Error CLT3_Kernel_Level CLT3_Kernel_Name CLT_Kernel_Basis CLT_Kernel_Basis_Names CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Level CLT_Kernel_Name
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.BasisKind.decls  ConLeche/Kernel/Basis.lean:39-45 *)
Definition CL_BasisKind_decls_def:
  CL_BasisKind_decls CL_BasisKind_eqK = CL_eqBasis /\
  CL_BasisKind_decls CL_BasisKind_natK = CL_natBasis /\
  CL_BasisKind_decls CL_BasisKind_emptyK = CL_emptyBasis /\
  CL_BasisKind_decls CL_BasisKind_falseK = CL_falseBasis /\
  CL_BasisKind_decls CL_BasisKind_quotK = CL_quotBasis
End

(* Lean: ConLeche.quotPin  ConLeche/Kernel/Basis.lean:163-165 *)
Definition CL_quotPin_def:
  CL_quotPin k =
    CL_List_getD (CL_BasisKind_decls CL_BasisKind_quotK) (CL_QuotKind_slot k)
      (CL_ConstantInfo_axiomInfo CL_instInhabitedConstantVal)
End

(* Lean: ConLeche.quotAt  ConLeche/Kernel/Basis.lean:167-170 *)
Definition CL_quotAt_def:
  CL_quotAt k (cv:CL_ConstantVal) = CL_ConstantInfo_atLps (CL_quotPin k) cv.levelParams
End

(* Lean: ConLeche.quotPinHit  ConLeche/Kernel/Basis.lean:172-178 *)
Definition CL_quotPinHit_def:
  CL_quotPinHit k (cv:CL_ConstantVal) <=>
    (CL_Name_nodup cv.levelParams /\
     LENGTH cv.levelParams = LENGTH (CL_ConstantInfo_toConstantVal (CL_quotPin k)).levelParams) /\
    CL_ConstantVal_beqP cv
      (CL_ConstantVal_atLps (CL_ConstantInfo_toConstantVal (CL_quotPin k)) cv.levelParams)
End

(* Lean: ConLeche.quotPredsOk  ConLeche/Kernel/Basis.lean:180-192 *)
Definition CL_quotPredsOk_def:
  (CL_quotPredsOk : (CL_Name -> CL_ConstantInfo option) -> CL_QuotKind -> bool) findQ k <=>
    let hasEq = IS_SOME (findQ CL_eqName) in
    let hasQ = IS_SOME (findQ CL_quotName) in
    let hasM = IS_SOME (findQ CL_quotMkName) in
    case k of
      CL_QuotKind_type => hasEq
    | CL_QuotKind_ctor => hasQ
    | CL_QuotKind_lift => (hasEq /\ hasQ) /\ hasM
    | CL_QuotKind_ind => hasQ /\ hasM
    | CL_QuotKind_sound => (hasEq /\ hasQ) /\ hasM
End

(* Lean: ConLeche.basisNameHit  ConLeche/Kernel/Basis.lean:133-136 *)
Definition CL_basisNameHit_def:
  CL_basisNameHit block =
    FIND
      (\k. MAP (\x. CL_ConstantInfo_name x) (CL_BasisKind_decls k) = MAP (\x. CL_ConstantInfo_name x) block)
      [CL_BasisKind_eqK; CL_BasisKind_natK; CL_BasisKind_emptyK; CL_BasisKind_falseK]
End

(* Lean: ConLeche.basisNamesError  ConLeche/Kernel/Basis.lean:153-161 *)
Definition CL_basisNamesError_def:
  CL_basisNamesError (CL_Declaration_indDecl block _) =
    (case CL_basisNameHit block of
       SOME _ => CL_CheckError_invalid (CL_Str "reserved basis name: the block is not the pinned one")
     | NONE =>
           CL_CheckError_invalid
             (I (CL_Str "reserved basis name in the block of ") ++
                CL_Name_render
                  (CL_Option_getD (OPTION_MAP (\x. CL_ConstantInfo_name x) (CL_List_headQ block))
                     CL_Name_anonymous))) /\
  CL_basisNamesError (CL_Declaration_axiomDecl cv) =
    CL_CheckError_invalid (I (CL_Str "reserved basis name ") ++ CL_Name_render cv.name) /\
  CL_basisNamesError (CL_Declaration_quotDecl _ cv) =
    CL_CheckError_invalid (I (CL_Str "reserved basis name ") ++ CL_Name_render cv.name) /\
  CL_basisNamesError (CL_Declaration_defnDecl cv _ _) =
    CL_CheckError_invalid (I (CL_Str "reserved basis name ") ++ CL_Name_render cv.name) /\
  CL_basisNamesError (CL_Declaration_thmDecl cv _) =
    CL_CheckError_invalid (I (CL_Str "reserved basis name ") ++ CL_Name_render cv.name) /\
  CL_basisNamesError (CL_Declaration_opaqueDecl cv _) =
    CL_CheckError_invalid (I (CL_Str "reserved basis name ") ++ CL_Name_render cv.name)
End

(* Lean: ConLeche.constNamed?  ConLeche/Kernel/Basis.lean:101-103 *)
Definition CL_constNamedQ_def:
  CL_constNamedQ cs n = FIND (\c. CL_ConstantInfo_name c = n) cs
End

(* Lean: ConLeche.pinLinkOk  ConLeche/Kernel/Basis.lean:94-99 *)
Definition CL_pinLinkOk_def:
  CL_pinLinkOk R Rp CC Cp <=>
    MAP CL_Level_param CC = MAP (\p. CL_Level_subst Rp (MAP CL_Level_param R) (CL_Level_param p)) Cp
End

(* Lean: ConLeche.blockLinksOk  ConLeche/Kernel/Basis.lean:105-119 *)
Definition CL_blockLinksOk_def:
  CL_blockLinksOk block pins <=>
    let former = CL_Option_getD
            (OPTION_MAP (\x. (CL_ConstantInfo_toConstantVal x).levelParams) (CL_List_headQ block))
            [] in
    EVERY
      (\x.
         let (c, p) = x in
         case (c, p) of
           (CL_ConstantInfo_ctorInfo cv _ _ _, _) => cv.levelParams = former
         | (CL_ConstantInfo_recInfo cv _ _ _ _, CL_ConstantInfo_recInfo cvp _ _ _ rules) =>
               EVERY
                 (\(rl:CL_RecRule).
                    case (CL_constNamedQ block rl.ctor, CL_constNamedQ pins rl.ctor) of
                      (SOME CC, SOME Cp) =>
                          CL_pinLinkOk cv.levelParams cvp.levelParams
                            (CL_ConstantInfo_toConstantVal CC).levelParams
                            (CL_ConstantInfo_toConstantVal Cp).levelParams
                    | (_, _) => F)
                 rules
         | (_, _) => T)
      (ZIP (block, pins))
End

(* Lean: ConLeche.pinAgrees  ConLeche/Kernel/Basis.lean:81-85 *)
Definition CL_pinAgrees_def:
  (CL_pinAgrees (CL_ConstantInfo_indInfo v _) (CL_ConstantInfo_indInfo v' _) <=> CL_ConstantVal_beqP v v') /\
  (CL_pinAgrees c c' <=> CL_ConstantInfo_beqP c c')
End

(* Lean: ConLeche.pinCopyOk  ConLeche/Kernel/Basis.lean:87-92 *)
Definition CL_pinCopyOk_def:
  CL_pinCopyOk ci pin <=>
    let ps = (CL_ConstantInfo_toConstantVal ci).levelParams in
    (CL_Name_nodup ps /\ LENGTH ps = LENGTH (CL_ConstantInfo_toConstantVal pin).levelParams) /\
    CL_pinAgrees ci (CL_ConstantInfo_atLps pin ps)
End

(* Lean: ConLeche.pinListOk  ConLeche/Kernel/Basis.lean:121-123 *)
Definition CL_pinListOk_def:
  CL_pinListOk block pins <=> CL_listBeqBy CL_pinCopyOk block pins /\ CL_blockLinksOk block pins
End

(* Lean: ConLeche.basisNamesOk  ConLeche/Kernel/Basis.lean:138-151 *)
Definition CL_basisNamesOk_def:
  (CL_basisNamesOk (CL_Declaration_indDecl block _) <=>
     (case CL_basisNameHit block of
        SOME kind => CL_pinListOk block (CL_BasisKind_decls kind)
      | NONE => EVERY (\c. ~MEM (CL_ConstantInfo_name c) CL_reservedBasisNames) block)) /\
  (CL_basisNamesOk (CL_Declaration_axiomDecl cv) <=>
     cv.name = CL_quotSoundName \/ ~MEM cv.name CL_reservedBasisNames) /\
  (CL_basisNamesOk (CL_Declaration_quotDecl _ _) <=> T) /\
  (CL_basisNamesOk (CL_Declaration_defnDecl cv _ _) <=> ~MEM cv.name CL_reservedBasisNames) /\
  (CL_basisNamesOk (CL_Declaration_thmDecl cv _) <=> ~MEM cv.name CL_reservedBasisNames) /\
  (CL_basisNamesOk (CL_Declaration_opaqueDecl cv _) <=> ~MEM cv.name CL_reservedBasisNames)
End

(* Lean: ConLeche.andPinOk  ConLeche/Kernel/Basis.lean:206-214 *)
Definition CL_andPinOk_def:
  (CL_andPinOk (CL_Declaration_indDecl block nP) <=>
     ~EXISTS (\c. MEM (CL_ConstantInfo_name c) CL_andPinNames) block \/
     nP = 2 /\ CL_canonEqList block CL_andPin) /\
  (CL_andPinOk (CL_Declaration_axiomDecl cv) <=> ~MEM cv.name CL_andPinNames) /\
  (CL_andPinOk (CL_Declaration_defnDecl cv _ _) <=> ~MEM cv.name CL_andPinNames) /\
  (CL_andPinOk (CL_Declaration_thmDecl cv _) <=> ~MEM cv.name CL_andPinNames) /\
  (CL_andPinOk (CL_Declaration_opaqueDecl cv _) <=> ~MEM cv.name CL_andPinNames) /\
  (CL_andPinOk (CL_Declaration_quotDecl _ cv) <=> ~MEM cv.name CL_andPinNames)
End
