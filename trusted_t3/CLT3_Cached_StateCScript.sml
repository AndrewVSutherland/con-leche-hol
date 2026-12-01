Theory CLT3_Cached_StateC
Ancestors list option arithmetic words integer finite_map pred_set gcd string rich_list CLT_Prelude CLT3_Prelude CLT3_Cached_ExprOpsC CLT3_Kernel_Error CLT3_Kernel_FEnv CLT_Kernel_Basis_Names CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Name
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.ModeMemos  ConLeche/Cached/StateC.lean:110-122 *)
Datatype:
  CL_Cached_ModeMemos = <|
    whnfCoreC : (CL_Expr |-> CL_Expr) ;
    whnfCoreCheapC : (CL_Expr |-> CL_Expr) ;
    whnfC : (CL_Expr |-> CL_Expr) ;
    inferC : (CL_Expr |-> CL_Expr) ;
    inferIOC : (CL_Expr |-> CL_Expr) ;
    defeqC : ((CL_Expr # CL_Expr) |-> bool)
  |>
End

(* Lean: ConLeche.Cached.CState  ConLeche/Cached/StateC.lean:256-298 *)
Datatype:
  CL_Cached_CState = <|
    constTyAt : ((CL_Name # CL_Level list) |-> CL_Expr) ;
    constValAt : ((CL_Name # CL_Level list) |-> CL_Expr) ;
    ruleBodyAt : ((CL_Name # (CL_Name # CL_Level list)) |-> CL_Expr) ;
    whnfCoreC : (CL_Expr |-> CL_Expr) ;
    whnfCoreCheapC : (CL_Expr |-> CL_Expr) ;
    whnfC : (CL_Expr |-> CL_Expr) ;
    inferC : (CL_Expr |-> CL_Expr) ;
    inferIOC : (CL_Expr |-> CL_Expr) ;
    defeqC : ((CL_Expr # CL_Expr) |-> bool) ;
    lsimpC : (CL_Level |-> CL_Level) ;
    lnzC : (CL_Level |-> bool) ;
    eqvC : ((CL_Level # CL_Level) |-> bool) ;
    instC : ((CL_Expr # (CL_Expr list # num)) |-> CL_Expr) ;
    eagerMemos : CL_Cached_ModeMemos ;
    maxNatSize : num
  |>
End

(* Lean: ConLeche.Cached.constsResolveFP  ConLeche/Cached/StateC.lean:571-595 *)
Definition CL_Cached_constsResolveFP_def:
  (CL_Cached_constsResolveFP (fe:CL_FEnv) (CL_Expr_bvar _) <=> T) /\
  (CL_Cached_constsResolveFP (fe:CL_FEnv) (CL_Expr_sort _) <=> T) /\
  (CL_Cached_constsResolveFP (fe:CL_FEnv) (CL_Expr_lit (CL_Literal_natVal _)) <=>
     (IS_SOME (CL_FEnv_findQ fe CL_natName) /\ IS_SOME (CL_FEnv_findQ fe CL_natZeroName)) /\
     IS_SOME (CL_FEnv_findQ fe CL_natSuccName)) /\
  (CL_Cached_constsResolveFP (fe:CL_FEnv) (CL_Expr_lit (CL_Literal_strVal _)) <=>
     ((((((((IS_SOME (CL_FEnv_findQ fe CL_natName) /\ IS_SOME (CL_FEnv_findQ fe CL_natZeroName)) /\
            IS_SOME (CL_FEnv_findQ fe CL_natSuccName)) /\
           IS_SOME (CL_FEnv_findQ fe CL_stringName)) /\
          IS_SOME (CL_FEnv_findQ fe CL_stringOfListName)) /\
         IS_SOME (CL_FEnv_findQ fe CL_listName)) /\
        IS_SOME (CL_FEnv_findQ fe CL_listNilName)) /\
       IS_SOME (CL_FEnv_findQ fe CL_listConsName)) /\
      IS_SOME (CL_FEnv_findQ fe CL_charName)) /\
     IS_SOME (CL_FEnv_findQ fe CL_charOfNatName)) /\
  (CL_Cached_constsResolveFP (fe:CL_FEnv) (CL_Expr_const nm _) <=> IS_SOME (CL_FEnv_findQ fe nm)) /\
  (CL_Cached_constsResolveFP (fe:CL_FEnv) (CL_Expr_fvar _ ty) <=> CL_Cached_constsResolveFP fe ty) /\
  (CL_Cached_constsResolveFP (fe:CL_FEnv) (CL_Expr_app f a) <=>
     CL_Cached_constsResolveFP fe f /\ CL_Cached_constsResolveFP fe a) /\
  (CL_Cached_constsResolveFP (fe:CL_FEnv) (CL_Expr_lam ty body) <=>
     CL_Cached_constsResolveFP fe ty /\ CL_Cached_constsResolveFP fe body) /\
  (CL_Cached_constsResolveFP (fe:CL_FEnv) (CL_Expr_forallE ty body) <=>
     CL_Cached_constsResolveFP fe ty /\ CL_Cached_constsResolveFP fe body) /\
  (CL_Cached_constsResolveFP (fe:CL_FEnv) (CL_Expr_letE ty vall body) <=>
     (CL_Cached_constsResolveFP fe ty /\ CL_Cached_constsResolveFP fe vall) /\
     CL_Cached_constsResolveFP fe body) /\
  (CL_Cached_constsResolveFP (fe:CL_FEnv) (CL_Expr_proj sn _ sub) <=>
     IS_SOME (CL_FEnv_findQ fe sn) /\ CL_Cached_constsResolveFP fe sub)
End

(* Lean: ConLeche.Cached.constsResolveFC  ConLeche/Cached/StateC.lean:666-668 *)
Definition CL_Cached_constsResolveFC_def:
  CL_Cached_constsResolveFC (fe:CL_FEnv) e <=> CL_Cached_constsResolveFP fe e
End

(* Lean: ConLeche.Cached.NatBinOp  ConLeche/Cached/StateC.lean:174-178 *)
Datatype:
  CL_Cached_NatBinOp =
    CL_Cached_NatBinOp_add
  | CL_Cached_NatBinOp_sub
  | CL_Cached_NatBinOp_mul
  | CL_Cached_NatBinOp_pow
  | CL_Cached_NatBinOp_beq
  | CL_Cached_NatBinOp_ble
  | CL_Cached_NatBinOp_div
  | CL_Cached_NatBinOp_mod
  | CL_Cached_NatBinOp_gcd
  | CL_Cached_NatBinOp_land
  | CL_Cached_NatBinOp_lor
  | CL_Cached_NatBinOp_xor
  | CL_Cached_NatBinOp_shiftLeft
  | CL_Cached_NatBinOp_shiftRight
End

(* Lean: ConLeche.Cached.nameIsC  ConLeche/Cached/StateC.lean:187-188 *)
Definition CL_Cached_nameIsC_def:
  CL_Cached_nameIsC c n <=> CL_Name_hashData c = CL_Name_hashData n /\ c = n
End

(* Lean: ConLeche.Cached.NatBinOp.ofName?  ConLeche/Cached/StateC.lean:190-206 *)
Definition CL_Cached_NatBinOp_ofNameQ_def:
  CL_Cached_NatBinOp_ofNameQ c =
    if CL_Cached_nameIsC c CL_natAddName then
      SOME CL_Cached_NatBinOp_add
    else if CL_Cached_nameIsC c CL_natSubName then
      SOME CL_Cached_NatBinOp_sub
    else if CL_Cached_nameIsC c CL_natMulName then
      SOME CL_Cached_NatBinOp_mul
    else if CL_Cached_nameIsC c CL_natPowName then
      SOME CL_Cached_NatBinOp_pow
    else if CL_Cached_nameIsC c CL_natBeqName then
      SOME CL_Cached_NatBinOp_beq
    else if CL_Cached_nameIsC c CL_natBleName then
      SOME CL_Cached_NatBinOp_ble
    else if CL_Cached_nameIsC c CL_natDivName then
      SOME CL_Cached_NatBinOp_div
    else if CL_Cached_nameIsC c CL_natModName then
      SOME CL_Cached_NatBinOp_mod
    else if CL_Cached_nameIsC c CL_natGcdName then
      SOME CL_Cached_NatBinOp_gcd
    else if CL_Cached_nameIsC c CL_natLandName then
      SOME CL_Cached_NatBinOp_land
    else if CL_Cached_nameIsC c CL_natLorName then
      SOME CL_Cached_NatBinOp_lor
    else if CL_Cached_nameIsC c CL_natXorName then
      SOME CL_Cached_NatBinOp_xor
    else if CL_Cached_nameIsC c CL_natShiftLeftName then
      SOME CL_Cached_NatBinOp_shiftLeft
    else if CL_Cached_nameIsC c CL_natShiftRightName then
      SOME CL_Cached_NatBinOp_shiftRight
    else
      NONE
End

(* Lean: ConLeche.Cached.NatBinOp.result  ConLeche/Cached/StateC.lean:208-223 *)
Definition CL_Cached_NatBinOp_result_def:
  CL_Cached_NatBinOp_result CL_Cached_NatBinOp_add a b = CL_Expr_lit (CL_Literal_natVal (a + b)) /\
  CL_Cached_NatBinOp_result CL_Cached_NatBinOp_sub a b = CL_Expr_lit (CL_Literal_natVal (a - b)) /\
  CL_Cached_NatBinOp_result CL_Cached_NatBinOp_mul a b = CL_Expr_lit (CL_Literal_natVal (a * b)) /\
  CL_Cached_NatBinOp_result CL_Cached_NatBinOp_pow a b = CL_Expr_lit (CL_Literal_natVal (a ** b)) /\
  CL_Cached_NatBinOp_result CL_Cached_NatBinOp_beq a b =
    CL_Expr_const (if a = b then CL_boolTrueName else CL_boolFalseName) [] /\
  CL_Cached_NatBinOp_result CL_Cached_NatBinOp_ble a b =
    CL_Expr_const (if a <= b then CL_boolTrueName else CL_boolFalseName) [] /\
  CL_Cached_NatBinOp_result CL_Cached_NatBinOp_div a b = CL_Expr_lit (CL_Literal_natVal (a DIV b)) /\
  CL_Cached_NatBinOp_result CL_Cached_NatBinOp_mod a b = CL_Expr_lit (CL_Literal_natVal (a MOD b)) /\
  CL_Cached_NatBinOp_result CL_Cached_NatBinOp_gcd a b = CL_Expr_lit (CL_Literal_natVal (gcd a b)) /\
  CL_Cached_NatBinOp_result CL_Cached_NatBinOp_land a b = CL_Expr_lit (CL_Literal_natVal (CL_Nat_land a b)) /\
  CL_Cached_NatBinOp_result CL_Cached_NatBinOp_lor a b = CL_Expr_lit (CL_Literal_natVal (CL_Nat_lor a b)) /\
  CL_Cached_NatBinOp_result CL_Cached_NatBinOp_xor a b = CL_Expr_lit (CL_Literal_natVal (CL_Nat_xor a b)) /\
  CL_Cached_NatBinOp_result CL_Cached_NatBinOp_shiftLeft a b =
    CL_Expr_lit (CL_Literal_natVal (CL_Nat_shiftLeft a b)) /\
  CL_Cached_NatBinOp_result CL_Cached_NatBinOp_shiftRight a b =
    CL_Expr_lit (CL_Literal_natVal (CL_Nat_shiftRight a b))
End

(* Lean: ConLeche.Cached.maxNatSizeM  ConLeche/Cached/StateC.lean:317-321 *)
Definition CL_Cached_maxNatSizeM_def:
  (CL_Cached_maxNatSizeM : CL_Cached_CState -> (CL_CheckError, num # CL_Cached_CState) CL_Except) =
    CL_StateT_bind CL_StateT_get (\(s:CL_Cached_CState). CL_StateT_pure s.maxNatSize)
End

(* Lean: ConLeche.Cached.natNumeralTooBig  ConLeche/Cached/StateC.lean:156-159 *)
Definition CL_Cached_natNumeralTooBig_def:
  CL_Cached_natNumeralTooBig =
    CL_CheckError_invalid
      [CL_Char_ofNat 116;
       CL_Char_ofNat 104;
       CL_Char_ofNat 101;
       CL_Char_ofNat 32;
       CL_Char_ofNat 107;
       CL_Char_ofNat 101;
       CL_Char_ofNat 114;
       CL_Char_ofNat 110;
       CL_Char_ofNat 101;
       CL_Char_ofNat 108;
       CL_Char_ofNat 32;
       CL_Char_ofNat 114;
       CL_Char_ofNat 101;
       CL_Char_ofNat 102;
       CL_Char_ofNat 117;
       CL_Char_ofNat 115;
       CL_Char_ofNat 101;
       CL_Char_ofNat 100;
       CL_Char_ofNat 32;
       CL_Char_ofNat 97;
       CL_Char_ofNat 32;
       CL_Char_ofNat 96;
       CL_Char_ofNat 78;
       CL_Char_ofNat 97;
       CL_Char_ofNat 116;
       CL_Char_ofNat 96;
       CL_Char_ofNat 32;
       CL_Char_ofNat 110;
       CL_Char_ofNat 117;
       CL_Char_ofNat 109;
       CL_Char_ofNat 101;
       CL_Char_ofNat 114;
       CL_Char_ofNat 97;
       CL_Char_ofNat 108;
       CL_Char_ofNat 32;
       CL_Char_ofNat 98;
       CL_Char_ofNat 101;
       CL_Char_ofNat 99;
       CL_Char_ofNat 97;
       CL_Char_ofNat 117;
       CL_Char_ofNat 115;
       CL_Char_ofNat 101;
       CL_Char_ofNat 32;
       CL_Char_ofNat 105;
       CL_Char_ofNat 116;
       CL_Char_ofNat 115;
       CL_Char_ofNat 32;
       CL_Char_ofNat 115;
       CL_Char_ofNat 105;
       CL_Char_ofNat 122;
       CL_Char_ofNat 101;
       CL_Char_ofNat 32;
       CL_Char_ofNat 101;
       CL_Char_ofNat 120;
       CL_Char_ofNat 99;
       CL_Char_ofNat 101;
       CL_Char_ofNat 101;
       CL_Char_ofNat 100;
       CL_Char_ofNat 115;
       CL_Char_ofNat 32;
       CL_Char_ofNat 116;
       CL_Char_ofNat 104;
       CL_Char_ofNat 101;
       CL_Char_ofNat 32;
       CL_Char_ofNat 109;
       CL_Char_ofNat 97;
       CL_Char_ofNat 120;
       CL_Char_ofNat 105;
       CL_Char_ofNat 109;
       CL_Char_ofNat 117;
       CL_Char_ofNat 109;
       CL_Char_ofNat 59;
       CL_Char_ofNat 32;
       CL_Char_ofNat 114;
       CL_Char_ofNat 97;
       CL_Char_ofNat 105;
       CL_Char_ofNat 115;
       CL_Char_ofNat 101;
       CL_Char_ofNat 32;
       CL_Char_ofNat 105;
       CL_Char_ofNat 116;
       CL_Char_ofNat 32;
       CL_Char_ofNat 119;
       CL_Char_ofNat 105;
       CL_Char_ofNat 116;
       CL_Char_ofNat 104;
       CL_Char_ofNat 32;
       CL_Char_ofNat 45;
       CL_Char_ofNat 45;
       CL_Char_ofNat 109;
       CL_Char_ofNat 97;
       CL_Char_ofNat 120;
       CL_Char_ofNat 45;
       CL_Char_ofNat 110;
       CL_Char_ofNat 97;
       CL_Char_ofNat 116;
       CL_Char_ofNat 45;
       CL_Char_ofNat 115;
       CL_Char_ofNat 105;
       CL_Char_ofNat 122;
       CL_Char_ofNat 101]
End

(* Lean: ConLeche.Cached.natCountMax  ConLeche/Cached/StateC.lean:152-154 *)
Definition CL_Cached_natCountMax_def:
  CL_Cached_natCountMax = 4294967295
End

(* Lean: ConLeche.Cached.natCountTooBig  ConLeche/Cached/StateC.lean:161-164 *)
Definition CL_Cached_natCountTooBig_def:
  CL_Cached_natCountTooBig opp =
    CL_CheckError_invalid
      (I
         [CL_Char_ofNat 116;
          CL_Char_ofNat 104;
          CL_Char_ofNat 101;
          CL_Char_ofNat 32;
          CL_Char_ofNat 107;
          CL_Char_ofNat 101;
          CL_Char_ofNat 114;
          CL_Char_ofNat 110;
          CL_Char_ofNat 101;
          CL_Char_ofNat 108;
          CL_Char_ofNat 32;
          CL_Char_ofNat 114;
          CL_Char_ofNat 101;
          CL_Char_ofNat 102;
          CL_Char_ofNat 117;
          CL_Char_ofNat 115;
          CL_Char_ofNat 101;
          CL_Char_ofNat 100;
          CL_Char_ofNat 32;
          CL_Char_ofNat 116;
          CL_Char_ofNat 111;
          CL_Char_ofNat 32;
          CL_Char_ofNat 101;
          CL_Char_ofNat 118;
          CL_Char_ofNat 97;
          CL_Char_ofNat 108;
          CL_Char_ofNat 117;
          CL_Char_ofNat 97;
          CL_Char_ofNat 116;
          CL_Char_ofNat 101;
          CL_Char_ofNat 32;
          CL_Char_ofNat 96] ++
         I opp ++
         I
           [CL_Char_ofNat 96;
            CL_Char_ofNat 32;
            CL_Char_ofNat 98;
            CL_Char_ofNat 101;
            CL_Char_ofNat 99;
            CL_Char_ofNat 97;
            CL_Char_ofNat 117;
            CL_Char_ofNat 115;
            CL_Char_ofNat 101;
            CL_Char_ofNat 32;
            CL_Char_ofNat 105;
            CL_Char_ofNat 116;
            CL_Char_ofNat 115;
            CL_Char_ofNat 32;
            CL_Char_ofNat 115;
            CL_Char_ofNat 101;
            CL_Char_ofNat 99;
            CL_Char_ofNat 111;
            CL_Char_ofNat 110;
            CL_Char_ofNat 100;
            CL_Char_ofNat 32;
            CL_Char_ofNat 97;
            CL_Char_ofNat 114;
            CL_Char_ofNat 103;
            CL_Char_ofNat 117;
            CL_Char_ofNat 109;
            CL_Char_ofNat 101;
            CL_Char_ofNat 110;
            CL_Char_ofNat 116;
            CL_Char_ofNat 32;
            CL_Char_ofNat 100;
            CL_Char_ofNat 111;
            CL_Char_ofNat 101;
            CL_Char_ofNat 115;
            CL_Char_ofNat 32;
            CL_Char_ofNat 110;
            CL_Char_ofNat 111;
            CL_Char_ofNat 116;
            CL_Char_ofNat 32;
            CL_Char_ofNat 102;
            CL_Char_ofNat 105;
            CL_Char_ofNat 116;
            CL_Char_ofNat 32;
            CL_Char_ofNat 105;
            CL_Char_ofNat 110;
            CL_Char_ofNat 32;
            CL_Char_ofNat 97;
            CL_Char_ofNat 32;
            CL_Char_ofNat 51;
            CL_Char_ofNat 50;
            CL_Char_ofNat 45;
            CL_Char_ofNat 98;
            CL_Char_ofNat 105;
            CL_Char_ofNat 116;
            CL_Char_ofNat 32;
            CL_Char_ofNat 117;
            CL_Char_ofNat 110;
            CL_Char_ofNat 115;
            CL_Char_ofNat 105;
            CL_Char_ofNat 103;
            CL_Char_ofNat 110;
            CL_Char_ofNat 101;
            CL_Char_ofNat 100;
            CL_Char_ofNat 32;
            CL_Char_ofNat 105;
            CL_Char_ofNat 110;
            CL_Char_ofNat 116;
            CL_Char_ofNat 101;
            CL_Char_ofNat 103;
            CL_Char_ofNat 101;
            CL_Char_ofNat 114])
End

(* Lean: ConLeche.Cached.natSizeBytes  ConLeche/Cached/StateC.lean:147-150 *)
Definition CL_Cached_natSizeBytes_def:
  CL_Cached_natSizeBytes n = 8 * (CL_Nat_log2 n DIV 64 + 1)
End

(* Lean: ConLeche.Cached.natOpRefusal  ConLeche/Cached/StateC.lean:225-243 *)
Definition CL_Cached_natOpRefusal_def:
  CL_Cached_natOpRefusal maxNatSize CL_Cached_NatBinOp_pow a b =
    (if b > CL_Cached_natCountMax then
       SOME (CL_Cached_natCountTooBig (CL_Str "Nat.pow"))
     else if (a > 1 /\ b <> 0) /\ CL_Cached_natSizeBytes a > maxNatSize DIV b then
       SOME
         (CL_CheckError_invalid
            [CL_Char_ofNat 116;
             CL_Char_ofNat 104;
             CL_Char_ofNat 101;
             CL_Char_ofNat 32;
             CL_Char_ofNat 107;
             CL_Char_ofNat 101;
             CL_Char_ofNat 114;
             CL_Char_ofNat 110;
             CL_Char_ofNat 101;
             CL_Char_ofNat 108;
             CL_Char_ofNat 32;
             CL_Char_ofNat 114;
             CL_Char_ofNat 101;
             CL_Char_ofNat 102;
             CL_Char_ofNat 117;
             CL_Char_ofNat 115;
             CL_Char_ofNat 101;
             CL_Char_ofNat 100;
             CL_Char_ofNat 32;
             CL_Char_ofNat 116;
             CL_Char_ofNat 111;
             CL_Char_ofNat 32;
             CL_Char_ofNat 101;
             CL_Char_ofNat 118;
             CL_Char_ofNat 97;
             CL_Char_ofNat 108;
             CL_Char_ofNat 117;
             CL_Char_ofNat 97;
             CL_Char_ofNat 116;
             CL_Char_ofNat 101;
             CL_Char_ofNat 32;
             CL_Char_ofNat 96;
             CL_Char_ofNat 78;
             CL_Char_ofNat 97;
             CL_Char_ofNat 116;
             CL_Char_ofNat 46;
             CL_Char_ofNat 112;
             CL_Char_ofNat 111;
             CL_Char_ofNat 119;
             CL_Char_ofNat 96;
             CL_Char_ofNat 32;
             CL_Char_ofNat 98;
             CL_Char_ofNat 101;
             CL_Char_ofNat 99;
             CL_Char_ofNat 97;
             CL_Char_ofNat 117;
             CL_Char_ofNat 115;
             CL_Char_ofNat 101;
             CL_Char_ofNat 32;
             CL_Char_ofNat 116;
             CL_Char_ofNat 104;
             CL_Char_ofNat 101;
             CL_Char_ofNat 32;
             CL_Char_ofNat 114;
             CL_Char_ofNat 101;
             CL_Char_ofNat 115;
             CL_Char_ofNat 117;
             CL_Char_ofNat 108;
             CL_Char_ofNat 116;
             CL_Char_ofNat 32;
             CL_Char_ofNat 119;
             CL_Char_ofNat 111;
             CL_Char_ofNat 117;
             CL_Char_ofNat 108;
             CL_Char_ofNat 100;
             CL_Char_ofNat 32;
             CL_Char_ofNat 101;
             CL_Char_ofNat 120;
             CL_Char_ofNat 99;
             CL_Char_ofNat 101;
             CL_Char_ofNat 101;
             CL_Char_ofNat 100;
             CL_Char_ofNat 32;
             CL_Char_ofNat 116;
             CL_Char_ofNat 104;
             CL_Char_ofNat 101;
             CL_Char_ofNat 32;
             CL_Char_ofNat 109;
             CL_Char_ofNat 97;
             CL_Char_ofNat 120;
             CL_Char_ofNat 105;
             CL_Char_ofNat 109;
             CL_Char_ofNat 117;
             CL_Char_ofNat 109;
             CL_Char_ofNat 32;
             CL_Char_ofNat 110;
             CL_Char_ofNat 117;
             CL_Char_ofNat 109;
             CL_Char_ofNat 101;
             CL_Char_ofNat 114;
             CL_Char_ofNat 97;
             CL_Char_ofNat 108;
             CL_Char_ofNat 32;
             CL_Char_ofNat 115;
             CL_Char_ofNat 105;
             CL_Char_ofNat 122;
             CL_Char_ofNat 101;
             CL_Char_ofNat 59;
             CL_Char_ofNat 32;
             CL_Char_ofNat 114;
             CL_Char_ofNat 97;
             CL_Char_ofNat 105;
             CL_Char_ofNat 115;
             CL_Char_ofNat 101;
             CL_Char_ofNat 32;
             CL_Char_ofNat 105;
             CL_Char_ofNat 116;
             CL_Char_ofNat 32;
             CL_Char_ofNat 119;
             CL_Char_ofNat 105;
             CL_Char_ofNat 116;
             CL_Char_ofNat 104;
             CL_Char_ofNat 32;
             CL_Char_ofNat 45;
             CL_Char_ofNat 45;
             CL_Char_ofNat 109;
             CL_Char_ofNat 97;
             CL_Char_ofNat 120;
             CL_Char_ofNat 45;
             CL_Char_ofNat 110;
             CL_Char_ofNat 97;
             CL_Char_ofNat 116;
             CL_Char_ofNat 45;
             CL_Char_ofNat 115;
             CL_Char_ofNat 105;
             CL_Char_ofNat 122;
             CL_Char_ofNat 101])
     else
       NONE) /\
  CL_Cached_natOpRefusal maxNatSize CL_Cached_NatBinOp_shiftLeft a b =
    (if a = 0 then
       NONE
     else if b > CL_Cached_natCountMax then
       SOME (CL_Cached_natCountTooBig (CL_Str "Nat.shiftLeft"))
     else if CL_Cached_natSizeBytes a + b DIV 8 + 1 > maxNatSize then
       SOME CL_Cached_natNumeralTooBig
     else
       NONE) /\
  CL_Cached_natOpRefusal maxNatSize _ a b = NONE
End

(* Lean: ConLeche.Cached.natResultRefused  ConLeche/Cached/StateC.lean:245-254 *)
Definition CL_Cached_natResultRefused_def:
  (CL_Cached_natResultRefused maxNatSize CL_Cached_NatBinOp_add x <=>
     (case x of CL_Expr_lit (CL_Literal_natVal n) => CL_Cached_natSizeBytes n > maxNatSize | _ => F)) /\
  (CL_Cached_natResultRefused maxNatSize CL_Cached_NatBinOp_sub x <=>
     (case x of CL_Expr_lit (CL_Literal_natVal n) => CL_Cached_natSizeBytes n > maxNatSize | _ => F)) /\
  (CL_Cached_natResultRefused maxNatSize CL_Cached_NatBinOp_mul x <=>
     (case x of CL_Expr_lit (CL_Literal_natVal n) => CL_Cached_natSizeBytes n > maxNatSize | _ => F)) /\
  (CL_Cached_natResultRefused maxNatSize _ x <=> F)
End

(* Lean: ConLeche.Cached.rawNatLitC?  ConLeche/Cached/StateC.lean:72-77 *)
Definition CL_Cached_rawNatLitCQ_def:
  CL_Cached_rawNatLitCQ (CL_Expr_lit (CL_Literal_natVal n)) = SOME n /\
  CL_Cached_rawNatLitCQ (CL_Expr_const c []) = (if c = CL_natZeroName then SOME 0 else NONE) /\
  CL_Cached_rawNatLitCQ _ = NONE
End

(* Lean: ConLeche.Cached.instLevelParamsM  ConLeche/Cached/StateC.lean:368-370 *)
Definition CL_Cached_instLevelParamsM_def:
  (CL_Cached_instLevelParamsM : CL_Name list -> CL_Level list -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, CL_Expr # CL_Cached_CState) CL_Except)
    ks
    us
    e =
    CL_StateT_pure (CL_Expr_instLevelParams ks us e)
End

(* Lean: ConLeche.Cached.constValAtM  ConLeche/Cached/StateC.lean:452-467 *)
Definition CL_Cached_constValAtM_def:
  (CL_Cached_constValAtM : CL_FEnv -> CL_Name -> CL_Name -> CL_Level list -> CL_Cached_CState -> (CL_CheckError, CL_Expr # CL_Cached_CState) CL_Except)
    (fe:CL_FEnv)
    xnI
    n
    us =
    CL_StateT_bind (CL_StateT_modifyGet (\(s:CL_Cached_CState). (FLOOKUP s.constValAt (n, us), s))) (\hitQ.
    case hitQ of
      SOME i => CL_StateT_pure i
    | NONE =>
          (case CL_FEnv_findQ fe n of
             SOME (CL_ConstantInfo_defnInfo cv v _) =>
                 CL_StateT_bind (CL_Cached_instLevelParamsM cv.levelParams us v) (\i.
                 CL_StateT_bind (CL_StateT_modify
                      (\(s:CL_Cached_CState).
                         let mp = s.constValAt in
                         let s1 = (<| constTyAt := s.constTyAt ; constValAt := FEMPTY ; ruleBodyAt := s.ruleBodyAt ; whnfCoreC := s.whnfCoreC ; whnfCoreCheapC := s.whnfCoreCheapC ; whnfC := s.whnfC ; inferC := s.inferC ; inferIOC := s.inferIOC ; defeqC := s.defeqC ; lsimpC := s.lsimpC ; lnzC := s.lnzC ; eqvC := s.eqvC ; instC := s.instC ; eagerMemos := s.eagerMemos ; maxNatSize := s.maxNatSize |> : CL_Cached_CState) in
                         (<| constTyAt := s1.constTyAt ; constValAt := (mp |+ ((n, us), i)) ; ruleBodyAt := s1.ruleBodyAt ; whnfCoreC := s1.whnfCoreC ; whnfCoreCheapC := s1.whnfCoreCheapC ; whnfC := s1.whnfC ; inferC := s1.inferC ; inferIOC := s1.inferIOC ; defeqC := s1.defeqC ; lsimpC := s1.lsimpC ; lnzC := s1.lnzC ; eqvC := s1.eqvC ; instC := s1.instC ; eagerMemos := s1.eagerMemos ; maxNatSize := s1.maxNatSize |> : CL_Cached_CState))) (\xr.
                 CL_StateT_pure i))
           | _ => CL_StateT_throw (CL_CheckError_internal (CL_Str "constValAtM: not a stored definition"))))
End

(* Lean: ConLeche.Cached.mkAppNM  ConLeche/Cached/StateC.lean:357-358 *)
Definition CL_Cached_mkAppNM_def:
  (CL_Cached_mkAppNM : CL_Expr -> CL_Expr list -> CL_Cached_CState -> (CL_CheckError, CL_Expr # CL_Cached_CState) CL_Except)
    f
    args =
    CL_StateT_pure (CL_Expr_mkAppN f args)
End

(* Lean: ConLeche.Cached.inst1M  ConLeche/Cached/StateC.lean:325-328 *)
Definition CL_Cached_inst1M_def:
  (CL_Cached_inst1M : CL_Expr -> CL_Expr -> num -> CL_Cached_CState -> (CL_CheckError, CL_Expr # CL_Cached_CState) CL_Except)
    e
    v
    d =
    CL_StateT_pure (CL_Expr_instantiate1C e v d)
End

(* Lean: ConLeche.Cached.constTyAtM  ConLeche/Cached/StateC.lean:434-450 *)
Definition CL_Cached_constTyAtM_def:
  (CL_Cached_constTyAtM : CL_FEnv -> CL_Name -> CL_Name -> CL_Level list -> CL_Cached_CState -> (CL_CheckError, CL_Expr # CL_Cached_CState) CL_Except)
    (fe:CL_FEnv)
    xnI
    n
    us =
    CL_StateT_bind (CL_StateT_modifyGet (\(s:CL_Cached_CState). (FLOOKUP s.constTyAt (n, us), s))) (\hitQ.
    case hitQ of
      SOME i => CL_StateT_pure i
    | NONE =>
          (case CL_FEnv_findQ fe n of
             SOME ci =>
                 (let cv = CL_ConstantInfo_toConstantVal ci in
                  CL_StateT_bind (CL_Cached_instLevelParamsM cv.levelParams us cv.type) (\i.
                  CL_StateT_bind (CL_StateT_modify
                       (\(s:CL_Cached_CState).
                          let mp = s.constTyAt in
                          let s1 = (<| constTyAt := FEMPTY ; constValAt := s.constValAt ; ruleBodyAt := s.ruleBodyAt ; whnfCoreC := s.whnfCoreC ; whnfCoreCheapC := s.whnfCoreCheapC ; whnfC := s.whnfC ; inferC := s.inferC ; inferIOC := s.inferIOC ; defeqC := s.defeqC ; lsimpC := s.lsimpC ; lnzC := s.lnzC ; eqvC := s.eqvC ; instC := s.instC ; eagerMemos := s.eagerMemos ; maxNatSize := s.maxNatSize |> : CL_Cached_CState) in
                          (<| constTyAt := (mp |+ ((n, us), i)) ; constValAt := s1.constValAt ; ruleBodyAt := s1.ruleBodyAt ; whnfCoreC := s1.whnfCoreC ; whnfCoreCheapC := s1.whnfCoreCheapC ; whnfC := s1.whnfC ; inferC := s1.inferC ; inferIOC := s1.inferIOC ; defeqC := s1.defeqC ; lsimpC := s1.lsimpC ; lnzC := s1.lnzC ; eqvC := s1.eqvC ; instC := s1.instC ; eagerMemos := s1.eagerMemos ; maxNatSize := s1.maxNatSize |> : CL_Cached_CState))) (\xr.
                  CL_StateT_pure i)))
           | NONE => CL_StateT_throw (CL_CheckError_internal (CL_Str "constTyAtM: unknown constant"))))
End

(* Lean: ConLeche.Cached.isEquivLM  ConLeche/Cached/StateC.lean:383-420 *)
Definition CL_Cached_isEquivLM_def:
  (CL_Cached_isEquivLM : CL_Level -> CL_Level -> CL_Cached_CState -> (CL_CheckError, bool option # CL_Cached_CState) CL_Except)
    l
    r =
    if l = r then
      CL_StateT_pure (SOME T)
    else
      CL_StateT_modifyGet
        (\(s:CL_Cached_CState).
           case FLOOKUP s.eqvC (l, r) of
             SOME b => (SOME b, s)
           | NONE =>
                 (let mp = s.lsimpC in
                  let ec = s.eqvC in
                  let s1 = (<| constTyAt := s.constTyAt ; constValAt := s.constValAt ; ruleBodyAt := s.ruleBodyAt ; whnfCoreC := s.whnfCoreC ; whnfCoreCheapC := s.whnfCoreCheapC ; whnfC := s.whnfC ; inferC := s.inferC ; inferIOC := s.inferIOC ; defeqC := s.defeqC ; lsimpC := FEMPTY ; lnzC := s.lnzC ; eqvC := FEMPTY ; instC := s.instC ; eagerMemos := s.eagerMemos ; maxNatSize := s.maxNatSize |> : CL_Cached_CState) in
                  let (ls, mp1) = (case FLOOKUP mp l of
                           SOME x => (x, mp)
                         | NONE => (let x = CL_Level_simplify l in (x, mp |+ (l, x)))) in
                  let (rs, mp2) = (case FLOOKUP mp1 r of
                           SOME x => (x, mp1)
                         | NONE => (let x = CL_Level_simplify r in (x, mp1 |+ (r, x)))) in
                  if ls = rs then
                    (SOME T,
                     (<| constTyAt := s1.constTyAt ; constValAt := s1.constValAt ; ruleBodyAt := s1.ruleBodyAt ; whnfCoreC := s1.whnfCoreC ; whnfCoreCheapC := s1.whnfCoreCheapC ; whnfC := s1.whnfC ; inferC := s1.inferC ; inferIOC := s1.inferIOC ; defeqC := s1.defeqC ; lsimpC := mp2 ; lnzC := s1.lnzC ; eqvC := (ec |+ ((l, r), T)) ; instC := s1.instC ; eagerMemos := s1.eagerMemos ; maxNatSize := s1.maxNatSize |> : CL_Cached_CState))
                  else
                    case CL_Level_leqCore CL_Level_defaultFuel ls rs 0 of
                      SOME F =>
                          (SOME F,
                           (<| constTyAt := s1.constTyAt ; constValAt := s1.constValAt ; ruleBodyAt := s1.ruleBodyAt ; whnfCoreC := s1.whnfCoreC ; whnfCoreCheapC := s1.whnfCoreCheapC ; whnfC := s1.whnfC ; inferC := s1.inferC ; inferIOC := s1.inferIOC ; defeqC := s1.defeqC ; lsimpC := mp2 ; lnzC := s1.lnzC ; eqvC := (ec |+ ((l, r), F)) ; instC := s1.instC ; eagerMemos := s1.eagerMemos ; maxNatSize := s1.maxNatSize |> : CL_Cached_CState))
                    | SOME T =>
                          (case CL_Level_leqCore CL_Level_defaultFuel rs ls 0 of
                             SOME b =>
                                 (SOME b,
                                  (<| constTyAt := s1.constTyAt ; constValAt := s1.constValAt ; ruleBodyAt := s1.ruleBodyAt ; whnfCoreC := s1.whnfCoreC ; whnfCoreCheapC := s1.whnfCoreCheapC ; whnfC := s1.whnfC ; inferC := s1.inferC ; inferIOC := s1.inferIOC ; defeqC := s1.defeqC ; lsimpC := mp2 ; lnzC := s1.lnzC ; eqvC := (ec |+ ((l, r), b)) ; instC := s1.instC ; eagerMemos := s1.eagerMemos ; maxNatSize := s1.maxNatSize |> : CL_Cached_CState))
                           | NONE =>
                                 (NONE,
                                  (<| constTyAt := s1.constTyAt ; constValAt := s1.constValAt ; ruleBodyAt := s1.ruleBodyAt ; whnfCoreC := s1.whnfCoreC ; whnfCoreCheapC := s1.whnfCoreCheapC ; whnfC := s1.whnfC ; inferC := s1.inferC ; inferIOC := s1.inferIOC ; defeqC := s1.defeqC ; lsimpC := mp2 ; lnzC := s1.lnzC ; eqvC := ec ; instC := s1.instC ; eagerMemos := s1.eagerMemos ; maxNatSize := s1.maxNatSize |> : CL_Cached_CState)))
                    | NONE =>
                          (NONE,
                           (<| constTyAt := s1.constTyAt ; constValAt := s1.constValAt ; ruleBodyAt := s1.ruleBodyAt ; whnfCoreC := s1.whnfCoreC ; whnfCoreCheapC := s1.whnfCoreCheapC ; whnfC := s1.whnfC ; inferC := s1.inferC ; inferIOC := s1.inferIOC ; defeqC := s1.defeqC ; lsimpC := mp2 ; lnzC := s1.lnzC ; eqvC := ec ; instC := s1.instC ; eagerMemos := s1.eagerMemos ; maxNatSize := s1.maxNatSize |> : CL_Cached_CState))))
End

(* Lean: ConLeche.Cached.isEquivListLM  ConLeche/Cached/StateC.lean:422-430 *)
Definition CL_Cached_isEquivListLM_def:
  (CL_Cached_isEquivListLM : CL_Level list -> CL_Level list -> CL_Cached_CState -> (CL_CheckError, bool option # CL_Cached_CState) CL_Except)
    []
    [] =
    CL_StateT_pure (SOME T) /\
  (CL_Cached_isEquivListLM : CL_Level list -> CL_Level list -> CL_Cached_CState -> (CL_CheckError, bool option # CL_Cached_CState) CL_Except)
    (l :: ls)
    (r :: rs) =
    CL_StateT_bind (CL_Cached_isEquivLM l r) (\r1.
    case r1 of
      NONE => CL_StateT_pure NONE
    | SOME F => CL_StateT_pure (SOME F)
    | SOME T => CL_Cached_isEquivListLM ls rs) /\
  (CL_Cached_isEquivListLM : CL_Level list -> CL_Level list -> CL_Cached_CState -> (CL_CheckError, bool option # CL_Cached_CState) CL_Except)
    _
    _ =
    CL_StateT_pure (SOME F)
End

(* Lean: ConLeche.Cached.instListRevM  ConLeche/Cached/StateC.lean:345-349 *)
Definition CL_Cached_instListRevM_def:
  (CL_Cached_instListRevM : CL_Expr -> CL_Expr list -> num -> CL_Cached_CState -> (CL_CheckError, CL_Expr # CL_Cached_CState) CL_Except)
    e
    vs
    d =
    CL_StateT_pure (CL_Expr_instantiateRev e vs d)
End

(* Lean: ConLeche.Cached.headHintC  ConLeche/Cached/StateC.lean:45-52 *)
Definition CL_Cached_headHintC_def:
  CL_Cached_headHintC (fe:CL_FEnv) e =
    case CL_Expr_getAppFn e of
      CL_Expr_const nm _ =>
          (case CL_FEnv_findQ fe nm of
             SOME (CL_ConstantInfo_defnInfo _ _ hint) => hint
           | _ => CL_ReducibilityHint_opaque)
    | _ => CL_ReducibilityHint_opaque
End

(* Lean: ConLeche.Cached.sameConstHeadsC  ConLeche/Cached/StateC.lean:63-70 *)
Definition CL_Cached_sameConstHeadsC_def:
  (CL_Cached_sameConstHeadsC (CL_Expr_app f1 _) (CL_Expr_app f2 _) <=>
     (case (CL_Expr_getAppFn f1, CL_Expr_getAppFn f2) of
        (CL_Expr_const n1 _, CL_Expr_const n2 _) => n1 = n2
      | (_, _) => F)) /\
  (CL_Cached_sameConstHeadsC _ _ <=> F)
End

(* Lean: ConLeche.Cached.unfoldableHeadC  ConLeche/Cached/StateC.lean:54-61 *)
Definition CL_Cached_unfoldableHeadC_def:
  CL_Cached_unfoldableHeadC (fe:CL_FEnv) e <=>
    case CL_Expr_getAppFn e of
      CL_Expr_const nm us =>
          (case CL_FEnv_findQ fe nm of
             SOME (CL_ConstantInfo_defnInfo cv _ _) => LENGTH us = LENGTH cv.levelParams
           | _ => F)
    | _ => F
End

(* Lean: ConLeche.Cached.etaCtorPartialC  ConLeche/Cached/StateC.lean:88-106 *)
Definition CL_Cached_etaCtorPartialC_def:
  CL_Cached_etaCtorPartialC (fe:CL_FEnv) e =
    case CL_Expr_getAppFn e of
      CL_Expr_const c _ =>
          (case CL_FEnv_findQ fe c of
             SOME (CL_ConstantInfo_ctorInfo _ cnP cnF TT) =>
                 (if LENGTH (CL_Expr_getAppArgs e) < cnP + cnF then
                    case CL_FEnv_findQ fe TT of
                      SOME (CL_ConstantInfo_indInfo _ caps) =>
                          (case CL_FEnv_findTableQ fe TT of
                             SOME (tbl:CL_ProjTable) =>
                                 (if caps.eta /\ tbl.ctor = c then
                                    SOME (cnP + cnF - LENGTH (CL_Expr_getAppArgs e))
                                  else
                                    NONE)
                           | NONE => NONE)
                    | _ => NONE
                  else
                    NONE)
           | _ => NONE)
    | _ => NONE
End

(* Lean: ConLeche.Cached.etaCtorShapeC  ConLeche/Cached/StateC.lean:79-86 *)
Definition CL_Cached_etaCtorShapeC_def:
  CL_Cached_etaCtorShapeC (fe:CL_FEnv) e <=>
    case CL_Expr_getAppFn e of
      CL_Expr_const c _ =>
          (case CL_FEnv_findQ fe c of
             SOME (CL_ConstantInfo_ctorInfo _ cnP cnF _) => LENGTH (CL_Expr_getAppArgsC e) = cnP + cnF
           | _ => F)
    | _ => F
End

(* Lean: ConLeche.Cached.instCCapC  ConLeche/Cached/StateC.lean:302-303 *)
Definition CL_Cached_instCCapC_def:
  CL_Cached_instCCapC = 32000000
End

(* Lean: ConLeche.Cached.instListM  ConLeche/Cached/StateC.lean:330-343 *)
Definition CL_Cached_instListM_def:
  (CL_Cached_instListM : CL_Expr -> CL_Expr list -> num -> CL_Cached_CState -> (CL_CheckError, CL_Expr # CL_Cached_CState) CL_Except)
    e
    vs
    d =
    CL_StateT_modifyGet
      (\(s:CL_Cached_CState).
         if CL_Expr_bvarB e <= d then
           (e, s)
         else
           case FLOOKUP s.instC (e, (vs, d)) of
             SOME r => (r, s)
           | NONE =>
                 (let mp = s.instC in
                  let s1 = (<| constTyAt := s.constTyAt ; constValAt := s.constValAt ; ruleBodyAt := s.ruleBodyAt ; whnfCoreC := s.whnfCoreC ; whnfCoreCheapC := s.whnfCoreCheapC ; whnfC := s.whnfC ; inferC := s.inferC ; inferIOC := s.inferIOC ; defeqC := s.defeqC ; lsimpC := s.lsimpC ; lnzC := s.lnzC ; eqvC := s.eqvC ; instC := FEMPTY ; eagerMemos := s.eagerMemos ; maxNatSize := s.maxNatSize |> : CL_Cached_CState) in
                  let mp1 = (if CARD (FDOM mp) < CL_Cached_instCCapC then mp else FEMPTY) in
                  let r = CL_Expr_instantiateListC e vs d in
                  (r,
                   (<| constTyAt := s1.constTyAt ; constValAt := s1.constValAt ; ruleBodyAt := s1.ruleBodyAt ; whnfCoreC := s1.whnfCoreC ; whnfCoreCheapC := s1.whnfCoreCheapC ; whnfC := s1.whnfC ; inferC := s1.inferC ; inferIOC := s1.inferIOC ; defeqC := s1.defeqC ; lsimpC := s1.lsimpC ; lnzC := s1.lnzC ; eqvC := s1.eqvC ; instC := (mp1 |+ ((e, (vs, d)), r)) ; eagerMemos := s1.eagerMemos ; maxNatSize := s1.maxNatSize |> : CL_Cached_CState))))
End

(* Lean: ConLeche.Cached.piResidualM  ConLeche/Cached/StateC.lean:364-366 *)
Definition CL_Cached_piResidualM_def:
  (CL_Cached_piResidualM : CL_Expr -> CL_Expr list -> CL_Cached_CState -> (CL_CheckError, CL_Expr option # CL_Cached_CState) CL_Except)
    e
    args =
    CL_StateT_pure (CL_Expr_piResidual e args)
End

(* Lean: ConLeche.Cached.instSpineM  ConLeche/Cached/StateC.lean:360-362 *)
Definition CL_Cached_instSpineM_def:
  (CL_Cached_instSpineM : CL_Expr list -> num -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, CL_Expr # CL_Cached_CState) CL_Except)
    args
    t
    e =
    CL_StateT_pure (CL_Expr_instSpineC args t e)
End

(* Lean: ConLeche.Cached.ruleBodyAtM  ConLeche/Cached/StateC.lean:469-490 *)
Definition CL_Cached_ruleBodyAtM_def:
  (CL_Cached_ruleBodyAtM : CL_FEnv -> CL_Name -> CL_Name -> CL_Name -> CL_Name -> CL_Level list -> CL_Cached_CState -> (CL_CheckError, CL_Expr # CL_Cached_CState) CL_Except)
    (fe:CL_FEnv)
    xcI
    xjI
    c
    j
    us =
    CL_StateT_bind (CL_StateT_modifyGet (\(s:CL_Cached_CState). (FLOOKUP s.ruleBodyAt (c, (j, us)), s))) (\hitQ.
    case hitQ of
      SOME i => CL_StateT_pure i
    | NONE =>
          (case CL_FEnv_findQ fe c of
             SOME (CL_ConstantInfo_recInfo cv _ rP _ rules) =>
                 (case FIND (\(r':CL_RecRule). r'.ctor = j) rules of
                    SOME (rl:CL_RecRule) =>
                        CL_StateT_bind (CL_Cached_instLevelParamsM cv.levelParams us
                             (CL_Expr_lamBody (rP + rl.nfields) rl.rhs)) (\i.
                        CL_StateT_bind (CL_StateT_modify
                             (\(s:CL_Cached_CState).
                                let mp = s.ruleBodyAt in
                                let s1 = (<| constTyAt := s.constTyAt ; constValAt := s.constValAt ; ruleBodyAt := FEMPTY ; whnfCoreC := s.whnfCoreC ; whnfCoreCheapC := s.whnfCoreCheapC ; whnfC := s.whnfC ; inferC := s.inferC ; inferIOC := s.inferIOC ; defeqC := s.defeqC ; lsimpC := s.lsimpC ; lnzC := s.lnzC ; eqvC := s.eqvC ; instC := s.instC ; eagerMemos := s.eagerMemos ; maxNatSize := s.maxNatSize |> : CL_Cached_CState) in
                                (<| constTyAt := s1.constTyAt ; constValAt := s1.constValAt ; ruleBodyAt := (mp |+ ((c, (j, us)), i)) ; whnfCoreC := s1.whnfCoreC ; whnfCoreCheapC := s1.whnfCoreCheapC ; whnfC := s1.whnfC ; inferC := s1.inferC ; inferIOC := s1.inferIOC ; defeqC := s1.defeqC ; lsimpC := s1.lsimpC ; lnzC := s1.lnzC ; eqvC := s1.eqvC ; instC := s1.instC ; eagerMemos := s1.eagerMemos ; maxNatSize := s1.maxNatSize |> : CL_Cached_CState))) (\xr.
                        CL_StateT_pure i))
                  | NONE =>
                        CL_StateT_throw
                          (CL_CheckError_internal (CL_Str "ruleBodyAtM: no rule for constructor")))
           | _ => CL_StateT_throw (CL_CheckError_internal (CL_Str "ruleBodyAtM: not a stored recursor"))))
End

(* Lean: ConLeche.Cached.substLevelTreesM  ConLeche/Cached/StateC.lean:379-381 *)
Definition CL_Cached_substLevelTreesM_def:
  (CL_Cached_substLevelTreesM : CL_Name list -> CL_Level list -> CL_Level list -> CL_Cached_CState -> (CL_CheckError, CL_Level list # CL_Cached_CState) CL_Except)
    ks
    us
    ls =
    CL_StateT_pure (MAP (CL_Level_subst ks us) ls)
End

(* Lean: ConLeche.Cached.abstractRangeM  ConLeche/Cached/StateC.lean:354-355 *)
Definition CL_Cached_abstractRangeM_def:
  (CL_Cached_abstractRangeM : CL_Expr -> num -> num -> CL_Cached_CState -> (CL_CheckError, CL_Expr # CL_Cached_CState) CL_Except)
    e
    d
    k =
    CL_StateT_pure (CL_Expr_abstractRangeC e d k 0)
End

(* Lean: ConLeche.Cached.CState.modeMemos  ConLeche/Cached/StateC.lean:503-505 *)
Definition CL_Cached_CState_modeMemos_def:
  CL_Cached_CState_modeMemos (s:CL_Cached_CState) =
    (<| whnfCoreC := s.whnfCoreC ; whnfCoreCheapC := s.whnfCoreCheapC ; whnfC := s.whnfC ; inferC := s.inferC ; inferIOC := s.inferIOC ; defeqC := s.defeqC |> : CL_Cached_ModeMemos)
End

(* Lean: ConLeche.Cached.CState.enterEager  ConLeche/Cached/StateC.lean:507-519 *)
Definition CL_Cached_CState_enterEager_def:
  CL_Cached_CState_enterEager eager (s:CL_Cached_CState) =
    if eager then
      (NONE, s)
    else
      (SOME (CL_Cached_CState_modeMemos s),
       (<| constTyAt := s.constTyAt ; constValAt := s.constValAt ; ruleBodyAt := s.ruleBodyAt ; whnfCoreC := s.eagerMemos.whnfCoreC ; whnfCoreCheapC := s.eagerMemos.whnfCoreCheapC ; whnfC := s.eagerMemos.whnfC ; inferC := s.eagerMemos.inferC ; inferIOC := s.eagerMemos.inferIOC ; defeqC := s.eagerMemos.defeqC ; lsimpC := s.lsimpC ; lnzC := s.lnzC ; eqvC := s.eqvC ; instC := s.instC ; eagerMemos := (<| whnfCoreC := FEMPTY ; whnfCoreCheapC := FEMPTY ; whnfC := FEMPTY ; inferC := FEMPTY ; inferIOC := FEMPTY ; defeqC := FEMPTY |> : CL_Cached_ModeMemos) ; maxNatSize := s.maxNatSize |> : CL_Cached_CState))
End

(* Lean: ConLeche.Cached.CState.leaveEager  ConLeche/Cached/StateC.lean:521-531 *)
Definition CL_Cached_CState_leaveEager_def:
  CL_Cached_CState_leaveEager (s:CL_Cached_CState) NONE = s /\
  CL_Cached_CState_leaveEager (s:CL_Cached_CState) (SOME (saved:CL_Cached_ModeMemos)) =
    (<| constTyAt := s.constTyAt ; constValAt := s.constValAt ; ruleBodyAt := s.ruleBodyAt ; whnfCoreC := saved.whnfCoreC ; whnfCoreCheapC := saved.whnfCoreCheapC ; whnfC := saved.whnfC ; inferC := saved.inferC ; inferIOC := saved.inferIOC ; defeqC := saved.defeqC ; lsimpC := s.lsimpC ; lnzC := s.lnzC ; eqvC := s.eqvC ; instC := s.instC ; eagerMemos := CL_Cached_CState_modeMemos s ; maxNatSize := s.maxNatSize |> : CL_Cached_CState)
End

(* Lean: ConLeche.Cached.withEagerMemos  ConLeche/Cached/StateC.lean:533-551 *)
Definition CL_Cached_withEagerMemos_def:
  CL_Cached_withEagerMemos eager
    (x:CL_Cached_CState -> (CL_CheckError, 'alpha # CL_Cached_CState) CL_Except) =
    CL_StateT_bind (CL_StateT_modifyGet (CL_Cached_CState_enterEager eager)) (\(saved:CL_Cached_ModeMemos option).
    CL_StateT_bind x (\r.
    CL_StateT_bind (CL_StateT_modify (\(x1:CL_Cached_CState). CL_Cached_CState_leaveEager x1 saved)) (\xr.
    CL_StateT_pure r)))
End

(* Lean: ConLeche.Cached.peelFuel  ConLeche/Cached/StateC.lean:309-313 *)
Definition CL_Cached_peelFuel_def:
  CL_Cached_peelFuel = 16777216
End

(* Lean: ConLeche.Cached.peelFuelM  ConLeche/Cached/StateC.lean:315-315 *)
Definition CL_Cached_peelFuelM_def:
  (CL_Cached_peelFuelM : CL_Cached_CState -> (CL_CheckError, num # CL_Cached_CState) CL_Except) =
    CL_StateT_pure CL_Cached_peelFuel
End

(* Lean: ConLeche.Cached.abstract1M  ConLeche/Cached/StateC.lean:351-352 *)
Definition CL_Cached_abstract1M_def:
  (CL_Cached_abstract1M : CL_Expr -> num -> CL_Cached_CState -> (CL_CheckError, CL_Expr # CL_Cached_CState) CL_Except)
    e
    d =
    CL_StateT_pure (CL_Expr_abstract1C e d 0)
End

(* Lean: ConLeche.Cached.CState.flushed  ConLeche/Cached/StateC.lean:492-499 *)
Definition CL_Cached_CState_flushed_def:
  CL_Cached_CState_flushed (s:CL_Cached_CState) =
    (<| constTyAt := FEMPTY ; constValAt := FEMPTY ; ruleBodyAt := FEMPTY ; whnfCoreC := FEMPTY ; whnfCoreCheapC := FEMPTY ; whnfC := FEMPTY ; inferC := FEMPTY ; inferIOC := FEMPTY ; defeqC := FEMPTY ; lsimpC := s.lsimpC ; lnzC := s.lnzC ; eqvC := s.eqvC ; instC := FEMPTY ; eagerMemos := (<| whnfCoreC := FEMPTY ; whnfCoreCheapC := FEMPTY ; whnfC := FEMPTY ; inferC := FEMPTY ; inferIOC := FEMPTY ; defeqC := FEMPTY |> : CL_Cached_ModeMemos) ; maxNatSize := s.maxNatSize |> : CL_Cached_CState)
End

(* Lean: ConLeche.Cached.flushC  ConLeche/Cached/StateC.lean:501-501 *)
Definition CL_Cached_flushC_def:
  (CL_Cached_flushC : CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except) =
    CL_StateT_modify (\(x:CL_Cached_CState). CL_Cached_CState_flushed x)
End
