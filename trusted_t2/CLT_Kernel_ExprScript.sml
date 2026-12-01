Theory CLT_Kernel_Expr
Ancestors list option arithmetic words integer finite_map gcd string CLT_Prelude CLT_Kernel_MixHash CLT_Kernel_Name CLT_Kernel_NatHash
Libs intLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Literal  ConLeche/Kernel/Expr.lean:137-141 *)
Datatype:
  CL_Literal =
    CL_Literal_natVal num
  | CL_Literal_strVal CL_String
End

(* Lean: ConLeche.natHashWordBound  ConLeche/Kernel/Expr.lean:178-185 *)
Definition CL_natHashWordBound_def:
  CL_natHashWordBound = 18446744073709551616
End

(* Lean: ConLeche.satRange  ConLeche/Kernel/Expr.lean:268-270 *)
Definition CL_satRange_def:
  CL_satRange = 32767
End

(* Lean: ConLeche.packData  ConLeche/Kernel/Expr.lean:272-277 *)
Definition CL_packData_def:
  CL_packData (h:word64) (b:word64) (f:word64) lp =
    h * 4294967296w + b * 65536w + f * 2w + (if lp then 1w else 0w)
End

(* Lean: ConLeche.hashOfData  ConLeche/Kernel/Expr.lean:279-280 *)
Definition CL_hashOfData_def:
  CL_hashOfData (w:word64) = word_div w 4294967296w
End

(* Lean: ConLeche.bvarOfData  ConLeche/Kernel/Expr.lean:282-283 *)
Definition CL_bvarOfData_def:
  CL_bvarOfData (w:word64) = word_mod (word_div w 65536w) 32768w
End

(* Lean: ConLeche.fvarOfData  ConLeche/Kernel/Expr.lean:285-286 *)
Definition CL_fvarOfData_def:
  CL_fvarOfData (w:word64) = word_mod (word_div w 2w) 32768w
End

(* Lean: ConLeche.lpOfData  ConLeche/Kernel/Expr.lean:288-289 *)
Definition CL_lpOfData_def:
  CL_lpOfData (w:word64) <=> word_mod w 2w = 1w
End

(* Lean: ConLeche.hash32  ConLeche/Kernel/Expr.lean:291-292 *)
Definition CL_hash32_def:
  CL_hash32 (w:word64) = word_mod w 4294967296w
End

(* Lean: ConLeche.satSucc  ConLeche/Kernel/Expr.lean:300-301 *)
Definition CL_satSucc_def:
  CL_satSucc n = (n2w (MIN (n + 1) CL_satRange) : word64)
End

(* Lean: ConLeche.satPred  ConLeche/Kernel/Expr.lean:303-307 *)
Definition CL_satPred_def:
  CL_satPred (x:word64) = if x = 32767w then 32767w else if x = 0w then 0w else x - 1w
End

(* Lean: ConLeche.mix32  ConLeche/Kernel/Expr.lean:294-298 *)
Definition CL_mix32_def:
  CL_mix32 (h:word64) (k:word64) = (w2w (CL_mixHash32 (w2w h : word32) (w2w k : word32)) : word64)
End

(* Lean: ConLeche.Level  ConLeche/Kernel/Expr.lean:28-47 *)
Datatype:
  CL_Level =
    CL_Level_zero
  | CL_Level_succ CL_Level
  | CL_Level_max CL_Level CL_Level
  | CL_Level_imax CL_Level CL_Level
  | CL_Level_param CL_Name
End

(* Lean: ConLeche.levelHasParam  ConLeche/Kernel/Expr.lean:212-220 *)
Definition CL_levelHasParam_def:
  (CL_levelHasParam CL_Level_zero <=> F) /\
  (CL_levelHasParam (CL_Level_param _) <=> T) /\
  (CL_levelHasParam (CL_Level_succ u) <=> CL_levelHasParam u) /\
  (CL_levelHasParam (CL_Level_max u v) <=> CL_levelHasParam u \/ CL_levelHasParam v) /\
  (CL_levelHasParam (CL_Level_imax u v) <=> CL_levelHasParam u \/ CL_levelHasParam v)
End

(* Lean: ConLeche.levelsHaveParam  ConLeche/Kernel/Expr.lean:222-225 *)
Definition CL_levelsHaveParam_def:
  (CL_levelsHaveParam [] <=> F) /\
  (CL_levelsHaveParam (u :: us) <=> CL_levelHasParam u \/ CL_levelsHaveParam us)
End

(* Lean: ConLeche.Expr  ConLeche/Kernel/Expr.lean:376-504 *)
Datatype:
  CL_Expr =
    CL_Expr_bvar num
  | CL_Expr_fvar num CL_Expr
  | CL_Expr_sort CL_Level
  | CL_Expr_const CL_Name (CL_Level list)
  | CL_Expr_app CL_Expr CL_Expr
  | CL_Expr_lam CL_Expr CL_Expr
  | CL_Expr_forallE CL_Expr CL_Expr
  | CL_Expr_letE CL_Expr CL_Expr CL_Expr
  | CL_Expr_lit CL_Literal
  | CL_Expr_proj CL_Name num CL_Expr
End

(* Lean: ConLeche.instInhabitedExpr  ConLeche/Kernel/Expr.lean:504-504 *)
Definition CL_instInhabitedExpr_def:
  CL_instInhabitedExpr = CL_Expr_bvar 0
End

(* Lean: ConLeche.Level.hashData  ConLeche/Kernel/Expr.lean:28-47 *)
Definition CL_Level_hashData_def:
  CL_Level_hashData CL_Level_zero = 1w /\
  CL_Level_hashData (CL_Level_succ u) = CL_mixHash 3w (CL_Level_hashData u) /\
  CL_Level_hashData (CL_Level_max u v) =
    CL_mixHash 5w (CL_mixHash (CL_Level_hashData u) (CL_Level_hashData v)) /\
  CL_Level_hashData (CL_Level_imax u v) =
    CL_mixHash 7w (CL_mixHash (CL_Level_hashData u) (CL_Level_hashData v)) /\
  CL_Level_hashData (CL_Level_param n) = CL_mixHash 11w (CL_Name_hashData n)
End

(* Lean: ConLeche.levelHash  ConLeche/Kernel/Expr.lean:227-229 *)
Definition CL_levelHash_def:
  CL_levelHash u = CL_Level_hashData u
End

(* Lean: ConLeche.levelsHash  ConLeche/Kernel/Expr.lean:231-234 *)
Definition CL_levelsHash_def:
  CL_levelsHash [] = 13w /\
  CL_levelsHash (u :: us) = CL_mixHash (CL_levelHash u) (CL_levelsHash us)
End

(* Lean: ConLeche.Level.beq  ConLeche/Kernel/Expr.lean:127-128 *)
Definition CL_Level_beq_def:
  CL_Level_beq (a:CL_Level) (b:CL_Level) <=> a = b
End

(* Lean: ConLeche.Expr.beq  ConLeche/Kernel/Expr.lean:1332-1336 *)
Definition CL_Expr_beq_def:
  CL_Expr_beq (a:CL_Expr) (b:CL_Expr) <=> a = b
End

(* Lean: ConLeche.natHash  ConLeche/Kernel/Expr.lean:187-202 *)
Definition CL_natHash_def:
  CL_natHash n = if n < CL_natHashWordBound then (n2w n : word64) else CL_natBigHash n
End

(* Lean: ConLeche.Literal.hash  ConLeche/Kernel/Expr.lean:204-208 *)
Definition CL_Literal_hash_def:
  CL_Literal_hash (CL_Literal_natVal n) = CL_natHash n /\
  CL_Literal_hash (CL_Literal_strVal s) = CL_String_hash s
End

(* Lean: ConLeche.Expr.data  ConLeche/Kernel/Expr.lean:376-504 *)
Definition CL_Expr_data_def:
  CL_Expr_data (CL_Expr_bvar i) =
    CL_packData (CL_hash32 (CL_mixHash 3w (n2w i : word64))) (CL_satSucc i) 0w F /\
  CL_Expr_data (CL_Expr_fvar idx ty) =
    CL_packData
      (CL_hash32 (CL_mix32 (CL_hash32 (CL_mixHash 5w (n2w idx : word64))) (CL_hashOfData (CL_Expr_data ty))))
      0w
      (CL_satSucc idx)
      (CL_lpOfData (CL_Expr_data ty)) /\
  CL_Expr_data (CL_Expr_sort u) =
    CL_packData (CL_hash32 (CL_mixHash 7w (CL_levelHash u))) 0w 0w (CL_levelHasParam u) /\
  CL_Expr_data (CL_Expr_const n us) =
    CL_packData (CL_hash32 (CL_mixHash 11w (CL_mixHash (CL_Name_hashData n) (CL_levelsHash us)))) 0w 0w
      (CL_levelsHaveParam us) /\
  CL_Expr_data (CL_Expr_app f a) =
    CL_packData (CL_hash32 (CL_mix32 (CL_hashOfData (CL_Expr_data f)) (CL_hashOfData (CL_Expr_data a))))
      (CL_UInt64_max (CL_bvarOfData (CL_Expr_data f)) (CL_bvarOfData (CL_Expr_data a)))
      (CL_UInt64_max (CL_fvarOfData (CL_Expr_data f)) (CL_fvarOfData (CL_Expr_data a)))
      (CL_lpOfData (CL_Expr_data f) \/ CL_lpOfData (CL_Expr_data a)) /\
  CL_Expr_data (CL_Expr_lam ty b) =
    CL_packData
      (CL_hash32 (CL_mix32 (CL_mix32 29w (CL_hashOfData (CL_Expr_data ty))) (CL_hashOfData (CL_Expr_data b))))
      (CL_UInt64_max (CL_bvarOfData (CL_Expr_data ty)) (CL_satPred (CL_bvarOfData (CL_Expr_data b))))
      (CL_UInt64_max (CL_fvarOfData (CL_Expr_data ty)) (CL_fvarOfData (CL_Expr_data b)))
      (CL_lpOfData (CL_Expr_data ty) \/ CL_lpOfData (CL_Expr_data b)) /\
  CL_Expr_data (CL_Expr_forallE ty b) =
    CL_packData
      (CL_hash32 (CL_mix32 (CL_mix32 31w (CL_hashOfData (CL_Expr_data ty))) (CL_hashOfData (CL_Expr_data b))))
      (CL_UInt64_max (CL_bvarOfData (CL_Expr_data ty)) (CL_satPred (CL_bvarOfData (CL_Expr_data b))))
      (CL_UInt64_max (CL_fvarOfData (CL_Expr_data ty)) (CL_fvarOfData (CL_Expr_data b)))
      (CL_lpOfData (CL_Expr_data ty) \/ CL_lpOfData (CL_Expr_data b)) /\
  CL_Expr_data (CL_Expr_letE ty v b) =
    CL_packData
      (CL_hash32
         (CL_mix32
            (CL_mix32 (CL_mix32 37w (CL_hashOfData (CL_Expr_data ty))) (CL_hashOfData (CL_Expr_data v)))
            (CL_hashOfData (CL_Expr_data b))))
      (CL_UInt64_max (CL_UInt64_max (CL_bvarOfData (CL_Expr_data ty)) (CL_bvarOfData (CL_Expr_data v)))
         (CL_satPred (CL_bvarOfData (CL_Expr_data b))))
      (CL_UInt64_max (CL_UInt64_max (CL_fvarOfData (CL_Expr_data ty)) (CL_fvarOfData (CL_Expr_data v)))
         (CL_fvarOfData (CL_Expr_data b)))
      ((CL_lpOfData (CL_Expr_data ty) \/ CL_lpOfData (CL_Expr_data v)) \/ CL_lpOfData (CL_Expr_data b)) /\
  CL_Expr_data (CL_Expr_lit l) = CL_packData (CL_hash32 (CL_mixHash 31w (CL_Literal_hash l))) 0w 0w F /\
  CL_Expr_data (CL_Expr_proj s i e) =
    CL_packData
      (CL_hash32
         (CL_mix32 (CL_hash32 (CL_mixHash (CL_mixHash 23w (CL_Name_hashData s)) (n2w i : word64)))
            (CL_hashOfData (CL_Expr_data e))))
      (CL_bvarOfData (CL_Expr_data e))
      (CL_fvarOfData (CL_Expr_data e))
      (CL_lpOfData (CL_Expr_data e))
End

(* Lean: ConLeche.Expr.hash  ConLeche/Kernel/Expr.lean:518-522 *)
Definition CL_Expr_hash_def:
  CL_Expr_hash e = CL_hashOfData (CL_Expr_data e)
End

(* Lean: ConLeche.Expr.bvarBRaw  ConLeche/Kernel/Expr.lean:528-529 *)
Definition CL_Expr_bvarBRaw_def:
  CL_Expr_bvarBRaw e = w2n (CL_bvarOfData (CL_Expr_data e))
End
