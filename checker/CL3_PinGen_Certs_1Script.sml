Theory CL3_PinGen_Certs_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS
  CL_T3Triple
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.PinGen.dcongr  PinGen_Certs.lean:220 *)
Theorem CL_PinGen_dcongr:
  !(c:bool) (t1:'g) (t2:'g) (e1:'g) (e2:'g). (c ==> t1 = t2) ==> (~c ==> e1 = e2) ==> (if c then t1 else e1) = (if c then t2 else e2)
Proof
  Cases >> simp []
QED

(* Aux: WellFounded.Nat.fix.go and WellFounded.Nat.fix at a constant motive (HOL has no dependent types; the InvImage proofs are erased) *)
Definition CL_WellFounded_Nat_fix_go_def:
  CL_WellFounded_Nat_fix_go (h:'a -> num) (FF:'a -> ('a -> 'b) -> 'b) 0 x = ARB /\
  CL_WellFounded_Nat_fix_go h FF (SUC f) x = FF x (\y. CL_WellFounded_Nat_fix_go h FF f y)
End
Definition CL_WellFounded_Nat_fix_def:
  CL_WellFounded_Nat_fix (h:'a -> num) (FF:'a -> ('a -> 'b) -> 'b) x = CL_WellFounded_Nat_fix_go h FF (SUC (h x)) x
End

(* Lean: ConLeche.PinGen.natFixGoCongr  PinGen_Certs.lean:228 *)
Theorem CL_PinGen_natFixGoCongr:
  !(h:'a -> num) (FF:'a -> ('a -> 'b) -> 'b). (!x (g1:'a -> 'b) g2. (!y. h y < h x ==> g1 y = g2 y) ==> FF x g1 = FF x g2) ==> !f1 x. h x < f1 ==> !f2. h x < f2 ==> CL_WellFounded_Nat_fix_go h FF f1 x = CL_WellFounded_Nat_fix_go h FF f2 x
Proof
  rpt gen_tac >> strip_tac >> Induct_on `f1`
  >- simp []
  >> rpt gen_tac >> strip_tac >> Cases_on `f2` >> simp []
  >> strip_tac >> simp [CL_WellFounded_Nat_fix_go_def]
  >> qpat_x_assum `!x g1 g2. _ ==> FF x g1 = FF x g2` match_mp_tac
  >> rpt strip_tac >> first_x_assum irule >> decide_tac
QED

(* Lean: ConLeche.PinGen.natFixUnfold  PinGen_Certs.lean:245 *)
Theorem CL_PinGen_natFixUnfold:
  !(h:'a -> num) (FF:'a -> ('a -> 'b) -> 'b). (!x (g1:'a -> 'b) g2. (!y. h y < h x ==> g1 y = g2 y) ==> FF x g1 = FF x g2) ==> !x. CL_WellFounded_Nat_fix h FF x = FF x (\y. CL_WellFounded_Nat_fix h FF y)
Proof
  rpt gen_tac >> strip_tac >> gen_tac
  >> CONV_TAC (LHS_CONV (REWR_CONV CL_WellFounded_Nat_fix_def THENC
                        REWR_CONV (CONJUNCT2 CL_WellFounded_Nat_fix_go_def)))
  >> qpat_assum `!x g1 g2. _ ==> FF x g1 = FF x g2` match_mp_tac
  >> simp [CL_WellFounded_Nat_fix_def]
  >> rpt strip_tac >> irule CL_PinGen_natFixGoCongr >> simp []
QED
