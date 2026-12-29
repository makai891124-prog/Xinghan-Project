import FifteenWheelCensus

/-!
一列经过 0、1、2 的每种原始分配都直接展开，随后由归纳合成任意多列。
-/
namespace Xinghan.Marked.Wheel

theorem one0 (w : Word) (j : Nat) :
    column (fun l => single (l::w) j 0) =
    3*single w j 0+4*single w j 1+5*single w j 2 := by
  change 0+single w j 0+single w j 1+
      2*(single w j 0+0+single w j 2)+
      3*(single w j 1+single w j 2+0) = _
  omega

theorem one1 (w : Word) (j : Nat) :
    column (fun l => single (l::w) j 1) =
    1*single w j 0+2*single w j 1+3*single w j 2 := by
  change single w j 0+0+single w j 2+
      2*(single w j 1+single w j 2+0)+
      3*(0+0+0) = _
  omega

theorem one2 (w : Word) (j : Nat) :
    column (fun l => single (l::w) j 2) =
    0*single w j 0+1*single w j 1+1*single w j 2 := by
  change single w j 1+single w j 2+0+
      2*(0+0+0)+
      3*(0+0+0) = _
  omega

theorem one_apply (n j : Nat) :
    spread n (fun w => single w j) =
    applyN M n (single [] j 0,single [] j 1,single [] j 2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [applyN,←ih]
    simp only [spread,census,one0,one1,one2,census_total,M]
    simp only [Nat.zero_mul,Nat.one_mul,Nat.zero_add]

def look2 (w : Word) (j k : Nat) : Nat → Nat
  | 0 => double w j k 0 1
  | 1 => double w j k 0 2
  | _ => double w j k 1 2

theorem pair0 (w : Word) (j k : Nat) :
    column (fun l => look2 (l::w) j k 0) =
    2*look2 w j k 0+0*look2 w j k 1+1*look2 w j k 2 := by
  simp [column,look2,double,flow,advance,legal]
  <;> omega

theorem pair1 (w : Word) (j k : Nat) :
    column (fun l => look2 (l::w) j k 1) =
    0*look2 w j k 0+1*look2 w j k 1+0*look2 w j k 2 := by
  simp [column,look2,double,flow,advance,legal]
  <;> omega

theorem pair2 (w : Word) (j k : Nat) :
    column (fun l => look2 (l::w) j k 2) =
    1*look2 w j k 0+0*look2 w j k 1+0*look2 w j k 2 := by
  simp [column,look2,double,flow,advance,legal]
  <;> omega

theorem pair_apply (n j k : Nat) :
    spread n (fun w => look2 w j k) =
    applyN B n (look2 [] j k 0,look2 [] j k 1,look2 [] j k 2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [applyN,←ih]
    simp only [spread,census,pair0,pair1,pair2,census_total,B]
    simp only [Nat.zero_mul,Nat.one_mul,Nat.zero_add,Nat.add_zero]

theorem count_all (n : Nat) : census n fixed=tr M n := by
  have z : (applyN M n (1,0,0)).1 = census n (fun w => single w 0 0) :=
    (congrArg Prod.fst (one_apply n 0)).symm
  have o : (applyN M n (0,1,0)).2.1 = census n (fun w => single w 1 1) :=
    (congrArg (fun u => u.2.1) (one_apply n 1)).symm
  have t : (applyN M n (0,0,1)).2.2 = census n (fun w => single w 2 2) :=
    (congrArg (fun u => u.2.2) (one_apply n 2)).symm
  rw [tr,z,o,t,←census_add,←census_add];rfl

theorem count_two (n : Nat) : census n twin=tr B n := by
  have z : (applyN B n (1,0,0)).1 = census n (fun w => look2 w 0 1 0) :=
    (congrArg Prod.fst (pair_apply n 0 1)).symm
  have o : (applyN B n (0,1,0)).2.1 = census n (fun w => look2 w 0 2 1) :=
    (congrArg (fun u => u.2.1) (pair_apply n 0 2)).symm
  have t : (applyN B n (0,0,1)).2.2 = census n (fun w => look2 w 1 2 2) :=
    (congrArg (fun u => u.2.2) (pair_apply n 1 2)).symm
  rw [tr,z,o,t,←census_add,←census_add];rfl

theorem formula (n : Nat) :
    census (n+1) solo = tr M (n+1) - 2*tr B (n+1) := by
  rw [← count_all,← count_two,← subtract,Nat.add_sub_cancel]

theorem six : census 6 solo=18206 ∧ census 6 twin=199 := by
  rw [show 6=5+1 by rfl,formula,count_two]
  decide

end Xinghan.Marked.Wheel
