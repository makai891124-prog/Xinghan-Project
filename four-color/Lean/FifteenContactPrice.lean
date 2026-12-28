import FifteenContactLinear

/-!
五问中可以随回答改变问题。11 类等权。边缘错误数满足 15i + 27j < 3N 时，这棵树在 N 份种子上的总正确数严格超过任一预先排好的五问方案。
-/
namespace Xinghan.Marked.Contact.Fault.Tree

theorem priced (x : Kind) (T : Tree) (i j : Nat) :
    cost i j x T = cost 1 0 x T * i + cost 0 1 x T * j := by
  induction T with
  | leaf y => simp [cost]
  | node q l r h k =>
    cases m : ask x q <;> simp [cost,feeAt,m,Nat.add_mul,h,k] <;> omega

theorem cost_sum (i j : Nat) : sum (fun x => cost i j x probe) = 15*i+27*j := by
  rw [show (fun x => cost i j x probe) =
      (fun x => cost 1 0 x probe*i + cost 0 1 x probe*j) from
      funext fun x => priced x probe i j,linear]
  have n : sum (fun x => cost 1 0 x probe)=15 := by decide
  have y : sum (fun x => cost 0 1 x probe)=27 := by decide
  rw [n,y]

theorem truthful (x : Kind) : run honest x probe=x := by
  cases x with
  | one l | two l =>
    cases l with
    | none => rfl
    | some i => cases i <;> rfl
  | _ => rfl

theorem time : depth probe=5 := by decide

def errors (ss : List Tape) :=
  sum (fun x => misses (fun s => run s x probe) x ss)

theorem guarded {ss i j} (m : Marginal ss i j probe) :
    errors ss ≤ 15*i+27*j := by
  rw [← cost_sum]
  exact sum_le fun x => control ss i j x probe m (truthful x)

end Xinghan.Marked.Contact.Fault.Tree
