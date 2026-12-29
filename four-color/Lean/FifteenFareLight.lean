import FifteenFareScaled

/-!
第零组的免费题至多帮忙分一次。第一组每道有效题都得两点。两者作为最后一组都至少要付十二点，含前缀中的两问。
-/
namespace Xinghan.Marked.Listen.Hear.Fee

open Q DASFoundations Tree

variable {x y a b c : State} {r i j k t u : P}
variable {g : Event} {s : Physical} {p q v : Probe} {l : List Probe} {n : Nat}

theorem price_zero (e : exact g s) (u : Stratum .z g) (d : 14≤cards g) : 9≤worst fee s := by
  apply Classical.byContradiction
  intro h
  let a := shape (stick bare)
  have k (z : Bool) : cards (branch g a z) ≤ (2:Int)^2 := by
    have stripe : Stratum .z (branch g a z) := fun x f =>
      u x (Bool.and_eq_true_iff.mp f).1
    have answer (x : State) (f : branch g a z x=true) : lamp a x=z :=
      of_decide_eq_true (Bool.and_eq_true_iff.mp f).2
    exact scaled (branch_use e _ z) (zero_layer stripe z answer) (by omega)
  rw [divided g a] at d
  have f := k false
  have t := k true
  have i : (2:Int)^2=4 := rfl
  omega

theorem price_one (e : exact g s) (u : Stratum .a g) (d : 14≤cards g) : 8≤worst fee s := by
  apply Classical.byContradiction
  intro h
  have f := scaled (n:=3) e (one_layer u) (by omega)
  have i : (2:Int)^3=8 := rfl
  omega

theorem price_two (e : exact g s) (u : Stratum .b g) (d : 14≤cards g) : 4≤worst fee s := by
  apply Classical.byContradiction
  intro h
  have f := scaled (n:=3) e (two_layer u) (by omega)
  have i : (2:Int)^3=8 := rfl
  omega

theorem zero_finish (h : (shape p).total=.z) (k : (shape q).total=.z)
    (a : Adj (shape p) (shape q)) (e : exact (shard .z [p,q]) s)
    (d : 14≤cards (shard .z [p,q])) : 12≤paid [p,q]+worst fee s := by
  have f := price_zero e (layer _ _) d
  simp [paid]
  rcases zero_cost h with t|t
  · rcases zero_cost k with u|u
    · rw [same_zero t,same_zero u] at a; exact (no_loop _ a).elim
    omega
  omega

theorem one_finish (h : (shape p).total=.a) (k : (shape q).total=.a)
    (e : exact (shard .a [p,q]) s) (d : 14≤cards (shard .a [p,q])) :
    12≤paid [p,q]+worst fee s := by
  have f := price_one e (layer _ _) d
  have := one_cost h
  have := one_cost k
  simp [paid]
  omega

end Xinghan.Marked.Listen.Hear.Fee
