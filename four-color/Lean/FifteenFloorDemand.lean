import FifteenFloorEight

/-!
只剩第 1 组的 14 人，每道有效题至少花两点。九点内问该组第一题，亮的一边最多八人，灭的一边至少六人。再问一步至少留两人。
-/
namespace Xinghan.Marked.Listen.Hear.Floor

open Q DASFoundations Tree Fee Faces

variable {g h d b c : Event} {x y z : State} {s : Physical} {p q : Probe}
variable {n m : Nat} {v w : Face} {F G : Paint} {e : Border} {l : List Border}

def demand (n : Nat) := (2:Int)^n - 2

theorem grow (t : 2≤n) : (4:Int)≤2^n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le t
  induction m with
  | zero => decide
  | succ m ih =>
    rw [Nat.add_succ,Int.pow_succ]
    omega

theorem base_people (t : 2≤n) : 2≤demand n := by
  have := grow t
  unfold demand; omega

theorem strict (t : 3≤n) : (2:Int)^(n-1)<demand n := by
  have := grow (n:=n-1) (by omega)
  have f : (2:Int)^n=2^(n-1)*2 := by
    rw [← Int.pow_succ,show (n-1).succ=n by omega]
  unfold demand; omega

theorem needs (e : exact b s) (u : Stratum .a b)
    (l : demand n≤cards b) (t : 3≤n) : 2*n≤worst fee s := by
  apply Nat.le_of_not_gt
  intro w
  have f := scaled (n:=n-1) e (one_layer u) (by omega)
  have := strict t; omega

theorem needs_two (e : exact b s) (u : Stratum .a b)
    (l : demand n≤cards b) (t : 2≤n) : 2≤worst fee s := by
  apply Nat.le_of_not_gt
  intro w
  have f := scaled (n:=0) e (one_layer u) (by omega)
  have := base_people t
  have r : (2:Int)^0=1 := rfl
  omega

theorem next_people {k : Bool → Physical} (e : exact b (fork p k))
    (u : Stratum .a b) (l : demand n≤cards b) (t : 3≤n)
    (v : (shape p).total=.a) (w : worst fee (fork p k)≤2*n+1) :
    demand (n-1)≤cards (branch b (shape p) false) := by
  rw [worst] at w
  have := one_cost v
  have cap := scaled (n:=n-1) (less e true) (costly_sub (one_layer u) _ _) (by omega)
  rw [divided b (shape p)] at l
  have f : (2:Int)^n=2^(n-1)*2 := by
    rw [← Int.pow_succ,show (n-1).succ=n by omega]
  unfold demand at *
  omega

theorem side_one (u : Stratum .a b) (q : State) (t : Bool) : Stratum .a (branch b q t) :=
  fun x f => u x (narrowing _ _ _ x f)

theorem separate (a : Stratum .a b) (t : Stratum .b c) : Apart b c := by
  intro x i j
  have w := (a x i).symm.trans (t x j)
  cases w

theorem any_group {r : P} (i : Stratum r b) (f : r≠.z) : PaidOnly b :=
  fun x h => by rwa [i x h]

end Xinghan.Marked.Listen.Hear.Floor
