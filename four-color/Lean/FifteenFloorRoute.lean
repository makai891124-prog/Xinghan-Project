import FifteenFloorGrant

/-!
把三组接在同一棵有限树上。沿全灭路径追踪到第 0 组第二道付费题，此时恰能应用余下两组的下界。
-/
namespace Xinghan.Marked.Listen.Hear.Floor

open Q DASFoundations Tree Fee Faces

variable {g h d b c : Event} {x y z : State} {s : Physical} {p q : Probe}
variable {n m : Nat} {v w : Face} {F G : Paint} {e : Border} {l : List Border}
variable {U V A : List Probe} {r : P} {k : Bool → Physical}

theorem route (a : exact g s) (f : Holds (grant A) g)
    (i : Holds (shard .a U) g) (j : Holds (shard .b V) g)
    (t : inside .b V) (r : A.length≤1)
    (w : 3*A.length+2*U.length+paid V+worst fee s≤22) : False := by
  induction s generalizing g A U V with
  | stop =>
    have e := price_start (use_sub f a) r
    rw [worst] at e
    omega
  | fork p k ih =>
    have d := price_limit (use_sub f a) r w
    rw [worst] at w
    have y := less a false
    cases b : (shape p).total with
    | z =>
      have u := elsewhere i (layer _ _) (a:=shape p) (by rw [b];decide)
      have v := elsewhere j (layer _ _) (a:=shape p) (by rw [b];decide)
      rcases zero_cost b with z|z
      · exact ih false y (free_does f z) u v t r (by omega)
      by_cases h : (p::A).length≤1
      · have c : Holds (grant (p::A)) (branch g (shape p) false) := add_left b f
        exact ih false y c u v t h (by rw [List.length_cons];omega)
      rw [List.length_cons] at h
      exact drop_zero y u v t d (by omega)
    | a =>
      have z := elsewhere f (layer _ _) (a:=shape p) (by rw [b];decide)
      have v := elsewhere j (layer _ _) (a:=shape p) (by rw [b];decide)
      have := one_cost b
      exact ih false y z (add_left b i) v t r (by rw [List.length_cons];omega)
    | b =>
      have z := elsewhere f (layer _ _) (a:=shape p) (by rw [b];decide)
      have u := elsewhere i (layer _ _) (a:=shape p) (by rw [b];decide)
      have add : paid (p::V)=fee p+paid V := rfl
      exact ih false y z u (add_left b j) (cons_inside b t) r (by rw [add];omega)

theorem at_least (a : Exact s) : 23≤worst fee s := by
  apply Nat.le_of_not_gt
  intro w
  have k : exact (fun _ => true) s := fun x y _ _ u => to_ideal a x y u
  exact route (A:=[]) (U:=[]) (V:=[]) k (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (by simp [inside]) (by decide) (by simp [paid];omega)

end Xinghan.Marked.Listen.Hear.Floor
