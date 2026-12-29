import FifteenFloorDemand

/-!
第 1 组剩 2^n−2 人，第 2 组还有一对廉价同答时，2n 点不足。沿第 1 组问题的全灭分支归纳，允许无限制的有限提问次数。
-/
namespace Xinghan.Marked.Listen.Hear.Floor

open Q DASFoundations Tree Fee Faces

variable {g h d b c : Event} {x y z : State} {s : Physical} {p q : Probe}
variable {n m : Nat} {v w : Face} {F G : Paint} {e : Border} {l : List Border}

theorem bigger {k : Int} (u : Holds c g) (v : Pack c k) : Pack g k := by
  obtain ⟨h,i,t,a⟩ := v
  exact ⟨h,chain i u,t,a⟩

theorem no_even (e : exact g s) (i : Holds b g) (j : Holds c g)
    (u : Stratum .a b) (v : Stratum .b c) (r : PaidOnly g)
    (a : 2≤n) (t : demand n≤cards b) (p1 : Pack c 2) (q : worst fee s≤2*n) :
    False := by
  induction s generalizing g b n with
  | stop =>
    have b1 := leaf e
    have b2 := pack_big (bigger j p1)
    omega
  | fork p k ih =>
    by_cases y : n=2
    · have b1 := first_four e (by omega) r (bigger j p1)
      have b2 := sub_sum i j (separate u v)
      have b3 := pack_big p1
      have b4 := base_people a
      omega
    have n3 : 3≤n := by omega
    cases f : (shape p).total with
    | z =>
      exact ih false (less e false) (elsewhere i u (by rw [f];decide))
        (elsewhere j v (by rw [f];decide)) u (under r _ _) a t (by rw [worst] at q;omega)
    | a =>
      have h1 := next_people (use_sub i e) u t n3 f (by omega)
      have := one_cost f
      exact ih false (less e false) (follow i _ false)
        (elsewhere j v (by rw [f];decide)) (side_one u _ _) (under r _ _)
        (by omega) h1 (by rw [worst] at q;omega)
    | b =>
      have h1 := use_sub (elsewhere i u (a:=shape p) (by rw [f];decide)) (less e false)
      have := needs h1 u t n3
      have := two_cost f
      rw [worst] at q; omega

end Xinghan.Marked.Listen.Hear.Floor
