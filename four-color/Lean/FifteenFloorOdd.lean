import FifteenFloorEven

/-!
第 2 组再满足以下条件，就连多付一点也不够。任一单点题要么在灭的分支留下廉价同答的一对，要么在亮的分支留下三人和另一对。
-/
namespace Xinghan.Marked.Listen.Hear.Floor

open Q DASFoundations Tree Fee Faces

variable {g h d b c : Event} {x y z : State} {s : Physical} {p q : Probe}
variable {n m : Nat} {v w : Face} {F G : Paint} {e : Border} {l : List Border}

def Wall (c : Event) := Pack c 2 ∧ ∀ p, fee p=1 →
  Pack (branch c (shape p) false) 2 ∨ Tied (branch c (shape p) true)

theorem no_odd (e : exact g s) (i : Holds b g) (j : Holds c g)
    (u : Stratum .a b) (v : Stratum .b c) (r : PaidOnly g)
    (m : n≤4) (a : 2≤n) (t : demand n≤cards b) (p1 : Wall c) (q : worst fee s≤2*n+1) :
    False := by
  induction s generalizing g b n with
  | stop =>
    have b1 := leaf e
    have b2 := pack_big (bigger j p1.1)
    omega
  | fork p k ih =>
    cases f : (shape p).total with
    | z =>
      exact ih false (less e false) (elsewhere i u (by rw [f];decide))
        (elsewhere j v (by rw [f];decide)) u (under r _ _) m a t (by rw [worst] at q;omega)
    | a =>
      have n3 : 3≤n := by
        have b1 := use_sub (elsewhere j v (a:=shape p) (by rw [f];decide)) (less e false)
        have := pack_price (n:=0) b1 p1.1 (by decide)
        have := one_cost f
        rw [worst] at q; omega
      have h1 := next_people (use_sub i e) u t n3 f q
      have := one_cost f
      exact ih false (less e false) (follow i _ false)
        (elsewhere j v (by rw [f];decide)) (side_one u _ _) (under r _ _)
        (by omega) (by omega) h1 (by rw [worst] at q;omega)
    | b =>
      rw [worst] at q
      have h1 := elsewhere i u (a:=shape p) (by rw [f];decide)
      have h2 := use_sub h1 (less e false)
      have b1 : fee p=1 := by
        rcases two_cost f with f1 | f1
        · exact f1
        by_cases d : n=2
        · have := needs_two h2 u t a; omega
        have := needs h2 u t (by omega)
        omega
      rcases p1.2 p b1 with d|d
      · exact no_even (less e false) h1 (follow j _ false)
          u (stripe v _ _) (under r _ _) a t d (by omega)
      have y := ninth (use_sub (follow j _ true) (less e true)) (under (any_group v (by decide)) _ _) d
      omega

end Xinghan.Marked.Listen.Hear.Floor
