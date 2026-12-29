import FifteenFloorGroup

/-!
第 1 组一旦问满三题，余下第 2 组即使只有两条已问边也超支。若先问第 2 组第三条边，第一组与第二组混合起来仍要多出一点。
-/
namespace Xinghan.Marked.Listen.Hear.Floor

open Q DASFoundations Tree Fee Faces

variable {g h d b c : Event} {x y z : State} {s : Physical} {p q : Probe}
variable {n m : Nat} {v w : Face} {F G : Paint} {e : Border} {l : List Border}
variable {U V A : List Probe} {r : P} {k : Bool → Physical}

theorem last_two (a : exact (remain l) s) (u : l.length≤2) :
    11≤l.length+worst fee s := by
  by_cases t : l.length≤1
  · have := one_left t a; omega
  match l with
  | [x,y] =>
    have b := ninth a (any_group (only_b _) (by decide)) (double_ask x y)
    simp; omega
  | [] | [_] | _::_::_::_ => simp at u t

theorem last_three (a : exact g s) (h : PaidOnly g)
    (i : Holds (shard .a U) g) (j : Holds (remain l) g)
    (t : U.length≤2) (r : l.length=3)
    (w : 2*U.length+l.length+worst fee s≤16) : False := by
  have u : U.length=2 := by
    by_cases z : U.length<2
    · have := one_tall (use_sub i a) z
      omega
    omega
  have q : Wall (remain l) := by
    match l with
    | [x,y,z] => exact triple_ask x y z
    | [] | [_] | [_,_] | _::_::_::_::_ => simp at r
  exact no_odd (n:=4) a i j (layer _ _) (only_b _) h (by decide)
    (by decide) (second_card _ t) q (by omega)

theorem too_fast (a : exact g (fork p k)) (i : Holds (shard .a U) g)
    (j : Holds (remain l) g) (t : U.length≤2)
    (y : (shape p).total=.b) (f : 4≤fee p)
    (w : 2*U.length+l.length+worst fee (fork p k)≤16) : False := by
  have d := use_sub (elsewhere i (layer _ _) (a:=shape p) (by rw [y];decide)) (less a false)
  have b1 := one_needed d t
  have b : U.length=2 ∧ l.length=0 := by
    rw [worst] at w
    by_cases z : U.length<2
    · have := one_tall d z
      omega
    omega
  rw [List.length_eq_zero_iff.mp b.2] at j
  have z := rush (use_sub j a)
  omega

end Xinghan.Marked.Listen.Hear.Floor
