import FifteenMeanFirst

/-!
把每个输入用掉的问数分层。要见亮的策略，只要头几次一直灭就得继续花费，前五层的人数相加给出下界。
-/
namespace Xinghan.Marked.Listen.Hear.Mean

open Q DASFoundations Tree Fee Faces Floor _root_.Xinghan.Marked.Listen.Hear.Task

variable {x y z : State} {s : Physical} {p q : Probe} {d b : Table} {n m : Nat}
variable {v w : Face} {F G : Paint} {e a t r : Border} {l : List Border}
variable {g h j : Event} {U V : List Probe}

def minutes (s : Physical) (x : State) :=
  if x.total=P.b then ((execute (fill x) s).length : Int) else 0

def total (s : Physical) := all (minutes s)

def before (s : Physical) (n : Nat) := dimmed ((track s).take n)

theorem heard : before s n x=true ↔ x.total=.b ∧ true∉(execute (fill x) s).take n := by
  simp only [before,waits,hit_by,actual,saved]
  simp

theorem still_out (k : true∈execute (fill x) s)
    (i : before s n x=true) : n<(execute (fill x) s).length := by
  apply Nat.lt_of_not_ge
  intro f
  have t := (heard.mp i).2
  rw [List.take_of_length_le f] at t
  exact t k

def meter (s : Physical) (x : State) (n : Nat) := yes (before s n x)

def first_five (s : Physical) (x : State) :=
  meter s x 0+meter s x 1+meter s x 2+meter s x 3+meter s x 4

def fiveSum (s : Physical) :=
  cards (before s 0)+cards (before s 1)+cards (before s 2)+cards (before s 3)+cards (before s 4)

theorem joined_count (s : Physical) : all (first_five s)=fiveSum s := by
  unfold first_five fiveSum meter cards
  simp only [all_add]

theorem cost_min (r : Wins s) : fiveSum s≤total s := by
  rw [← joined_count]
  apply all_step
  intro x
  have t (n : Nat) : meter s x n=0 ∨ (meter s x n=1 ∧ (n:Int)<minutes s x) := by
    cases v : before s n x with
    | false => exact .inl (by simp [meter,v,yes])
    | true =>
      have u := (heard.mp v).1
      have a := still_out (r (fill x) (by rwa [saved])) v
      exact .inr ⟨by simp [meter,v,yes],by simp [minutes,u];omega⟩
  have w : 0≤minutes s x := by unfold minutes; split <;> omega
  have := t 0;have := t 1;have := t 2;have := t 3;have := t 4
  unfold first_five
  omega

end Xinghan.Marked.Listen.Hear.Mean
