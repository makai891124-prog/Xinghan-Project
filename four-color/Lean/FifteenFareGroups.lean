import FifteenFarePrefix

/-!
各组保留真边费用与剩余候选数。八问以后若只容得下十六种，组长一定为三、三、二的某个排列。
-/
namespace Xinghan.Marked.Listen.Hear.Fee

open Q DASFoundations Tree

variable {x y a b c : State} {r i j k t u : P}
variable {g : Event} {s : Physical} {p q v : Probe} {l : List Probe} {n : Nat}

def pick (r : P) (l : List Probe) := l.filter fun p => decide ((shape p).total=r)
def count (r : P) (l : List Probe) := left r (tests l)
def inside (r : P) (l : List Probe) := ∀ p ∈ l, (shape p).total=r

theorem group (r : P) (l : List Probe) : inside r (pick r l) := by
  intro p m
  simp [pick] at m
  exact m.2

theorem test_pick (r : P) (l : List Probe) : keep r (tests l)=tests (pick r l) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [tests,keep,pick,List.map_cons,List.filter_cons,decide_eq_true_eq] at ih ⊢
    split <;> simp [ih]

theorem sum_three (l : List Probe) :
    count .z (pick .z l) + count .a (pick .a l) + count .b (pick .b l) = cards (dark l) := by
  change _=four .z _ + four .a _ + four .b _
  simp only [count,dark,isolated,test_pick]

theorem len_three (l : List Probe) :
    (pick .z l).length+(pick .a l).length+(pick .b l).length=l.length := by
  have e := separated (tests l)
  simp only [test_pick] at e
  simp only [tests,List.length_map] at e
  exact e

theorem paid_three (l : List Probe) :
    paid (pick .z l)+paid (pick .a l)+paid (pick .b l)=paid l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    cases h : (shape p).total <;> simp [paid,pick,h] at ih ⊢ <;> omega

theorem run (l : List Probe) (x : State) :
    dark l x=unlit (tests (pick x.total l)) x := by
  rw [dark,extracted,test_pick]

def Check (r : P) (l : List Probe) :=
  (l.length=2 ∧ 14≤count r l ∧ count r l≤16) ∨
  (l.length=3 ∧ 0≤count r l ∧ count r l≤2)

theorem narrow (a : l.length≤8) (d : cards (dark l)≤16) :
    Check .z (pick .z l) ∧ Check .a (pick .a l) ∧ Check .b (pick .b l) := by
  have f (r : P) : 0≤count r (pick r l) ∧
      ((pick r l).length<2 → 41≤count r (pick r l)) ∧
      ((pick r l).length=2 → 14≤count r (pick r l)) := by
    have w := dark_bound r (tests (pick r l))
    simp only [count,tests,List.length_map] at w ⊢
    exact w
  have i := f .z
  have j := f .a
  have k := f .b
  have m := len_three l
  have t := sum_three l
  unfold Check
  omega

end Xinghan.Marked.Listen.Hear.Fee
