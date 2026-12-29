import FifteenFloorDrop

/-!
先免费告知第 0 组那道唯一的零点题回答为灭。它再被问多少次都不影响。未满两道付费题以前，已用下界与余下费用相加，至少十五点。
-/
namespace Xinghan.Marked.Listen.Hear.Floor

open Q DASFoundations Tree Fee Faces

variable {g h d b c : Event} {x y z : State} {s : Physical} {p q : Probe}
variable {n m : Nat} {v w : Face} {F G : Paint} {e : Border} {l : List Border}
variable {U V A : List Probe} {r : P} {k : Bool → Physical}

def grant (A : List Probe) := shard .z (A++[stick bare])

theorem granted (x : State) (u : grant A x=true) : lamp (shape (stick bare)) x=false := by
  have a : (shape (stick bare)).total=.z := rfl
  induction A with
  | nil =>
    rw [grant,List.nil_append,cons_left a] at u
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp u).2
  | cons p A ih =>
    apply ih
    simp only [grant,shard,Fee.tests,List.cons_append,List.map_cons,unlit,Bool.and_eq_true] at *
    exact ⟨u.1,u.2.2⟩

theorem three_cost (A : List Probe) : Costly 3 (grant A) :=
  zero_layer (layer _ _) false granted

theorem price_start (a : exact (grant A) s) (t : A.length≤1) :
    15≤3*A.length+worst fee s := by
  apply Nat.le_of_not_gt
  intro f
  by_cases b : A.length=0
  · have y := scaled (n:=5) a (three_cost _) (by omega)
    have f1 : 41≤cards (grant A) := small_card _ (by simp [b])
    have m : (2:Int)^5=32 := rfl
    omega
  have y := scaled (n:=3) a (three_cost _) (by omega)
  have f1 : 14≤cards (grant A) := second_card _ (by simp;omega)
  have m : (2:Int)^3=8 := rfl
  omega

theorem price_limit (a : exact (grant A) s) (t : A.length≤1)
    (w : 3*A.length+2*U.length+paid V+worst fee s≤22) :
    2*U.length+paid V≤7 := by
  have := price_start a t
  omega

theorem free_does (i : Holds (grant A) g) (w : fee p=0) :
    Holds (grant A) (branch g (shape p) false) := by
  rw [same_zero w]
  exact follows i granted

end Xinghan.Marked.Listen.Hear.Floor
