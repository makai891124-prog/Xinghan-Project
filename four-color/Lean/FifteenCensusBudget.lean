import FifteenCensusHidden

/-!
同样用 81 份各一次的标准测试给每轮计价。要能在奇偶读数上普遍还原，所有轮次一共至少花 1293 问。
-/
namespace Xinghan.Marked.Listen.Hear.Census

open Faces Q Tree Mean
variable {n m k i j a b d : Nat} {l L T : List Border}
variable {P R : List (List Border)} {e : Border} {F G : Paint}
variable {t : Border} {x y : State}

def bill (P : List (List Border)) : Int := (P.map price).sum

theorem new_bill (l : List Border) (P : List (List Border)) :
    bill (l::P)=price l+bill P := by rw [bill,List.map_cons,List.sum_cons]; rfl

theorem base_cost (u : proper P) : 143*(P.length:Int)≤bill P := by
  induction P with
  | nil => exact Int.le_refl _
  | cons l P ih =>
    have s := ih (fun _ i => u _ (List.mem_cons_of_mem _ i))
    have v := floor (u _ List.mem_cons_self)
    rw [new_bill,List.length_cons,Int.natCast_add,Int.natCast_one]
    omega

theorem extra_cost (u : proper P) (a : l∈P) (v : 149≤price l) :
    143*(P.length:Int)+6≤bill P := by
  induction P with
  | nil => cases a
  | cons t P ih =>
    have q : proper P := fun _ p => u _ (List.mem_cons_of_mem _ p)
    have k := floor (u _ List.mem_cons_self)
    have g := base_cost q
    rw [new_bill,List.length_cons,Int.natCast_add,Int.natCast_one]
    rcases List.mem_cons.mp a with rfl|z
    · omega
    have := ih q z
    omega

theorem even_bill_floor (h : Reads 2 P) (u : proper P) : 1293≤bill P := by
  obtain ⟨l,a,b⟩ := exceptional u h
  have := extra_cost u a b
  have := nine_lower h
  omega

theorem units_sum (l : List Border) :
    price l=four .b (Prior.walk l) := by
  have u : Mean.minutes (Prior.halt l)=(fun x =>
      if x.total=.b then Prior.walk l x else 0) := by
    funext x
    rw [minutes,Prior.observed,saved]
  rw [price,Mean.total,u]
  simp only [all,tri,four,reduceCtorEq,ite_false,ite_true,Int.zero_add,Int.add_zero]

end Xinghan.Marked.Listen.Hear.Census
