import FifteenMeanCrowd

/-!
第一问后还有四十一份记忆。第二问后至少十四份。零号与四号恰好达到十四，仍由四个三值符号和的乘积算出。
-/
namespace Xinghan.Marked.Listen.Hear.Mean

open Q DASFoundations Tree Fee Faces Floor _root_.Xinghan.Marked.Listen.Hear.Task

variable {x y z : State} {s : Physical} {p q : Probe} {d b : Table} {n m : Nat}
variable {v w : Face} {F G : Paint} {e a t r : Border} {l : List Border}
variable {g h j : Event} {U V : List Probe}

theorem field (h : fee p=1) : (shape p).total=P.b := by
  obtain ⟨e,t⟩ := Faces.one h
  rw [t]
  rfl

theorem initial (h : ∀ p∈U,fee p=1) :
    dimmed U=shard .b U := by
  induction U with
  | nil => rfl
  | cons p U ih =>
    rw [dim_cons,cons_left (field (h _ List.mem_cons_self)),ih]
    exact fun q w => h q (List.mem_cons_of_mem _ w)

theorem beginning : cards (dimmed [])=81 := first_card _

theorem after_one (i : fee p=1) : cards (dimmed [p])=41 := by
  rw [initial (by simpa using i),population]
  simp [count,Fee.tests,left,unlit,forty_one]

theorem after_two (i : fee p=1) (j : fee q=1) :
    cards (dimmed [p,q])=four .b (meet (shape p) (shape q)) := by
  rw [initial (by simp [i,j]),population]
  unfold meet
  simp [count,Fee.tests,left,unlit]

theorem at_two (i : fee p=1) (j : fee q=1) : 14≤cards (dimmed [p,q]) := by
  rw [after_two i j]
  exact fourteen ..

theorem chosen_two : cards (dimmed [wire 0,wire 4])=14 := by
  rw [after_two (by rfl) (by rfl)]
  have h := overlap .b (shape (wire 0)) (shape (wire 4))
  simp only [add_difference,four_prod,two_forms] at h
  have t : (if (shape (wire 0)).core=(shape (wire 4)).core then (3:Int) else -1) *
      ((if (shape (wire 0)).first=(shape (wire 4)).first then (3:Int) else -1) *
      ((if (shape (wire 0)).second=(shape (wire 4)).second then (3:Int) else -1) *
       (if (shape (wire 0)).third=(shape (wire 4)).third then (3:Int) else -1)))= -27 := rfl
  rw [t] at h
  omega

end Xinghan.Marked.Listen.Hear.Mean
