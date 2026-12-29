import FifteenHearMatch

/-!
遇见第一盏亮灯，就知道哪组是自己的。保留本组的两次回答，另问六次，依次恢复最后一位、前两位，再补出剩下一位。
-/
namespace Xinghan.Marked.Listen.Hear

open Q DASFoundations

variable {q x y : State} {r i j k t u : P}
open Tree
variable {s : Rule}

def start (r : P) (t : P) : State := ⟨r,t,.z,.z,.z⟩
def middle (r : P) (t : P) : State := ⟨r,.z,t,.z,.z⟩
def top (r : P) : State := ⟨r,.a,.a,.a,.a⟩

def sixMore (r : P) :=
  [bar r .b,start r .a,start r .b,middle r .a,middle r .b,top r]

def series : List State → Rule
  | [] => stop
  | q::qs => fork q fun _ => series qs

theorem by_series (l : List State) (t : see x (series l)=see y (series l)) :
    ∀ u ∈ l,lamp u x=lamp u y := by
  induction l with
  | nil => simp
  | cons q l ih =>
    rw [series] at t
    have w := first t
    intro u m
    rcases List.mem_cons.mp m with rfl|v
    · exact w.1
    exact ih w.2 _ v

theorem all_eight (hx : r=x.total) (hy : r=y.total)
    (u : lamp (bar r .z) x=lamp (bar r .z) y)
    (v : lamp (bar r .a) x=lamp (bar r .a) y)
    (t : see x (series (sixMore r))=see y (series (sixMore r))) : x=y := by
  have e := by_series _ t
  have m (q : State) (h : q∈sixMore r) (w : q.total=r) :
      measure q x=measure q y := by rw [← same_group (w.trans hx),← same_group (w.trans hy),e _ h]
  have z : measure (bar r .z) x=measure (bar r .z) y := by
    rw [← same_group (q:=bar r .z) hx,← same_group (q:=bar r .z) hy,u]
  have last : x.third=y.third := by
    have w := e (bar r .b) List.mem_cons_self
    rw [bar_value hx,bar_value hy] at u v w
    exact recognized u v w
  have c := m (start r .a) (by simp [sixMore]) rfl
  have d := m (start r .b) (by simp [sixMore]) rfl
  have i : x.core=y.core := by
    unfold measure at z c d
    rw [Bool.xor_comm,Bool.xor_comm (side _ y.core)] at z c d
    exact recognized z c d
  have l := m (middle r .a) (by simp [sixMore]) rfl
  have k := m (middle r .b) (by simp [sixMore]) rfl
  have j : x.first=y.first := by
    simp only [measure,i,middle,bar,Bool.xor_right_inj] at l k z
    rw [Bool.xor_comm,Bool.xor_comm (side _ y.first)] at l k z
    exact recognized z l k
  have f := m (top r) (by simp [sixMore]) rfl
  simp only [measure,i,j,last,top,bar,Bool.xor_right_inj,Bool.xor_left_inj] at z f
  have a := paired z f
  have b := hx.symm.trans hy
  cases x; cases y
  simp_all only

end Xinghan.Marked.Listen.Hear
