import FifteenHearPrefix

/-!
把灯灭记为正一，灯亮记为负一。一次提问的符号和是一。两题的相关性按四个坐标分别相乘，同盲点给三，异盲点给负一。
-/
namespace Xinghan.Marked.Listen.Hear

open Q DASFoundations

variable {q x y : State} {r i j k t u : P}
open Tree
variable {s : Rule}

def sign (v : Bool) : Int := if v then -1 else 1

def bias (t i : P) := sign (side t i)
def diff (t u i : P) := bias t i*bias u i

theorem sign_xor (a b : Bool) : sign (a ^^ b)=sign a*sign b := by
  cases a <;> cases b <;> rfl

theorem factor (q x : State) : sign (measure q x) =
    bias q.core x.core*(bias q.first x.first*(bias q.second x.second*bias q.third x.third)) := by
  simp only [measure,sign_xor,bias]

theorem exactly_one (t : P) : tri (bias t)= -1 := by cases t <;> rfl

theorem two_forms (t u : P) : tri (diff t u) = if t=u then 3 else -1 := by
  cases t <;> cases u <;> rfl

theorem single_sum (r : P) (q : State) : four r (fun x => sign (measure q x))=1 := by
  simp only [factor]
  rw [four_prod,exactly_one,exactly_one,exactly_one,exactly_one]
  rfl

theorem add_difference (a b x : State) :
    sign (measure a x)*sign (measure b x) =
      diff a.core b.core x.core*(diff a.first b.first x.first*
        (diff a.second b.second x.second*diff a.third b.third x.third)) := by
  have u (i j k l : Int) : (i*j)*(k*l)=(i*k)*(j*l) := by
    rw [Int.mul_assoc,← Int.mul_assoc j,Int.mul_comm j k,Int.mul_assoc,Int.mul_assoc]
  rw [factor,factor,u,u (bias a.first _),u (bias a.second _)]
  rfl

theorem pair_form (i j k l : P) :
    let t := tri (diff i j)*tri (diff k l)
    t=9 ∨ t= -3 ∨ t=1 := by
  rw [two_forms,two_forms]
  split <;> split <;> decide

theorem joint_sum (r : P) (a b : State) :
    -27 ≤ four r (fun x => sign (measure a x)*sign (measure b x)) := by
  simp only [add_difference]
  rw [four_prod,← Int.mul_assoc]
  rcases pair_form a.core b.core a.first b.first with h|h|h <;>
    rcases pair_form a.second b.second a.third b.third with t|t|t <;>
    rw [h,t] <;> decide

end Xinghan.Marked.Listen.Hear
