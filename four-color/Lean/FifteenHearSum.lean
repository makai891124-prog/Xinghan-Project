import FifteenHearTree

/-!
对三个取值求和，沿四个彼此独立的乘法指数分配。以下用整数符号和来计数，不列出决策树或 243 份编号。
-/
namespace Xinghan.Marked.Listen.Hear

open Q DASFoundations

variable {q x y : State} {r i j k t u : P}
open Tree
variable {s : Rule}

abbrev Fn := State → Int
def tri (f : P → Int) := f .z+f .a+f .b

def four (r : P) (f : Fn) :=
  tri fun i => tri fun j => tri fun k => tri fun l => f ⟨r,i,j,k,l⟩

def all (f : Fn) := tri fun r => four r f

theorem tri_step {f g : P → Int} (h : ∀ i,f i≤g i) : tri f≤tri g := by
  unfold tri
  exact Int.add_le_add (Int.add_le_add (h _) (h _)) (h _)

theorem tri_add (f g : P → Int) :
    tri (fun i => f i+g i) = tri f+tri g := by dsimp only [tri]; omega

theorem tri_scale (m : Int) (f : P → Int) :
    tri (fun i => m*f i) = m*tri f := by simp only [tri,Int.mul_add]

theorem four_step (r : P) {f g : Fn} (h : ∀ x,x.total=r → f x≤g x) :
    four r f ≤ four r g := by
  repeat' (apply tri_step;intro)
  exact h _ rfl

theorem four_add (r : P) (f g : Fn) :
    four r (fun x => f x+g x)=four r f+four r g := by
  simp only [four,tri_add]

theorem four_scale (r : P) (m : Int) (f : Fn) :
    four r (fun x => m*f x)=m*four r f := by
  simp only [four,tri_scale]

theorem four_prod (r : P) (f g h k : P → Int) :
    four r (fun x => f x.core*(g x.first*(h x.second*k x.third))) =
    tri f*(tri g*(tri h*tri k)) := by
  have aux (f : P → Int) (m : Int) : tri (fun i => f i*m)=tri f*m := by
    simp only [tri,Int.add_mul]
  simp only [four,tri_scale,aux]

theorem all_add (f g : Fn) :
    all (fun x => f x+g x)=all f+all g := by
  simp only [all,four_add,tri_add]

end Xinghan.Marked.Listen.Hear
