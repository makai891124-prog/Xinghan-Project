import FifteenSpanMatrix
import FifteenHandle

/-!
星汉的三边粘合在两颗点时有一个特殊用途。将每一个点换成同一个不带点的小件。这里证明有限域逐项权重的替换及其预算，图的插入见说明与原式复算。
-/
namespace Xinghan.Marked.Contact.Span
open Q

/-- The two bare half-patches have the four linear factors y,z,x,x each.
    They are attached in opposite orders on the same three actual edges. -/
def patch (x y z : Q) : Q :=
  let d := y*z*x*x
  (d*d)*(d*d)

theorem on_star (x y z : Q) (h : y*z*x=1) : patch x y z=x := by
  unfold patch
  simp only [h,one_mul,whole_square]

theorem star_ok {x y z : Q} (a : x≠0) (b : y≠0) (c : z≠0) (h : y+z=x) :
    y*z*x=1 := by
  subst x
  revert a b c
  rcases y with _|(_|_|_) <;> rcases z with _|(_|_|_) <;> decide

/-- With the same physical star, installing the patch costs one point of
    budget. The parameter can be any family of internal assignments. -/
structure Port (A : Type) where
  first : A → Q
  other : A → Q
  last : A → Q

variable {A : Type}
def validAt (v : Port A) (a : A) :=
    v.first a≠0 ∧ v.other a≠0 ∧ v.last a≠0 ∧ v.other a+v.last a=v.first a

def marks (a : A) : List (Port A) → Q
  | [] => 1
  | v::s => v.first a * marks a s

def bare (a : A) : List (Port A) → Q
  | [] => 1
  | v::s => patch (v.first a) (v.other a) (v.last a) * bare a s

theorem replace_at {a : A} {s : List (Port A)} (h : ∀ v ∈ s, validAt v a) :
    bare a s = marks a s := by
  induction s with
  | nil => rfl
  | cons v s ih =>
    obtain ⟨b,c,d,k⟩ := h v (by simp)
    rw [bare,marks,on_star _ _ _ (star_ok b c d k),ih (fun u m => h u (by simp [m]))]

theorem replace_each {u : A → Q} {s : List (Port A)}
    (h : ∀ a, u a ≠ 0 → ∀ v ∈ s, validAt v a) :
    (fun a => u a * bare a s) = (fun a => u a * marks a s) := by
  funext a
  by_cases z : u a=0
  · simp [z]
  rw [replace_at (h a z)]

theorem replace_all {u : A → Q} {s : List (Port A)}
    (h : ∀ a, u a ≠ 0 → ∀ v ∈ s, validAt v a) (sum : (A → Q) → Q) :
    echo (sum (fun a => u a * bare a s)) =
    echo (sum (fun a => u a * marks a s)) := by rw [replace_each h]

theorem costs (D m : Int) :
    (D+(2+2)-2*3) = D-2 ∧ D + 2*m - 3*m = D-m := by omega

end Xinghan.Marked.Contact.Span
