import FifteenJetDark

/-!
中段可动标记的变化量只有零或第三色。左端 D 的二阶信息在任一可动位置变化时保持不变。
-/
namespace Xinghan.Marked.Contact.Span.Reach.Tangent
open Q
variable {n : Nat}

open EndFilm

def seam (x y : Jet) := mul x (bar y)
def changed (t u : Q) := t=u ∨ t+u=c

theorem one_switch (h : Slot) (x y : Bool) : changed (output x h) (output y h) := by
  unfold changed;revert x y h;decide

theorem loss (x : Jet) {t u} (e : changed t u) (h : hi (mul x (jet c))=0) :
    hi (mul x (jet t))=hi (mul x (jet u)) := by
  rcases e with rfl|e
  · rfl
  rw [← e,jet_add,mul_add,hi_add,add_eq_dark] at h
  exact h

theorem first (x y) (p : line (b,1) x) (q : line (b,c) y) :
    seam x y=(0,0) ∨ seam x y=(1,0) := by
  rcases p with rfl|rfl <;> rcases q with rfl|rfl
  all_goals first | exact .inl rfl | exact .inr rfl

theorem vanish1 {x y} (p : line (b,1) x) (q : line (b,c) y) (t : Q) :
    hi (mul (mul (seam x y) (jet t)) (jet c))=0 := by
  rcases first x y p q with h|h <;> rw [h] <;> rcases t with _|(_|_|_) <;> rfl

theorem vanish2 {x y} (p : axis c x) (q : line (b,c) y) :
    hi (mul (seam x y) (jet c))=0 := by
  rcases x with ⟨a,m⟩
  change m=0 ∨ m=c at p
  rcases p with rfl|rfl <;> rcases q with rfl|rfl <;> rcases a with _|(_|_|_) <;> rfl

theorem vanish3 {x y} (p : line (b,1) x) (q : axis 1 y) :
    hi (mul (seam x y) (jet c))=0 := by
  rcases y with ⟨a,m⟩
  change m=0 ∨ m=1 at q
  rcases q with rfl|rfl <;> rcases p with rfl|rfl <;> rcases a with _|(_|_|_) <;> rfl

theorem two_tags (i j) {x y z t} (p : changed x y) (q : changed z t) :
    hi (mul (seam (lval D i) (rval j)) (mul (jet x) (jet z))) =
    hi (mul (seam (lval D i) (rval j)) (mul (jet y) (jet t))) := by
  let a := seam (lval D i) (rval j)
  have h (v : Q) := vanish1 (left_line i) (right_line j) v
  rw [← mul_assoc,loss _ q (h x),mul_assoc,mul_comm (jet x),mul_comm (jet y),
    ← mul_assoc,← mul_assoc,loss _ p (h t)]

end Xinghan.Marked.Contact.Span.Reach.Tangent
