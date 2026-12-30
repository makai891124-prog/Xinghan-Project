import TreeTransition

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Canopy

open Shape
variable {l r T U : Shape} {a b c : Digit}

def labels : (T : Shape) → Field T → Digit → List Digit
  | leaf, _, a => [a]
  | fork l r, x, a =>
    labels l (lhs x) (a + pivot x) ++ labels r (rhs x) (a - pivot x)

def plot (a : Digit) : List Digit → List Digit
  | [] => [a]
  | d :: ds => a :: plot (a+d) ds

lemma plot_joint (a : Digit) (u : List Digit) (b : Digit) (v : List Digit) :
    plot a (u ++ b :: v) = plot a u ++ plot (a + u.sum + b) v := by
  induction u generalizing a with
  | nil => simp [plot]
  | cons d u ih =>
    simp only [List.cons_append,List.sum_cons,plot,ih,add_assoc]

lemma plot_inj (u v : List Digit) (a b : Digit) :
    plot a u = plot b v → a = b ∧ u = v := by
  induction u generalizing a b v with
  | nil =>
    cases v <;> simp [plot]
    rename_i _ w
    cases w <;> simp [plot]
  | cons d u ih =>
    cases v with
    | nil => cases u <;> simp [plot]
    | cons e v =>
      rw [plot,plot,List.cons.injEq]
      rintro ⟨rfl,g⟩
      obtain ⟨k,rfl⟩ := ih _ _ _ g
      exact ⟨rfl,congrArg (· :: _) (add_left_cancel k)⟩

lemma third_zero : ∀ a : Digit, a + a = -a := by decide

lemma sum_steps (T : Shape) (x : Field T) :
    (steps T x).sum = -fringeL T x - fringeR T x := by
  unfold steps
  induction T with
  | leaf => simp [tape,fringeL,fringeR]
  | fork l r il ir =>
    simp only [gap,tape,fringeL,fringeR,cross,lhs_put,rhs_put,pivot_put,
      List.sum_append,List.sum_cons,il,ir]
    have h : pivot x = -pivot x - pivot x := by rw [sub_eq_add_neg,←neg_add,third_zero,neg_neg]
    conv_lhs => arg 2; arg 1; arg 1; arg 2; rw [h]
    abel

end Canopy

end Xinghan.Plane
