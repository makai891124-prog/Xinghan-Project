import TreeTwoSeam

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Canopy

open Shape
variable {l r T U : Shape} {a b c : Digit}

variable {A B C L M N : Shape} {i j k m n : ℕ} {s t w : List ℕ} {x y z : List Digit}

variable {V W S : Finset (List Digit)} {G : Finset Shape}

open Socket
variable {P Q : Socket} {o z₁ z₂ : List Digit}

variable {R H Z : Shape} {F Gs Fs Ks : List Shape}
variable {u v y₁ y₂ p q e f g : List Digit} {d : Digit}

variable {h h' : List Digit → ℤ}


/-- A fixed plane of two of the three nonzero labels. -/
def mate (a : Digit) : Digit := 1-a
def keyOn (a : Digit) : ℤ := if a = 2 then 0 else 1
def sideSign (a : Digit) : ℤ := if a = 2 then 1 else -1

def rowSign : List Digit → ℤ
  | [] => 1
  | a :: x => sideSign a * rowSign x

/-- Sum over one active position, changing just that position.
    The sign alternates among active positions in their boundary order. -/
def vary (h : List Digit → ℤ) : List Digit → ℤ
  | [] => 0
  | a :: x => keyOn a * h (mate a :: x) +
      sideSign a * vary (fun y => h (a :: y)) x

lemma sign_square (x : List Digit) : rowSign x * rowSign x = 1 := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    rw [rowSign,mul_mul_mul_comm,ih,mul_one,sideSign]
    split <;> norm_num

lemma sign_app (x y : List Digit) : rowSign (x ++ y) = rowSign x * rowSign y := by
  induction x with
  | nil => simp [rowSign]
  | cons a x ih => rw [List.cons_append,rowSign,ih,rowSign,mul_assoc]

lemma vary_app (h : List Digit → ℤ) (x y : List Digit) :
    vary h (x ++ y) = vary (fun u => h (u ++ y)) x +
      rowSign x * vary (fun v => h (x ++ v)) y := by
  induction x generalizing h with
  | nil => simp [rowSign,vary]
  | cons a x ih =>
    rw [List.cons_append,vary,ih,rowSign,vary]
    simp only [List.cons_append]
    ring

lemma vary_congr (w : ∀ y : List Digit, y.length = x.length → h y = h' y) :
    vary h x = vary h' x := by
  induction x generalizing h h' with
  | nil => rfl
  | cons a x ih =>
    rw [vary,vary,w (mate a :: x) rfl,ih (h':=fun y => h' (a :: y))]
    intro y e
    exact w _ (by rw [List.length_cons,List.length_cons,e])

lemma vary_sum {α : Type} (t : Finset α) (f : α → List Digit → ℤ) (x : List Digit) :
    vary (fun y => ∑ i ∈ t, f i y) x = ∑ i ∈ t, vary (f i) x := by
  induction x generalizing f with
  | nil => simp [vary]
  | cons a x ih =>
    simp only [vary]
    rw [ih (fun i y => f i (a :: y)),Finset.mul_sum,Finset.mul_sum,Finset.sum_add_distrib]

lemma vary_times (h : List Digit → ℤ) (c : ℤ) (x : List Digit) :
    vary (fun y => h y * c) x = vary h x * c := by
  induction x generalizing h with
  | nil => simp [vary]
  | cons a x ih =>
    rw [vary,vary,ih (fun y => h (a :: y))]
    ring

lemma times_vary (c : ℤ) (h : List Digit → ℤ) (x : List Digit) :
    vary (fun y => c * h y) x = c * vary h x := by
  simp only [mul_comm c,vary_times]

end Canopy

end Xinghan.Plane
