import TreeInsideCount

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


lemma vary_signed (f : List Digit → ℤ) (x : List Digit) :
    vary (fun p => rowSign p * f p) x = rowSign x * vary f x := by
  induction x generalizing f with
  | nil => simp [vary]
  | cons a x ih =>
    rw [vary,vary,rowSign,rowSign,(mate_signs a).2]
    simp only [rowSign,mul_assoc]
    rw [times_vary (sideSign a) (fun y => rowSign y * f (a::y)),ih (fun y => f (a::y))]
    ring

lemma signed_self (n : ℕ) (f g : List Digit → ℤ) :
    (∑ x ∈ scripts n, rowSign x * vary f x * g x) =
      ∑ x ∈ scripts n, f x * (rowSign x * vary g x) := by
  have t := vary_self n f (fun x => rowSign x * g x)
  simp only [vary_signed] at t
  rw [←t]
  exact Finset.sum_congr rfl (fun x _ => by ring)

lemma slot_self (z : ℤ) (f g : Digit → ℤ) :
    (∑ b, z * changeSlot f b * g b) = ∑ b, f b * (z * changeSlot g b) := by
  conv_rhs => rw [←sum_mate]
  apply Finset.sum_congr rfl
  intro b _
  rw [changeSlot,changeSlot,(mate_signs b).1,mate_twice]
  ring

abbrev Field3 := List Digit → List Digit → Digit → ℤ

def total3 (n m : ℕ) (H : Field3) : ℤ :=
  ∑ x ∈ scripts n, ∑ y ∈ scripts m, ∑ a, H x y a

lemma total3_sub (n m : ℕ) (H K : Field3) :
    total3 n m (fun x y b => H x y b - K x y b) = total3 n m H - total3 n m K := by
  simp only [total3,Finset.sum_sub_distrib]

lemma total3_congr {H K : Field3}
    (h : ∀ x y b, x.length = n → y.length = m → H x y b = K x y b) :
    total3 n m H = total3 n m K := by
  apply Finset.sum_congr rfl
  intro x i
  apply Finset.sum_congr rfl
  intro y j
  exact Finset.sum_congr rfl (fun b _ => h x y b (scripts_length i) (scripts_length j))

end Canopy

end Xinghan.Plane
