import TreeVary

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


lemma mate_twice (a : Digit) : mate (mate a) = a := by unfold mate; abel

lemma mate_signs (a : Digit) :
    keyOn (mate a) = keyOn a ∧ sideSign (mate a) = sideSign a := by
  have t : ∀ i, keyOn (mate i) = keyOn i ∧ sideSign (mate i) = sideSign i := by decide
  exact t a

lemma sum_mate (H : Digit → ℤ) : (∑ a, H (mate a)) = ∑ a, H a :=
  Equiv.sum_comp (⟨mate,mate,mate_twice,mate_twice⟩ : Equiv.Perm Digit) H

lemma scripts_expand (k : ℕ) (H : List Digit → ℤ) :
    (∑ x ∈ scripts (k+1), H x) = ∑ a : Digit, ∑ y ∈ scripts k, H (a :: y) := by
  have i : Injective (fun v : Digit × List Digit => v.1 :: v.2) := by
    intro v w h
    exact Prod.ext (List.cons.inj h).1 (List.cons.inj h).2
  rw [scripts,Finset.sum_image (fun _ _ _ _ h => i h),Finset.sum_product]

lemma scripts_length (p : x ∈ scripts k) : x.length = k := by
  induction k generalizing x with
  | zero => simp [scripts] at p; subst x; rfl
  | succ k ih =>
    obtain ⟨⟨i,y⟩,k,rfl⟩ := Finset.mem_image.mp p
    exact congrArg Nat.succ (ih (Finset.mem_product.mp k).2)

lemma vary_self (n : ℕ) (f g : List Digit → ℤ) :
    (∑ x ∈ scripts n, vary f x * g x) = ∑ x ∈ scripts n, f x * vary g x := by
  induction n generalizing f g with
  | zero => simp [scripts,vary]
  | succ n ih =>
    rw [scripts_expand,scripts_expand]
    simp only [vary,add_mul,mul_add,Finset.sum_add_distrib]
    congr 1
    · conv_rhs => rw [←sum_mate]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro x _
      rw [(mate_signs a).1,mate_twice]
      ring
    apply Finset.sum_congr rfl
    intro a _
    have k := congrArg (sideSign a * ·) (ih (fun x => f (a :: x)) (fun x => g (a :: x)))
    rw [Finset.mul_sum,Finset.mul_sum] at k
    simpa only [mul_left_comm,mul_assoc,mul_comm] using k

end Canopy

end Xinghan.Plane
