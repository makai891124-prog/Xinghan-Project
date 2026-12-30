import TreePulses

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


def changeSlot (l : Digit → ℤ) (a : Digit) := keyOn a * l (mate a)
def signSlot (l : Digit → ℤ) (a : Digit) := sideSign a * l a

/-- A twisted product rule. Only the three basis directions are used. -/
theorem fork_rule (l r : Digit → ℤ) (a : Digit) :
    changeSlot (forkAt l r) a =
      forkAt (changeSlot l) r a + forkAt (signSlot l) (changeSlot r) a := by
  have h : ∀ b : Digit, b = 0 ∨ b = 1 ∨ b = 2 := by decide
  rcases h a with rfl|rfl|rfl
  · change 1*(l 2*r 0+l 0*r 2) =
      (1*l 0*r 2+0*l 2*r 1)+((-1)*l 1*(0*r 2)+1*l 2*(1*r 0))
    ring
  · change 1*(l 1*r 2+l 2*r 1) =
      (0*l 2*r 0+1*l 1*r 2)+(1*l 2*(1*r 1)+(-1)*l 0*(0*r 2))
    ring
  change 0*(l 0*r 1+l 1*r 0) =
    (1*l 1*r 1+1*l 0*r 0)+((-1)*l 0*(1*r 0)+(-1)*l 1*(1*r 1))
  ring

lemma vary_add (f g : List Digit → ℤ) (x : List Digit) :
    vary (fun y => f y + g y) x = vary f x + vary g x := by
  induction x generalizing f g with
  | nil => simp [vary]
  | cons a x ih =>
    rw [vary,vary,vary,ih (fun y => f (a :: y)) (fun y => g (a :: y))]
    ring

lemma vary_leaf (x : List Digit) (i : x.length = 1) (a : Digit) :
    vary (fun y => readAt leaf y a) x = changeSlot (readAt leaf x) a := by
  obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp i
  have k (e f : Digit) : Run leaf [e] f ↔ e = f := by
    constructor
    · intro h; cases h; rfl
    rintro rfl; exact .tip _
  simp only [vary,readAt,changeSlot,pulse,k,mul_zero,add_zero]
  by_cases v : mate b = a
  · subst a; simp [(mate_signs b).1,mate_twice]
  have n : b ≠ mate a := by intro j; rw [j,mate_twice] at v; exact v rfl
  simp [v,n]

end Canopy

end Xinghan.Plane
