import TreeTransfer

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


def outsideCount (P : Socket) (R : Shape) (m : ℕ) (u : List Digit) (a : Digit) : ℤ :=
  total3 (earlier P) m (fun x y b => atSlot R u x y b * atSlot (fit P leaf) [a] x y b)

lemma outside_nn (P : Socket) (R : Shape) (m : ℕ) (u : List Digit) (a : Digit) :
    0 ≤ outsideCount P R m u a :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg
    (fun _ _ => mul_nonneg (pulse_nonneg _) (pulse_nonneg _))))

lemma outside_pos (d : earlier P + m = deg (fit P leaf)) :
    0 < outsideCount P R m u a ↔ OutsideOpen P R u a := by
  simp only [outsideCount,total3,atSlot,readAt,←pulse_prod]
  rw [Finset.sum_pos_iff_of_nonneg (fun _ _ => Finset.sum_nonneg
    (fun _ _ => Finset.sum_nonneg (fun _ _ => pulse_nonneg _)))]
  simp only [Finset.sum_pos_iff_of_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => pulse_nonneg _)),
    Finset.sum_pos_iff_of_nonneg (fun _ _ => pulse_nonneg _),pulse_positive,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨x,h,y,_,b,s,t⟩
    exact ⟨x,y,b,scripts_length h,t,s⟩
  intro k
  obtain ⟨x,y,b,i,j,g,w⟩ := outside_length k d
  exact ⟨x,fits_script i,y,fits_script j,b,w,g⟩

end Canopy

end Xinghan.Plane
