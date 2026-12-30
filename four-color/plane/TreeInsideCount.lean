import TreeForestSignal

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


lemma pulse_nonneg (p : Prop) : 0 ≤ pulse p := by unfold pulse; split <;> norm_num

lemma pulse_positive (p : Prop) : 0 < pulse p ↔ p := by
  by_cases k : p <;> simp [pulse,k]

def insideCount (A : Shape) (F : List Shape) (u : List Digit) (a : Digit) : ℤ :=
  ∑ x ∈ scripts (width F), readAt A x a * along F u x

lemma inside_nn (A : Shape) (F : List Shape) (u : List Digit) (a : Digit) :
    0 ≤ insideCount A F u a :=
  Finset.sum_nonneg (fun _ _ => mul_nonneg (pulse_nonneg _) (pulse_nonneg _))

lemma inside_pos : 0 < insideCount A F u a ↔ InsideOpen A F u a := by
  simp only [insideCount,readAt,along,←pulse_prod]
  rw [Finset.sum_pos_iff_of_nonneg (fun _ _ => pulse_nonneg _)]
  simp only [pulse_positive]
  exact ⟨fun ⟨x,_,h⟩ => ⟨x,h⟩,
    fun ⟨x,r,k⟩ => ⟨x,fits_script (forest_size k).2,r,k⟩⟩

theorem inside_change (t : width F = deg A + 1) (i : u.length = F.length) (a : Digit) :
    vary (fun v => insideCount A F v a) u = changeSlot (insideCount A F u) a := by
  unfold insideCount
  rw [vary_sum _ (fun x v => readAt A x a * along F v x)]
  simp only [times_vary]
  calc
    _ = ∑ x ∈ scripts (width F), readAt A x a * vary (fun y => along F u y) x := by
        exact Finset.sum_congr rfl (fun x h => congrArg _ (forest_change F u x i (scripts_length h)))
    _ = ∑ x ∈ scripts (width F), vary (fun y => readAt A y a) x * along F u x :=
        (vary_self (width F) (fun y => readAt A y a) (along F u)).symm
    _ = _ := by
        rw [changeSlot,Finset.mul_sum]
        refine Finset.sum_congr rfl (fun x h => ?_)
        rw [vary_read _ x ((scripts_length h).trans t),changeSlot,mul_assoc]

end Canopy

end Xinghan.Plane
