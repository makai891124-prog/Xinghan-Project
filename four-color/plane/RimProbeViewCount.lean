import RimProbeViewMass

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {p : Fin 5 → V}
variable {w₁ w₂ w₃ : Fin 5 → Hue} {f : V → Hue} {v : V}

variable {π ρ : Fin 5 → Hue → Hue} {i j k : Fin 5} {Z : Fin 5 → Prop}

variable {y : Fin 5 → V} {β γ : Fin 5 → Bool} {s r : Fin 5}

lemma count_from (i : Fin 5) (H : Fin 5 → ℤ) : (∑ s, H (i-s)) = ∑ s, H s := by
  apply Finset.sum_nbij' (fun s => i-s) (fun s => i-s) <;> simp

lemma FiveViews.fixed_label (h : FiveViews E p y T) (β : Fin 5 → Bool) (i k : Fin 5) :
    (∑ s, ∑ f ∈ orbitRows T p y s β, if f (y i) = f (y (i+k)) then (1:ℤ) else 0) =
      viewMass T p y β * lookTimes k (β i) (β (i+k)) := by
  unfold lookTimes
  rw [← count_from i (fun a => if sideHue a (β i) = sideHue (a+k) (β (i+k)) then 1 else 0),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  let C : ℤ := if sideHue (i-s) (β i) = sideHue (i-s+k) (β (i+k)) then 1 else 0
  have q : (∑ f ∈ orbitRows T p y s β, if f (y i) = f (y (i+k)) then (1:ℤ) else 0) =
      ∑ _ ∈ orbitRows T p y s β, C := by
    apply Finset.sum_congr rfl
    intro f d
    rw [orbit_at d,orbit_at d (i+k),← sub_add_eq_add_sub]
  rw [q,Finset.sum_const,nsmul_eq_mul,h.mass]

theorem FiveViews.pair_sum (h : FiveViews E p y T) (i k : Fin 5) :
    pairLook T p y i k =
      ∑ β : Fin 5 → Bool, viewMass T p y β * lookTimes k (β i) (β (i+k)) := by
  let F := fun f : V → Hue => if f (y i) = f (y (i+k)) then (1:ℤ) else 0
  have q := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin 5))) rfl
    (fun s _ => h.by_label s F)
  unfold pairLook
  rw [q,Finset.sum_comm]
  exact Finset.sum_congr rfl (fun β _ => h.fixed_label β i k)

end Frontier

end Xinghan.Plane
