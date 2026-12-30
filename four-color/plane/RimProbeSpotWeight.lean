import RimProbeSpotSides

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {p : Fin 5 → V}
variable {w₁ w₂ w₃ : Fin 5 → Hue} {f : V → Hue} {v : V}

variable {u : Fin 6 → V} {y q : Fin 5 → V} {β : Fin 5 → Bool} {s r i : Fin 5}
variable {R L : V → V → Prop} {x a b w n : V} {S K : Finset V} {g : V → Hue}

theorem FiveViews.tag_weight (h : FiveViews E p y T) (i : Fin 5) :
    ((twoTags T (p i) (p (i+2)) (y i) (y (i+1))).card : ℤ) =
      24 * bitDistance (viewMass T p y) i (i+1) := by
  have m := (h.sealed (i-1)).identified (y i) (y (i+1))
  have u : i - 1 + 3 = i + 2 := (by decide : ∀ i : Fin 5, i-1+3 = i+2) i
  change ((twoTags T (p (i-1+1)) (p (i-1+3)) (y i) (y (i+1))).card : ℤ) =
      24 * ∑ f ∈ labelsOn T p (i-1), if f (y i) = f (y (i+1)) then (1:ℤ) else 0 at m
  rw [sub_add_cancel,u] at m
  rw [m,h.by_label]
  apply congrArg (24 * ·)
  apply Finset.sum_congr rfl
  intro β _
  have g : (∑ f ∈ orbitRows T p y (i-1) β, if f (y i) = f (y (i+1)) then (1:ℤ) else 0) =
      ∑ _ ∈ orbitRows T p y (i-1) β, bitApart β i (i+1) := by
    apply Finset.sum_congr rfl
    intro f d
    rw [orbit_at d,orbit_at d (i+1),sub_sub_cancel,
      (by decide : ∀ s : Fin 5, s+1-(s-1) = 2) i]
    exact middle_bits _ _
  rw [g,Finset.sum_const,nsmul_eq_mul,h.mass]

end Frontier

end Xinghan.Plane
