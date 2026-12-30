import RimProbeViewTable

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {p : Fin 5 → V}
variable {w₁ w₂ w₃ : Fin 5 → Hue} {f : V → Hue} {v : V}

variable {π ρ : Fin 5 → Hue → Hue} {i j k : Fin 5} {Z : Fin 5 → Prop}

variable {y : Fin 5 → V} {β γ : Fin 5 → Bool} {s r : Fin 5}

def labelsOn (T : Tables V) (p : Fin 5 → V) (s : Fin 5) :=
  holdRim T (ringShift p s) lockB

theorem FiveViews.by_label (h : FiveViews E p y T) (s : Fin 5) (F : (V → Hue) → ℤ) :
    (∑ f ∈ labelsOn T p s, F f) =
      ∑ β : Fin 5 → Bool, ∑ f ∈ orbitRows T p y s β, F f := by
  have u : labelsOn T p s =
      Finset.univ.biUnion (fun β => orbitRows T p y s β) := by
    ext f
    rw [Finset.mem_biUnion]
    constructor
    · intro a
      obtain ⟨r,b⟩ := Finset.mem_filter.mp a
      obtain ⟨β,j⟩ := h.record r b
      exact ⟨β,Finset.mem_univ _,j⟩
    rintro ⟨_,_,d⟩
    exact (Finset.mem_filter.mp d).1
  rw [u]
  apply Finset.sum_biUnion
  intro β _ γ _ n
  exact Finset.disjoint_left.mpr (fun _ m t => n (label_unique m t))

theorem FiveViews.total (h : FiveViews E p y T) (s : Fin 5) :
    ((labelsOn T p s).card : ℤ) = ∑ β : Fin 5 → Bool, viewMass T p y β := by
  have t := h.by_label s (fun _ => 1)
  simpa only [Finset.sum_const,nsmul_eq_mul,mul_one,h.mass] using t

def pairLook (T : Tables V) (p y : Fin 5 → V) (i k : Fin 5) : ℤ :=
  ∑ s, ∑ f ∈ labelsOn T p s, if f (y i) = f (y (i+k)) then 1 else 0

end Frontier

end Xinghan.Plane
