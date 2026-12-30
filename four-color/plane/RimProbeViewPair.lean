import RimProbeViewLabels

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {p : Fin 5 → V}
variable {w₁ w₂ w₃ : Fin 5 → Hue} {f : V → Hue} {v : V}

variable {π ρ : Fin 5 → Hue → Hue} {i j k : Fin 5} {Z : Fin 5 → Prop}

variable {y : Fin 5 → V} {β γ : Fin 5 → Bool} {s r : Fin 5}

def canSee (T : Tables V) (p y : Fin 5 → V) (β : Fin 5 → Bool) (a b : Fin 5) :=
  ∃ s, ∃ f ∈ orbitRows T p y s β, f (y a) = f (y b)

lemma orbit_at (a : f ∈ orbitRows T p y s β) (i : Fin 5) :
    f (y i) = sideHue (i-s) (β i) := by
  simpa only [show s+(i-s) = i by simp] using (orbit_mem.mp a).2.2 (i-s)

lemma allViews.can_tell (h : allViews T p y β) (i k : Fin 5) :
    canSee T p y β i (i+k) ↔ ∃ a, sideHue a (β i) = sideHue (a+k) (β (i+k)) := by
  constructor
  · rintro ⟨s,f,m,e⟩
    rw [orbit_at m,orbit_at m (i+k)] at e
    exact ⟨i-s,by rwa [show i-s+k = i+k-s by rw [sub_add_eq_add_sub]]⟩
  rintro ⟨a,e⟩
  obtain ⟨f,m⟩ := (h (i-a)).1
  refine ⟨i-a,f,m,?_⟩
  rw [orbit_at m,orbit_at m (i+k),sub_sub_cancel,
    show i+k-(i-a) = a+k by rw [← sub_add_eq_add_sub,sub_sub_cancel]]
  exact e

theorem allViews.short_pair (h : allViews T p y β) (i : Fin 5) :
    canSee T p y β i (i+1) ↔ β i ≠ β (i+1) := by
  rw [h.can_tell]
  exact (by decide : ∀ b c, (∃ a, sideHue a b = sideHue (a+1) c) ↔ b ≠ c) _ _

theorem allViews.long_pair (h : allViews T p y β) (i : Fin 5) :
    canSee T p y β i (i+2) ↔ β i = β (i+2) := by
  rw [h.can_tell]
  exact (by decide : ∀ b c, (∃ a, sideHue a b = sideHue (a+2) c) ↔ b = c) _ _

end Frontier

end Xinghan.Plane
