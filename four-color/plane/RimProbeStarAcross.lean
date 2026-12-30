import RimProbeStarChanged

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {p : Fin 5 → V}
variable {w₁ w₂ w₃ : Fin 5 → Hue} {f : V → Hue} {v : V}

variable {π ρ : Fin 5 → Hue → Hue} {i j k : Fin 5} {Z : Fin 5 → Prop}

def overEdge (E : Finset (V × V)) (p : Fin 5 → V) (i : Fin 5) (v : V) :=
  closedAt E (p i) v ∧ closedAt E (p (i+1)) v

/-- One map transports all the common-neighbour readings at once. -/
def Across (E : Finset (V × V)) (p : Fin 5 → V) (T : Tables V)
    (w₁ w₂ : Fin 5 → Hue) (π : Fin 5 → Hue → Hue) :=
  ∃ F : (V → Hue) → V → Hue, Injective F ∧
    ∀ f ∈ T, f ∘ p = w₁ → F f ∈ T ∧ F f ∘ p = w₂ ∧
      ∀ i v, overEdge E p i v → F f v = π i (f v)

theorem Across.trans (l : Across E p T w₁ w₂ π) (r : Across E p T w₂ w₃ ρ) :
    Across E p T w₁ w₃ (fun i => ρ i ∘ π i) := by
  obtain ⟨F,t,a⟩ := l
  obtain ⟨G,d,b⟩ := r
  refine ⟨G ∘ F,d.comp t,fun f m q => ?_⟩
  obtain ⟨n,e,s⟩ := a _ m q
  obtain ⟨j,r,h⟩ := b _ n e
  exact ⟨j,r,fun i v y => (h i v y).trans (congrArg (ρ i) (s i v y))⟩

theorem SealedDisk.paint (z : SealedDisk E p T) (σ : Hue ≃ Hue) :
    Across E p T w₁ (σ ∘ w₁) (fun _ => σ) := by
  refine ⟨fun f => σ ∘ f,fun f g e => funext fun v => σ.injective (congrFun e v),?_⟩
  exact fun f m q => ⟨z.rename _ _ m,congrArg (σ ∘ ·) q,fun _ _ _ => rfl⟩

end Frontier

end Xinghan.Plane
