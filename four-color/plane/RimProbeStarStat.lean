import RimProbeStarTravel

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V I : Type} [LinearOrder I] {i j k l : I} {P : I → I → Prop}
variable {b : Bool} {w : I → Hue} {s : Bool → ℤ}
variable {u : I → V} {E : Finset (V × V)} {A : V → V → Prop}
variable {T : Tables V} {f : V → Hue}

variable [Fintype I] {Z : I → Prop} {g : V → Hue}

variable {U B : V → Prop} {w₁ w₂ w₃ : I → Hue}

omit [LinearOrder I] [Fintype I] in
theorem Travel.rename {σ : Hue ≃ Hue} (r : Travel T u U (σ ∘ w₁) (σ ∘ w₂))
    (m : ∀ τ : Hue ≃ Hue, ∀ f ∈ T, τ ∘ f ∈ T) :
    Travel T u U w₁ w₂ := by
  obtain ⟨F,i,t⟩ := r
  refine ⟨fun f => σ.symm ∘ F (σ ∘ f),?_,fun f a e => ?_⟩
  · intro g h z
    have s : F (σ ∘ g) = F (σ ∘ h) := funext (fun y => σ.symm.injective (congrFun z y))
    exact funext fun j => σ.injective (congrFun (i s) j)
  have b : (σ ∘ f) ∘ u = σ ∘ w₁ := congrArg (σ ∘ ·) e
  obtain ⟨v,w,c⟩ := t _ (m σ f a) b
  refine ⟨m _ _ v,funext (fun j => ?_),fun y d => ?_⟩
  · exact (congrArg σ.symm (congrFun w j)).trans (σ.symm_apply_apply _)
  exact (congrArg σ.symm (c y d)).trans (σ.symm_apply_apply _)

omit [LinearOrder I] [Fintype I] in
theorem Travel.weight (r : Travel T u U w₁ w₂) (P : (V → Hue) → Prop)
    (b : ∀ f g : V → Hue, (∀ v, U v → g v = f v) → P f → P g) :
    weightAt u (T.filter P) w₁ ≤ weightAt u (T.filter P) w₂ := by
  obtain ⟨F,i,t⟩ := r
  unfold weightAt
  apply Int.ofNat_le.mpr
  apply Finset.card_le_card_of_injOn F _ (fun _ _ _ _ e => i e)
  intro f hf
  obtain ⟨s,d⟩ := Finset.mem_filter.mp hf
  obtain ⟨a,e⟩ := Finset.mem_filter.mp s
  obtain ⟨m,k,c⟩ := t f a d
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨m,b _ _ c e⟩,k⟩

end Frontier

end Xinghan.Plane
