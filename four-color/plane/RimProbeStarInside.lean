import RimProbeStarBoth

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

theorem SealedDisk.inside_trip (z : SealedDisk E u T) (σ : Hue ≃ Hue)
    (t : ∀ r, (σ (w₁ r)).1 = true ↔ r = i ∨ r = j)
    (ij : i < j) (b : ¬ (i < k ∧ k < j)) (c : (σ (w₁ k)).1 = false)
    (r : ∀ a, (if i < a ∧ a < j then invert false (σ (w₁ a)) else σ (w₁ a)) = σ (w₂ a)) :
    bothWays T u (closedAt E (u k)) w₁ w₂ := by
  refine z.trip σ (i := i) (j := j) t ⟨ij,Or.inl rfl⟩ b c ?_
  funext a
  by_cases e : i < a ∧ a < j
  · rw [untilAt,ite_eq_left (show inSide i j a from e)]
    simpa [e.1,e.2] using r a
  rw [untilAt,ite_eq_right (show ¬inSide i j a from e)]
  simpa only [comp_apply,ite_eq_right e] using r a

omit [Fintype I] in
lemma SealedDisk.tint (z : SealedDisk E u T) (σ : Hue ≃ Hue)
    (r : bothWays T u U w₁ w₂) : bothWays T u U (σ ∘ w₁) (σ ∘ w₂) := by
  have t : bothWays T u U (σ.symm ∘ (σ ∘ w₁)) (σ.symm ∘ (σ ∘ w₂)) := by
    have e (v : I → Hue) : σ.symm ∘ (σ ∘ v) = v := funext fun _ => σ.symm_apply_apply _
    rwa [e,e]
  exact ⟨t.1.rename z.rename,t.2.rename z.rename⟩

end Frontier

end Xinghan.Plane
