import RimProbeViewCeiling

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {p : Fin 5 → V}
variable {w₁ w₂ w₃ : Fin 5 → Hue} {f : V → Hue} {v : V}

def namesAtFive (w : Fin 5 → Hue) := ∃ σ : Equiv.Perm Hue, w = σ ∘ lockB

lemma name_five_iff (v : Surjective w₁) :
    namesAtFive w₁ ↔ w₁ 1 = w₁ 3 := by
  refine ⟨?_,fun h => ?_⟩
  · rintro ⟨σ,rfl⟩
    rfl
  let τ := palette (w₁ 1) (w₁ 0) (w₁ 2) (w₁ 4)
  have e : w₁ = τ ∘ lockB := by
    funext i
    match i with
    | 0 | 1 | 2 | 4 => rfl
    | 3 => exact h.symm
  have q : Surjective τ := by
    intro c
    obtain ⟨i,w⟩ := v c
    exact ⟨lockB i,(congrFun e i).symm.trans w⟩
  exact ⟨Equiv.ofBijective τ (Finite.surjective_iff_bijective.mp q),e⟩

lemma count_five_names (v : Surjective w₁) :
    (if w₁ 1 = w₁ 3 then (1:ℤ) else 0) =
    ∑ σ : Equiv.Perm Hue, if w₁ = σ ∘ lockB then 1 else 0 := by
  by_cases e : w₁ 1 = w₁ 3
  · rw [ite_eq_left e]
    obtain ⟨τ,rfl⟩ := (name_five_iff v).mpr e
    have a : Surjective lockB := by
      intro c
      obtain ⟨i,b⟩ := v (τ c)
      exact ⟨i,τ.injective b⟩
    have k (σ : Equiv.Perm Hue) : τ ∘ lockB = σ ∘ lockB ↔ τ = σ := by
      refine ⟨fun d => ?_,fun w => by rw [w]⟩
      exact Equiv.ext (congrFun (a.injective_comp_right d))
    simp only [k]
    exact (Fintype.sum_ite_eq τ (fun _ => (1:ℤ))).symm
  rw [ite_eq_right e]
  exact (Finset.sum_eq_zero (fun σ _ => ite_eq_right
    (fun k => e ((name_five_iff v).mp ⟨σ,k⟩)))).symm

end Frontier

end Xinghan.Plane
