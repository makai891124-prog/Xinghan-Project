import RimProbeFourStarts

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {u : Fin 6 → V}


variable {s r : Fin 6} {t : Six}
variable {R L : V → V → Prop} {x v w y : V} {S K : Finset V} {f : V → Hue}

def matchesByName (w t : Six) : Prop := ∃ σ : Equiv.Perm Hue, σ ∘ t = w

lemma saturates_names (v : Surjective t) (p : Hue → Hue) (r : Six)
    (d : p ∘ r = t) : matchesByName t r := by
  have a : Surjective p := by
    intro c
    obtain ⟨i,b⟩ := v c
    exact ⟨r i,(congrFun d i).trans b⟩
  exact ⟨Equiv.ofBijective p (Finite.surjective_iff_bijective.mp a),d⟩

lemma name_tally (v : Surjective t) (w : Six) :
    (if matchesByName t w then (1:ℤ) else 0) =
    ∑ σ : Equiv.Perm Hue, if t = σ ∘ w then 1 else 0 := by
  by_cases m : matchesByName t w
  · rw [ite_eq_left m]
    obtain ⟨τ,rfl⟩ := m
    have a : Surjective w := by
      intro c
      obtain ⟨i,b⟩ := v (τ c)
      exact ⟨i,τ.injective b⟩
    have k (σ : Equiv.Perm Hue) : τ ∘ w = σ ∘ w ↔ τ = σ := by
      refine ⟨fun e => ?_,fun e => by rw [e]⟩
      exact Equiv.ext (congrFun (a.injective_comp_right e))
    simp only [k]
    exact (Fintype.sum_ite_eq τ (fun _ => (1:ℤ))).symm
  rw [ite_eq_right m]
  exact (Finset.sum_eq_zero (fun σ _ => ite_eq_right
    (fun k => m ⟨σ,Eq.symm k⟩))).symm

lemma name_factor : Fintype.card (Equiv.Perm Hue) = 24 := by
  rw [Fintype.card_perm,show Fintype.card Hue = 4 from by
    change Fintype.card (Bool × Bool) = 4
    rw [Fintype.card_prod,Fintype.card_bool]]
  rfl

theorem Saturated.unlabelled (h : Saturated E u T) (w : Six) :
    (∑ f ∈ T, if matchesByName (f ∘ u) w then (1:ℤ) else 0) =
      24 * weightAt u T w := by
  have e : (∑ f ∈ T, if matchesByName (f ∘ u) w then (1:ℤ) else 0) =
      ∑ f ∈ T, ∑ σ : Equiv.Perm Hue, if f ∘ u = σ ∘ w then (1:ℤ) else 0 :=
    Finset.sum_congr rfl fun f m => name_tally (h.full f m) w
  rw [e,Finset.sum_comm]
  refine Eq.trans (b := ∑ _σ : Equiv.Perm Hue, weightAt u T w) ?_ ?_
  · apply Finset.sum_congr rfl
    intro σ _
    rw [h.rename_eq σ w,weight_sum]
    apply Finset.sum_congr rfl
    intro f _
    split <;> rfl
  rw [Finset.sum_const,Finset.card_univ,name_factor,nsmul_eq_mul];rfl

end Frontier

end Xinghan.Plane
