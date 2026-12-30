import RimProbeSpotCount

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {p : Fin 5 → V}
variable {w₁ w₂ w₃ : Fin 5 → Hue} {f : V → Hue} {v : V}

variable {u : Fin 6 → V} {y q : Fin 5 → V} {β : Fin 5 → Bool} {s r i : Fin 5}
variable {R L : V → V → Prop} {x a b w n : V} {S K : Finset V} {g : V → Hue}

lemma five_rename (h : ∀ σ : Hue ≃ Hue, ∀ f ∈ T, σ ∘ f ∈ T)
    (σ : Hue ≃ Hue) (p : Fin 5 → V) :
    weightAt p T lockB = weightAt p T (σ ∘ lockB) := by
  rw [weight_sum,weight_sum]
  apply Finset.sum_nbij' (fun f => σ ∘ f) (fun f => σ.symm ∘ f)
    (h σ) (h σ.symm)
  · intro f _
    funext i
    exact σ.symm_apply_apply (f i)
  · intro f _
    funext i
    exact σ.apply_symm_apply (f i)
  intro f _
  have a : (σ ∘ f) ∘ p = σ ∘ lockB ↔ f ∘ p = lockB := by
    constructor
    · intro e
      exact funext (fun i => σ.injective (congrFun e i))
    · exact fun e => congrArg (σ ∘ ·) e
  split <;> split <;> first | rfl | tauto

theorem five_scale (h : ∀ σ : Hue ≃ Hue, ∀ f ∈ T, σ ∘ f ∈ T)
    (v : ∀ f ∈ T, Surjective (f ∘ p)) :
    ((T.filter (fun f => f (p 1) = f (p 3))).card : ℤ) = 24 * weightAt p T lockB := by
  rw [← Finset.sum_boole]
  have e : (∑ f ∈ T, if f (p 1) = f (p 3) then (1:ℤ) else 0) =
      ∑ f ∈ T, ∑ σ : Equiv.Perm Hue, if f ∘ p = σ ∘ lockB then (1:ℤ) else 0 :=
    Finset.sum_congr rfl fun f m => count_five_names (v f m)
  rw [e,Finset.sum_comm]
  refine Eq.trans (b := ∑ _σ : Equiv.Perm Hue, weightAt p T lockB) ?_ ?_
  · apply Finset.sum_congr rfl
    intro σ _
    rw [five_rename h σ,weight_sum]
    apply Finset.sum_congr rfl
    intro f _
    split <;> rfl
  rw [Finset.sum_const,Finset.card_univ,name_factor,nsmul_eq_mul];rfl

end Frontier

end Xinghan.Plane
