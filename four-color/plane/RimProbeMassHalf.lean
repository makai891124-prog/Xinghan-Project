import RimProbeNearTwo

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {p : Fin 5 → V}
variable {w₁ w₂ w₃ : Fin 5 → Hue} {f : V → Hue} {v : V}

variable {u : Fin 6 → V} {y q : Fin 5 → V} {β : Fin 5 → Bool} {s r i : Fin 5}
variable {R L : V → V → Prop} {x a b w n : V} {S K : Finset V} {g : V → Hue}

variable {j : Fin 5} {c d : Bool}


variable {U W J : Finset V}

variable {l r₀ : Hue}

variable {γ δ η : Fin 5 → Bool}

variable {M : (Fin 5 → Bool) → ℤ}

lemma evenRead.half (h : evenRead M) (A : Finset (Fin 5 → Bool)) (i : Fin 5) (b : Bool)
    (s : ∀ β ∈ A, β i = b) :
    2 * (∑ β ∈ A, M β) ≤ ∑ β, M β := by
  let W := fun β => if (β : Fin 5 → Bool) i = b then M β else 0
  have m : (∑ β ∈ A, M β) ≤ ∑ β, W β := by
    have u : A ⊆ Finset.univ.filter (fun β => β i = b) :=
      fun _ e => Finset.mem_filter.mpr ⟨Finset.mem_univ _,s _ e⟩
    unfold W
    rw [← Finset.sum_filter]
    exact Finset.sum_le_sum_of_subset_of_nonneg u (fun β _ _ => h.1 β)
  have l : ∀ β, M β = W β + W (oppositeBits β) := by
    intro β
    unfold W
    rw [h.2.2]
    unfold oppositeBits
    cases b <;> cases β i <;> simp
  have a := Finset.sum_congr (s₁ := Finset.univ) rfl (fun β _ => l β)
  rw [a,Finset.sum_add_distrib,sum_opposite W]
  omega

lemma apart_change (β : Fin 5 → Bool) (i : Fin 5) : changeBit β i ≠ β := by
  intro e
  have c := congrFun e i
  simp [changeBit] at c

lemma change_index (β : Fin 5 → Bool) (u : i ≠ j) : changeBit β i ≠ changeBit β j := by
  intro e
  have c := congrFun e i
  simp [changeBit,u] at c

lemma double_other (β : Fin 5 → Bool) (u : j ≠ i) (k : Fin 5) :
    changeBit (changeBit β i) j ≠ changeBit β k := by
  intro e
  by_cases a : k = j
  · have c := congrFun e i
    subst k
    simp [changeBit,u.symm] at c
  have c := congrFun e j
  simp [changeBit,u,Ne.symm a] at c

lemma double_start (β : Fin 5 → Bool) (u : j ≠ i) : changeBit (changeBit β i) j ≠ β := by
  intro e
  have c := congrFun e j
  simp [changeBit,u] at c

end Frontier

end Xinghan.Plane
