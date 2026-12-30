import RimProbeMassHalf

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

lemma evenRead.three (h : evenRead M) (β : Fin 5 → Bool) (u : i ≠ j) :
    2 * (M (changeBit β i) + (M (changeBit β j) + M β)) ≤ ∑ β, M β := by
  obtain ⟨l,a,b⟩ := (by decide : ∀ i j : Fin 5, ∃ l, l ≠ i ∧ l ≠ j) i j
  let A := ({changeBit β i,changeBit β j,β} : Finset _)
  have s : ∀ γ ∈ A, γ l = β l := by
    intro γ m
    simp only [A,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl <;> simp [changeBit,a,b]
  have k := h.half A l (β l) s
  simpa [A,apart_change,change_index β u] using k

lemma evenRead.four (h : evenRead M) (β : Fin 5 → Bool) (u : i ≠ j) (v : s ≠ i) :
    2 * (M (changeBit (changeBit β i) s) +
         (M (changeBit β i) + (M (changeBit β j) + M β))) ≤ ∑ β, M β := by
  obtain ⟨l,a,b,c⟩ := (by decide : ∀ i j k : Fin 5, ∃ l, l ≠ i ∧ l ≠ j ∧ l ≠ k) i j s
  let A := ({changeBit (changeBit β i) s,changeBit β i,changeBit β j,β} : Finset _)
  have w : ∀ γ ∈ A, γ l = β l := by
    intro γ m
    simp only [A,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl <;> simp [changeBit,a,b,c]
  have k := h.half A l (β l) w
  simpa [A,apart_change,change_index β u,double_other β v,double_start β v] using k

end Frontier

end Xinghan.Plane
