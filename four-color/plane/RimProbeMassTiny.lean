import RimProbeMassCube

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

theorem twoDirections.large (d : twoDirections M) (h : evenRead M)
    (a : M β = 4) : 32 ≤ ∑ β, M β := by
  obtain ⟨i,_,b⟩ := d β a 0
  obtain ⟨j,c,e⟩ := d β a i
  have u := h.2.1 (changeBit β i)
  have w := h.2.1 (changeBit β j)
  have y := h.three β c.symm
  by_contra! n
  have l : M (changeBit β i) = 4 := by omega
  obtain ⟨s,v,f⟩ := d (changeBit β i) l i
  have g := h.2.1 (changeBit (changeBit β i) s)
  have t := h.four β c.symm v
  omega

lemma evenRead.tiny (h : evenRead M) (a : twinMass M i j c d = 4) :
    ∃ β, M β = 4 := by
  let F := fun β : Fin 5 → Bool => if β i = c ∧ β j = d then M β else 0
  have u : 0 < ∑ β, F β := lt_of_lt_of_eq (by decide : (0:ℤ)<4) a.symm
  have b : ∃ β, 0 < F β := by
    by_contra! n
    exact (not_lt_of_ge (Finset.sum_nonpos (fun β _ => n β))) u
  obtain ⟨β,e⟩ := b
  have w (γ) (_ : γ ∈ Finset.univ) : 0 ≤ F γ := by
    unfold F
    split
    · exact h.1 γ
    exact le_rfl
  have v : F β ≤ (4:ℤ) := (Finset.single_le_sum w (Finset.mem_univ β)).trans_eq a
  have m := h.2.1 β
  refine ⟨β,?_⟩
  unfold F at v e
  split at v <;> rename_i t
  · rw [ite_eq_left t] at e
    omega
  rw [ite_eq_right t] at e
  omega

end Frontier

end Xinghan.Plane
