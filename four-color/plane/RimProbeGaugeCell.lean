import RimProbeClockSite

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

def richWord (M : (Fin 5 → Bool) → ℤ) := ∀ β, M β = 0 ∨ 8 ≤ M β

def cellPiece (M : (Fin 5 → Bool) → ℤ) (i j : Fin 5) (c d : Bool)
    (β : Fin 5 → Bool) := if β i = c ∧ β j = d then M β else 0

lemma richWord.nonneg (h : richWord M) (i j : Fin 5) (c d : Bool)
    (β : Fin 5 → Bool) : 0 ≤ cellPiece M i j c d β := by
  have a := h β
  unfold cellPiece
  split <;> omega

theorem richWord.cell (h : richWord M) (u : 0 < twinMass M i j c d) :
    8 ≤ twinMass M i j c d := by
  let F := cellPiece M i j c d
  change 0 < ∑ β, F β at u
  obtain ⟨β,v⟩ : ∃ β, 0 < F β := by
    by_contra! n
    exact (not_lt_of_ge (Finset.sum_nonpos (fun β _ => n β))) u
  apply le_trans _ (Finset.single_le_sum (f:=F)
    (fun γ _ => h.nonneg i j c d γ) (Finset.mem_univ β))
  have a := h β
  unfold F cellPiece at v ⊢
  split at v <;> rename_i t
  · rw [ite_eq_left t]
    omega
  omega

theorem richWord.share (h : richWord M) (a : 0 < M β) (b : 0 < M γ)
    (n : β ≠ γ) (u : γ i = β i) (v : γ j = β j) :
    16 ≤ twinMass M i j (β i) (β j) := by
  let F := cellPiece M i j (β i) (β j)
  change 16 ≤ ∑ η, F η
  have w : ∑ η ∈ ({β,γ} : Finset _), F η ≤ ∑ η, F η :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun η _ _ => h.nonneg _ _ _ _ η)
  have l := h β
  have r := h γ
  simp [F,cellPiece,n,u,v] at w
  unfold F cellPiece
  omega
end Frontier

end Xinghan.Plane
