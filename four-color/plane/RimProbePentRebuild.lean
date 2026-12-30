import RimProbePentOptimal

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Canopy
variable {A : Fin 5 → ℤ} {m k c : ℤ} {i j : Fin 5}


variable {B : Fin 5 → ℤ}

/-- Simultaneous reconstruction. The two sequences are both produced
    from the very same single, adjacent-pair, wheel and empty counts. -/
def CommonDeck (A B : Fin 5 → ℤ) (e w : ℤ) : Prop :=
  0 ≤ e ∧ 0 ≤ w ∧ ∃ u v : Fin 5 → ℤ, (∀ j, 0 ≤ u j) ∧ (∀ j, 0 ≤ v j) ∧
    (∀ j, A j = w + u j + v j + v (j+4)) ∧
    (∀ j, B j = e + u j + u (j+2) + u (j+4) + v (j+4))

theorem common_deck_iff {e w : ℤ} (l : ∀ i, B i + A (i+1) + A (i+3) = m) :
    CommonDeck A B e w ↔ PentDeck m A e w := by
  have t (u v : Fin 5 → ℤ) (d : ∀ i, A i = w + u i + v i + v (i+4)) (i : Fin 5) :
      (B i = e + u i + u (i+2) + u (i+4) + v (i+4)) ↔
        (∑ j, u j) + (∑ j, v j) = m-e-2*w := by
    have c := l i
    rw [d (i+1),d (i+3),(by decide : ∀ s : Fin 5, s+1+4 = s) i,
      (by decide : ∀ s : Fin 5, s+3+4 = s+2) i] at c
    rw [pent_five_sum u i,pent_five_sum v i]
    omega
  constructor
  · rintro ⟨b,c,u,v,p,q,d,z⟩
    exact ⟨b,c,u,v,p,q,(t u v d 0).mp (z _),fun i => by
      change A i - w = _
      rw [d];omega⟩
  rintro ⟨b,c,u,v,p,q,g,z⟩
  have d (i) : A i = w + u i + v i + v (i+4) := by
    have a : A i - w = _ := z i
    omega
  exact ⟨b,c,u,v,p,q,d,fun i => (t u v d i).mpr g⟩

end Frontier

end Xinghan.Plane
