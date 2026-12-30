import RimProbePentPack

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Canopy
variable {A : Fin 5 → ℤ} {m k c : ℤ} {i j : Fin 5}


lemma ShortDeck.bounds (h : ShortDeck m A) :
    m ≤ ∑ i, A i ∧ (∑ i, A i) ≤ 2*m := by
  obtain ⟨u,v,c,d,e,f⟩ := h
  have t : (∑ i, A i) = ∑ i, (u i + v i + v (i+4)) :=
    Finset.sum_congr rfl fun i _ => f i
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,shift_five_mass] at t
  have l : 0 ≤ ∑ i, u i := Finset.sum_nonneg fun i _ => c i
  have r : 0 ≤ ∑ i, v i := Finset.sum_nonneg fun i _ => d i
  omega

theorem PentDeck.minimal {e w : ℤ} (h : PentDeck m A e w) :
    emptyMin m (∑ i, A i) ≤ e ∧ wheelMin m (∑ i, A i) ≤ w := by
  obtain ⟨s,d,z⟩ := h
  have t := z.bounds
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at t
  unfold emptyMin wheelMin
  omega

lemma PentBudget.no_empty (h : PentBudget m A) :
    (∃ w, PentDeck m A 0 w) ↔ m ≤ ∑ i, A i := by
  constructor
  · rintro ⟨w,p⟩
    have d := p.minimal
    unfold emptyMin at d
    omega
  intro u
  have t := h.pack
  have d : emptyMin m (∑ i, A i) = 0 := by unfold emptyMin;omega
  rw [d] at t
  exact ⟨_,t⟩

end Frontier

end Xinghan.Plane
