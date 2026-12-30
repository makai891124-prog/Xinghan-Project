import RimProbePentDomino

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical
variable {A : Fin 5 → ℤ} {m k c : ℤ} {i j : Fin 5}


/-- Occupy m slots. Each carries either one mark or marks at the two
    ends of a single side. Counts, not probability weights, are used. -/
def ShortDeck (m : ℤ) (A : Fin 5 → ℤ) : Prop :=
  ∃ u v : Fin 5 → ℤ, (∀ j, 0 ≤ u j) ∧ (∀ j, 0 ≤ v j) ∧
    (∑ i, u i) + (∑ i, v i) = m ∧ ∀ j, A j = u j + v j + v (j+4)

lemma ShortDeck.put (g : ShortDeck (m-1) (fun j => A j - domino i j)) :
    ShortDeck m A := by
  obtain ⟨u,v,b,c,r,d⟩ := g
  refine ⟨u,(fun j => v j + pointFive i j),b,fun j => add_nonneg (c j) ?_,?_,?_⟩
  · unfold pointFive
    split <;> decide
  · rw [Finset.sum_add_distrib,point_sum]
    omega
  intro j
  have f := d j
  unfold domino at f
  have t : pointFive i (j+4) = pointFive (i+1) j := by
    exact (by decide : ∀ l t : Fin 5, pointFive l (t+4) = pointFive (l+1) t) i j
  dsimp only at f ⊢
  rw [t]
  omega

theorem PentBudget.short_ind (h : PentBudget m A) (a : m ≤ ∑ i, A i)
    (b : ∑ i, A i ≤ 2*m) (n : ℕ) (r : m ≤ n) : ShortDeck m A := by
  induction n generalizing m A with
  | zero =>
    have l := h.nonneg
    have y : (∑ i, A i) = m := by omega
    exact ⟨A,(fun _ => 0),h.left,(fun _ => le_rfl),by simp [y],fun _ => by simp⟩
  | succ n ih =>
    by_cases e : (∑ i, A i) = m
    · exact ⟨A,(fun _ => 0),h.left,(fun _ => le_rfl),by simp [e],fun _ => by simp⟩
    obtain ⟨i,p,q,d⟩ := h.pick (by omega) b
    apply ShortDeck.put (i := i)
    have eq : (∑ j, (A j - domino i j)) = (∑ j, A j) - 2 := by
      rw [Finset.sum_sub_distrib,domino_sum]
    apply ih (h.cut p q d)
    · rw [eq]; omega
    · rw [eq]; omega
    omega

theorem PentBudget.short (h : PentBudget m A) (a : m ≤ ∑ i, A i)
    (b : ∑ i, A i ≤ 2*m) : ShortDeck m A :=
  h.short_ind a b m.toNat (by omega)

end Frontier

end Xinghan.Plane
