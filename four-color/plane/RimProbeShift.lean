import RimProbePocketFence

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical
variable {V : Type} {R L : V → V → Prop} {x : V} {n : ℕ} {u : Fin n → V}
variable {a b c d i j k l : Fin n}

variable {K B S : Finset V} {v w y : V}
variable {w₀ : Fin 10 → V}
variable {p : Fin 5 → V}
variable {r : Fin 10}

def ringShift (p : Fin 5 → V) (i j : Fin 5) := p (i+j)
def outerShift (u : Fin 10 → V) (i : Fin 5) (j : Fin 10) := u (evenIdx i + j)

lemma same_set (x : V) (p : Fin 5 → V) (i : Fin 5) :
    petalSet x (ringShift p i) = petalSet x p := by
  ext j
  rw [petal_mem,petal_mem]
  apply or_congr_right
  exact ⟨fun ⟨k,e⟩ => ⟨i+k,e⟩,fun ⟨k,e⟩ =>
    ⟨k-i,by rw [ringShift,add_comm,sub_add_cancel];exact e⟩⟩

lemma Petals.around (h : Petals R x p w₀) (i : Fin 10) : R (w₀ i) (w₀ (i+1)) := by
  by_cases z : i = 9
  · subst i; exact h.close
  have v : ∀ j : Fin 10, j ≠ 9 → j.val + 1 = (j+1).val := by decide
  exact h.step (v _ z)

lemma Petals.shift (h : Petals R x p w₀) (i : Fin 5) :
    Petals R x (ringShift p i) (outerShift w₀ i) := by
  have ev : ∀ j : Fin 5, evenIdx (i+j) = evenIdx i + evenIdx j :=
    (show ∀ a b : Fin 5, evenIdx (a+b) = evenIdx a + evenIdx b by decide) i
  have od : ∀ j : Fin 5, oddIdx (i+j) = evenIdx i + oddIdx j :=
    (show ∀ a b : Fin 5, oddIdx (a+b) = evenIdx a + oddIdx b by decide) i
  refine ⟨fun j k e => add_left_cancel (h.inside e),fun j k e => add_left_cancel (h.outside e),
    ?_,?_,?_,?_,?_⟩
  · intro j
    rw [same_set]
    exact h.disjoint _
  · intro v
    rw [h.centre]
    exact ⟨fun ⟨k,e⟩ => ⟨k-i,by rw [ringShift,add_comm,sub_add_cancel];exact e⟩,
      fun ⟨k,e⟩ => ⟨i+k,e⟩⟩
  · intro j v
    unfold ringShift outerShift
    rw [h.side]
    unfold onSide
    simp only [add_sub_assoc,add_assoc,ev,od]
  · intro j k e
    have z : k = j+1 :=
      (show ∀ j k : Fin 10, j.val+1 = k.val → k = j+1 by decide) _ _ e
    rw [z,outerShift,outerShift,← add_assoc]
    exact h.around _
  · unfold outerShift
    rw [show evenIdx i + 0 = evenIdx i + 9 + 1 by rw [add_assoc];rfl]
    exact h.around _

end Frontier

end Xinghan.Plane
