import RimProbeLoadEdges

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

def leadsOut (R : V → V → Prop) (W U : Finset V) : Prop :=
  ∀ J, U ⊆ J → J ⊆ W → J ≠ W → ∃ v ∈ W, v ∉ J ∧ ∃ w ∈ J, R v w

theorem edgeEnds_grow {U : Finset V} (z : Neighbours R) (s : U ⊆ W) (t : leadsOut R W U) :
    2 * W.card + edgeEnds R U ≤ edgeEnds R W + 2 * U.card := by
  by_cases e : U = W
  · subst U
    omega
  obtain ⟨i,d,n,j,g,a⟩ := t U (fun _ h => h) s e
  have r : leadsOut R W (insert i U) :=
    fun J v => t J (fun _ h => v (Finset.mem_insert_of_mem h))
  have u := edgeEnds_grow z (Finset.insert_subset d s) r
  rw [Finset.card_insert_of_notMem n,edgeEnds_insert z n] at u
  have b : 0 < (friends R U i).card := Finset.card_pos.mpr ⟨j,friend_mem.mpr ⟨g,a⟩⟩
  omega
termination_by W.card - U.card
decreasing_by
  have m := Finset.card_le_card (Finset.insert_subset d s)
  rw [Finset.card_insert_of_notMem n] at m ⊢
  omega

end Frontier

end Xinghan.Plane
