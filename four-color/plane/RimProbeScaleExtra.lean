import RimProbeScaleSlots

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe
variable {V : Type} {R : V → V → Prop} {x a b c : V} {p y q : Fin 5 → V} {S : Finset V}
variable {f g : V → Hue} {l d e : Hue} {n : ℕ} {B : ℕ → V → Hue} {β : Fin 5 → Bool}

open Xinghan.Ten

variable {U W : Fin 5 → Finset V} {i j : Fin 5} {A D : Finset V}

variable {M : V → Fin 5 → Prop} {u : Fin 6 → V}

lemma extraSlots.min (v : ∀ i, (U i).Nonempty) :
    5 + (extraSlots U).card ≤ ∑ i, (U i).card := by
  have b (i) (_ : i ∈ Finset.univ) :
      1 + (if 2 ≤ (U i).card then 1 else 0) ≤ (U i).card := by
    have t := Finset.card_pos.mpr (v i)
    split <;> omega
  have d := Finset.sum_le_sum b
  rw [Finset.sum_add_distrib,extraSlots.sum_card] at d
  simpa using d

lemma extraSlots.cover (z : CriticalNet R S)
    (u : ∀ i, U i ⊆ S) (w : ∀ i, W i ⊆ S)
    (m : ∀ i, branchLoad R S (U i) = branchLoad R S (W i))
    (g : Fin 5 → V) (h : ∀ i, g i ∈ W i) (r : ∀ i, (friends R S (g i)).card ≤ 7) :
    extraSlots U ⊆ extraSlots W := by
  intro i t
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  have a : 2 ≤ (U i).card := (Finset.mem_filter.mp t).2
  have k := branchLoad.floor z (u i)
  rw [m] at k
  have v := r i
  rcases branchLoad.at_one z (w i) (h i) with l|l
  · omega
  exact l.2

theorem StarTransfer.both_extra (t : StarTransfer R S a U W) (z : CriticalNet R S)
    (m : (friends R S a).card ≤ 7) :
    extraSlots W ⊆ extraSlots U :=
  extraSlots.cover z t.last t.first (fun i => (t.equal i).symm)
    (fun _ => a) t.root (fun _ => m)

theorem StarTransfer.min_pair (t : StarTransfer R S a U W) :
    10 + (extraSlots U).card + (extraSlots W).card ≤ ∑ i, ((U i).card + (W i).card) := by
  obtain ⟨g,_,y⟩ := t.separated
  have l := extraSlots.min (U:=U) (fun i => ⟨_,t.root i⟩)
  have r := extraSlots.min (U:=W) (fun i => ⟨_,(y i).2⟩)
  rw [Finset.sum_add_distrib]
  omega
end Frontier

end Xinghan.Plane
