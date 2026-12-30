import RimProbeScaleExtra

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

def stepMass (U W : Fin 5 → Finset V) :=
  ∑ i, ((U i).card + (W i).card)

theorem StarTransfer.seven_plus (t : StarTransfer R S a U W) (z : CriticalNet R S)
    (r : 7 ≤ (friends R S a).card) : 13 ≤ stepMass U W := by
  have y := t.people
  unfold stepMass
  by_cases m : (friends R S a).card ≤ 7
  · have l : (extraSlots W).Nonempty := by
      by_contra e
      have h (i) (_ : i ∈ Finset.univ) : (W i).card ≤ 1 := by
        by_contra! d
        exact e ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,d⟩⟩
      have b : (friends R S a).card ≤ ∑ _i : Fin 5, 1 := t.sites.trans (Finset.sum_le_sum h)
      simp at b
      omega
    have s := Finset.card_pos.mpr (l.mono (t.both_extra z m))
    omega
  omega

theorem StarTransfer.sixteen (t : StarTransfer R S a U W) (z : CriticalNet R S)
    (r : (friends R S a).card = 6) (q : 3 ≤ (extraSlots W).card) :
    16 ≤ stepMass U W ∧ 29 ≤ ∑ i, branchLoad R S (U i) := by
  have l := t.min_pair
  have d := Finset.card_le_card (t.both_extra z (by omega))
  have k := t.weight z
  unfold stepMass
  omega

theorem StarTransfer.fourteen [Fintype V] (t : StarTransfer R S a U W) (z : MaximalNet R S)
    (r : (friends R S a).card = 5) (q : ∀ v, R a v → (friends R S v).card ≤ 7) :
    14 ≤ stepMass U W := by
  have l := t.min_pair
  obtain ⟨g,_,e⟩ := t.separated
  have d := Finset.card_le_card (extraSlots.cover z.toCriticalNet t.first t.last t.equal g
    (fun i => (e i).2) (fun i => q _ (e i).1))
  have w := t.five z r
  unfold stepMass
  omega
end Frontier

end Xinghan.Plane
