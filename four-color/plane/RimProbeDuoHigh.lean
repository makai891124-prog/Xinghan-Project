import RimProbeDuoLow

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe
variable {V : Type} {R : V → V → Prop} {x a b c : V} {p y q : Fin 5 → V} {S : Finset V}
variable {f g : V → Hue} {l d e : Hue} {n : ℕ} {B : ℕ → V → Hue} {β : Fin 5 → Bool}

open Xinghan.Ten

variable {U W : Fin 5 → Finset V} {i j : Fin 5} {A D : Finset V}

def extraSlots (U : Fin 5 → Finset V) :=
  Finset.univ.filter fun i => 2 ≤ (U i).card

theorem StarTransfer.six (m : StarTransfer R S a U W) (z : CriticalNet R S)
    (r : (friends R S a).card = 6) : 1 ≤ (extraSlots U).card := by
  by_contra! l
  have w (i : Fin 5) (_ : i ∈ Finset.univ) : (W i).card ≤ 1 := by
    have j : (U i).card ≤ 1 := by
      by_contra! t
      have v := Finset.card_pos.mpr
        (show (extraSlots U).Nonempty from ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,t⟩⟩)
      omega
    obtain ⟨g,_,u⟩ := m.separated
    rw [(m.low z r.le j (u i).2).1]
    simp
  have b : (friends R S a).card ≤ ∑ _i : Fin 5, 1 := m.sites.trans (Finset.sum_le_sum w)
  simp [r] at b

theorem StarTransfer.five [Fintype V] (m : StarTransfer R S a U W) (z : MaximalNet R S)
    (r : (friends R S a).card = 5) : 2 ≤ (extraSlots U).card := by
  obtain ⟨g,l,t⟩ := m.separated
  obtain ⟨p,h⟩ := z.fan (m.first _ (m.root 0)) r
  obtain ⟨i,j,w,v,y⟩ := h.two_higher z
  have c : Finset.univ.image g = friends R S a := by
    apply Finset.eq_of_subset_of_card_le
    · intro u r
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp r
      exact friend_mem.mpr ⟨m.last _ (t k).2,(t k).1⟩
    rw [Finset.card_image_of_injective _ l,Finset.card_univ,Fintype.card_fin,r]
  have d (k : Fin 5) (u : 5 < (friends R S (p k)).card) : ∃ s ∈ extraSlots U, g s = p k := by
    have y : p k ∈ friends R S a := friend_mem.mpr ⟨(z.names _ _ (h.spoke k)).2,h.spoke k⟩
    rw [← c] at y
    obtain ⟨s,w,b⟩ := Finset.mem_image.mp y
    refine ⟨s,Finset.mem_filter.mpr ⟨w,?_⟩,b⟩
    by_contra! j
    have e := (m.low z.toCriticalNet (by omega) (i:=s) (by omega) (t s).2).2
    rw [b,r] at e
    omega
  obtain ⟨s,u,e⟩ := d i v
  obtain ⟨q,n,o⟩ := d j y
  exact Finset.one_lt_card.mpr
    ⟨s,u,q,n,fun a => w (h.inj (e.symm.trans ((congrArg g a).trans o)))⟩
end Frontier

end Xinghan.Plane
