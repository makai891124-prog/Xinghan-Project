import RimProbeGridCorner

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Pairing
variable {V D : Type} [Fintype D] {R : V → V → Prop} {S : Finset V}
variable {G : Hypermap D} {k : D → V}
variable {z : S → Hue} {e a d : D}

variable {x y w : S} {σ : Hue → Hue}
variable {t l : S → Hue} {u v i j : S} {U : S → Prop}
variable {I J H : Finset Hue} {r s : Hue}
variable {F : Finset S} {j₀ : S × S}

def fixedNodes (z t : S → Hue) : Finset S := (edits z t)ᶜ

lemma fixedNodes.mem : i ∈ fixedNodes z t ↔ z i = t i := by
  rw [fixedNodes,Finset.mem_compl,edits.mem,not_not]

/-- A minimum edit pair shares more vertices than any independent set can contain. -/
theorem closestSolo.many_fixed (m : fanFrame R S)
    (p : closestSolo R z t x y x y) (a : z x ≠ t x) :
    2*(S.card-2) < 5*(fixedNodes z t).card := by
  have b := p.fst.hub_free.small m
  rw [Finset.card_erase_of_mem (huePile.mem.mpr rfl)] at b
  have d := p.three_swaps a
  have e := m.port_size
  rw [Fintype.card_coe] at e
  have u := Finset.card_le_univ (edits z t)
  rw [Fintype.card_coe] at u
  rw [fixedNodes,Finset.card_compl,Fintype.card_coe]
  omega

theorem closestSolo.fixed_edge (m : fanFrame R S)
    (p : closestSolo R z t x y x y) (a : z x ≠ t x) :
    ∃ i j : S, R i j ∧ z i = t i ∧ z j = t j := by
  have k : ¬edgeFree R (fixedNodes z t) :=
    fun h => (not_le.mpr (p.many_fixed m a)) (h.small m)
  unfold edgeFree at k
  push Not at k
  obtain ⟨i,e,j,f,g⟩ := k
  exact ⟨i,j,g,fixedNodes.mem.mp e,fixedNodes.mem.mp f⟩

end Frontier

end Xinghan.Plane
