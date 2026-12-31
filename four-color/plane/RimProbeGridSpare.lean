import RimProbeGridSpace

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

/-- If the marked colours differ, the comparison is valid against any
    other colour distinct from the first one. -/
theorem closestSolo.swap_bound (p : closestSolo R z t x y x y)
    (a : z x ≠ t x) (k : r ≠ z x) :
    (edits z t).card ≤ (huePile z (z x)).card + (huePile z r).card := by
  let e := Equiv.swap (z x) r
  have h : z x ≠ e (z x) := by rw [show e (z x) = r from Equiv.swap_apply_left _ _];exact k.symm
  have d := p.other a (p.fst.rename e.injective) h
  have sub : edits z (e ∘ z) ⊆ huePile z (z x) ∪ huePile z r := by
    intro i g
    rw [Finset.mem_union,huePile.mem,huePile.mem]
    by_contra! q
    exact edits.mem.mp g (Equiv.swap_apply_of_ne_of_ne q.1 q.2).symm
  exact d.trans ((Finset.card_le_card sub).trans (Finset.card_union_le _ _))

lemma huePile.partition (z : S → Hue) :
    (∑ r, (huePile z r).card) = S.card := by
  have s : Finset.univ.biUnion (huePile z) = Finset.univ := by
    ext i
    exact iff_of_true (Finset.mem_biUnion.mpr ⟨z i,Finset.mem_univ _,mem.mpr rfl⟩)
      (Finset.mem_univ _)
  have p : Set.PairwiseDisjoint (↑(Finset.univ : Finset Hue) : Set Hue) (huePile z) := by
    intro r _ u _ a
    exact Finset.disjoint_left.mpr (fun _ h k => a ((mem.mp h).symm.trans (mem.mp k)))
  rw [←Finset.card_biUnion p,s,Finset.card_univ,Fintype.card_coe]

end Frontier

end Xinghan.Plane
