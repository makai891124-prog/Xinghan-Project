import RimProbeOpenArc

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical
variable {V : Type} {R L : V → V → Prop} {x : V} {n : ℕ} {u : Fin n → V}
variable {a b c d i j k l : Fin n}

variable {K B S : Finset V} {v w y : V}

variable {U W : Finset V} {t : V}

lemma ApexRim.second_hit (h : ApexRim R x u) (hr : Neighbours R) (q : fence R U K)
    (m : u i ∉ K) (r : u j ∉ K) (le : i ≤ j) (d : ¬(u i ∈ U ↔ u j ∈ U))
    (t : V) : ∃ y ∈ K, R x y ∧ y ≠ t := by
  by_contra bad
  have chosen (l) (a : u l ∈ K) : u l = t := by_contra fun b => bad ⟨_,a,h.spoke l,b⟩
  by_cases g : ∃ l, i ≤ l ∧ l ≤ j ∧ u l ∈ K
  · obtain ⟨l,z,w,a⟩ := g
    apply d (h.through_zero hr q ?_)
    intro k p e
    have a0 : k = l := h.inj ((chosen k e).trans (chosen l a).symm)
    subst k
    rcases p with a|b
    · exact m ((le_antisymm a z) ▸ e)
    exact r ((le_antisymm w b) ▸ e)
  exact d (h.along hr q le (fun l b c a => g ⟨l,b,c,a⟩))

lemma FullFan.hit (h : FullFan R x u) (hr : Neighbours R) (q : fence R U K)
    (o : R x v) (p : R x w) (a : v ∈ U) (b : w ∉ U)
    (m : v ∉ K) (r : w ∉ K) (t : V) : ∃ y ∈ K, R x y ∧ y ≠ t := by
  obtain ⟨i,rfl⟩ := h.full _ o
  obtain ⟨j,rfl⟩ := h.full _ p
  rcases le_total i j with d|d
  · exact h.toApexRim.second_hit hr q m r d (fun e => b (e.mp a)) t
  exact h.toApexRim.second_hit hr q r m d (fun e => b (e.mpr a)) t

end Frontier

end Xinghan.Plane
