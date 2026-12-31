import RimProbeWeavePlane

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

variable {d₁ d₂ : S → Hue} {W : S → Prop} {F H B : Finset S}

variable {I : Finset Hue} {f g : S → Hue}

/-- The omitted letter closes a directed three-letter sequence,
    even if the two neighbours are not joined by a spatial edge. -/
theorem closestSolo.triple_at {c : Hue} (m : Neighbours R)
    (p : closestSolo R z t x y x y) (a : z x ≠ t x)
    (b : c = z x ∨ c = t x) (h : z i ≠ t i) (d : z i ≠ c) (e : t i ≠ c)
    (q : ∀ j : S, z j ≠ t j → z j ≠ c → t j ≠ c → j = i) :
    ∃ j w : S, j ≠ w ∧ R i j ∧ R i w ∧
      z j = t i ∧ t j = c ∧ z w = c ∧ t w = z i := by
  have f : x ∉ ({i} : Finset S) := by
    simp only [Finset.mem_singleton]
    rintro rfl
    exact b.elim (fun k => d k.symm) (fun k => e k.symm)
  have r : y ∉ ({i} : Finset S) := by
    simp only [Finset.mem_singleton]
    rintro rfl
    exact b.elim (fun k => d (p.fst.equal.symm.trans k.symm))
      (fun k => e (p.snd.equal.symm.trans k.symm))
  have s : ({i} : Finset S) ⊆ edits z t := Finset.singleton_subset_iff.mpr (edits.mem.mpr h)
  obtain ⟨u,l,j,g,k,n⟩ := p.leave m a (Finset.singleton_nonempty _) s f r
  obtain ⟨v,o,w,g',k',n'⟩ := p.enter m a (Finset.singleton_nonempty _) s f r
  rw [Finset.mem_singleton.mp l] at n
  rw [Finset.mem_singleton.mp o] at n'
  have j₁ : z j ≠ c := fun y => e (n.2.trans y)
  have w₁ : t w ≠ c := fun y => d (n'.2.symm.trans y)
  have j₂ : t j = c := by
    by_contra y
    exact k (Finset.mem_singleton.mpr (q j (edits.mem.mp g) j₁ y))
  have w₂ : z w = c := by
    by_contra y
    exact k' (Finset.mem_singleton.mpr (q w (edits.mem.mp g') y w₁))
  exact ⟨j,w,fun y => j₁ (y.symm ▸ w₂),n.1,m.back _ _ n'.1,n.2.symm,j₂,w₂,n'.2⟩
end Frontier

end Xinghan.Plane
