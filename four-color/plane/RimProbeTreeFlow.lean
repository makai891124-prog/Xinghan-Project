import RimProbeTreeLimits

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe Xinghan.Ten
variable {V : Type} {R : V → V → Prop} {x a b c v w : V} {p q y : Fin 5 → V}
variable {S K U W : Finset V} {f g : V → Hue} {β : Fin 5 → Bool}
variable {B : ℕ → V → Hue} {n : ℕ}


variable {t : Time} {U₀ : V → Stamp} {Q H : ℕ → V → Hue}
variable {N m j : ℕ} {i : Fin 5}

variable {E : V → V → Prop} {F : V → Prop} {A D : Finset V}
variable {P : V × V → Prop}


variable {l r₀ : Hue}

theorem heldBy.grows (z : CriticalNet R S) (m : heldBy R S x f l r₀ U) :
    U ⊆ bothSites (S.erase x) f l r₀ →
    leadsOut R (bothSites (S.erase x) f l r₀) U := by
  intro k
  let W := bothSites (S.erase x) f l r₀
  have e : leadsOut R W (W ∩ U) := by
    intro J a b d
    by_contra k
    let D := fun v => v ∈ W ∧ v ∉ J
    have u : Closed (omitAt R x) f l r₀ D := by
      refine ⟨fun t => (Finset.mem_filter.mp t.1).2,?_⟩
      intro i j t adj two
      have r : R i j := adj.elim (fun c => c.2.2) fun c => z.simple.back _ _ c.2.2
      have w : j ≠ x := adj.elim (fun c => c.2.1) fun c => c.1
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨w,(z.names _ _ r).2⟩,two⟩,
        fun y => k ⟨i,t.1,t.2,j,y,r⟩⟩
    have t : ¬W ⊆ J := fun c => d (Finset.Subset.antisymm b c)
    obtain ⟨v,g,n⟩ := Finset.not_subset.mp t
    obtain ⟨w,y,h,o⟩ := m D u ⟨v,(Finset.mem_filter.mp g).1,g,n⟩
    exact o (a (Finset.mem_inter.mpr ⟨h,y⟩))
  have v : W ∩ U = U := Finset.inter_eq_right.mpr k
  rwa [v] at e

lemma netArcs.book (R : V → V → Prop) (A : Finset V) :
    (netArcs R A).card = edgeEnds R A := by
  calc
    _ = ∑ a ∈ A ×ˢ A, if R a.1 a.2 then 1 else 0 := by simp [netArcs,Finset.sum_boole]
    _ = _ := by
      rw [Finset.sum_product]
      simp [edgeEnds,friends,Finset.sum_boole]

lemma passingArcs.moved (t : markRun R x B) :
    passingArcs R x S B n ⊆ netArcs R (recolouredSet S x (B n) (B (n+10))) := by
  rintro ⟨a,b⟩ u
  obtain ⟨m,l⟩ := Finset.mem_filter.mp u
  obtain ⟨d,e,r⟩ := netArcs.mem.mp m
  have p := t.apart n _ _ r
  have q := t.apart (n+10) _ _ r
  refine netArcs.mem.mpr ⟨recolouredSet.mem.mpr ⟨r.1,d,?_⟩,recolouredSet.mem.mpr
    ⟨r.2.1,e,?_⟩,r.2.2⟩
  · intro k
    rcases l with v|v
    · exact q ((k.symm.trans v.1).trans v.2.symm)
    exact p ((k.trans v.2).trans v.1.symm)
  intro k
  rcases l with v|v
  · exact p (v.1.trans (k.trans v.2).symm)
  exact q (v.2.trans (k.symm.trans v.1).symm)
end Frontier

end Xinghan.Plane
