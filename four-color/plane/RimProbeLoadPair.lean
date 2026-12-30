import RimProbeLoadGrow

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

def bothSites (S : Finset V) (f : V → Hue) (l r : Hue) := S.filter (Two f l r)

def pairCost (R : V → V → Prop) (S : Finset V) (f : V → Hue) (l r : Hue) : ℤ :=
  2 * ((bothSites S f l r).card : ℤ) - edgeEnds R (bothSites S f l r)

def heldBy (R : V → V → Prop) (S : Finset V) (x : V) (f : V → Hue)
    (l r : Hue) (U : Finset V) : Prop :=
  ∀ D : V → Prop, Closed (omitAt R x) f l r D →
    (∃ v ∈ S.erase x, D v) → ∃ w ∈ U, D w

lemma pair_bound_by (z : CriticalNet R S) (m : heldBy R S x f l r₀ U) :
    pairCost R (S.erase x) f l r₀ ≤ 2 * (U.card:ℤ) := by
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
  have y := edgeEnds_grow z.simple Finset.inter_subset_left e
  have t := Finset.card_le_card (show W ∩ U ⊆ U from Finset.inter_subset_right)
  change 2 * (W.card:ℤ) - edgeEnds R W ≤ _
  omega

end Frontier

end Xinghan.Plane
