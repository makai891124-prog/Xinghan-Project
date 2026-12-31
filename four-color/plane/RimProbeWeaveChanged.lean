import RimProbeWeaveCost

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

theorem winSites.identity (z t : S → Hue) (g : Injective σ) (U W : S → Prop) :
    edits z t \ edits (recolourOn z σ U) (recolourOn t σ W) = winSites z t σ U W := by
  ext i
  rw [Finset.mem_sdiff,edits.mem,edits.mem,not_not,mem]
  by_cases k : z i = t i
  · simp [k]
  by_cases b : U i <;> by_cases c : W i
  · rw [recolourOn.in_set b,recolourOn.in_set c]
    simp [k,g.eq_iff,b,c]
  · rw [recolourOn.in_set b,recolourOn.out_set c]
    simp [k,b,c]
  · rw [recolourOn.out_set b,recolourOn.in_set c]
    simp [k,b,c,eq_comm]
  rw [recolourOn.out_set b,recolourOn.out_set c]
  simp [k,b,c]

theorem closestSolo.charge (m : Neighbours R) (p : closestSolo R z t x y u v)
    (a : z x ≠ t u) (g : Injective σ) (h : pairedMask R z t x y u v σ U W) :
    (winSites z t σ U W).card ≤ ((paySites z t σ).filter (splitRead U W)).card := by
  rw [←winSites.identity z t g,←paySites.identity]
  exact p.balance m a g h
end Frontier

end Xinghan.Plane
