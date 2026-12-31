import RimProbeWeaveKeep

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

theorem pairedMask.distinct (h : pairedMask R z t x y u v σ U W) (g : Injective σ)
    (a : z x ≠ t u) :
    recolourOn z σ U x ≠ recolourOn t σ W u := by
  by_cases b : U x
  · rw [recolourOn.in_set b]
    by_cases c : W u
    · rw [recolourOn.in_set c]
      exact fun e => a (g e)
    rw [recolourOn.out_set c]
    exact fun e => c (h.forward e b)
  rw [recolourOn.out_set b]
  by_cases c : W u
  · rw [recolourOn.in_set c]
    exact fun e => b (h.reverse e.symm c)
  rw [recolourOn.out_set c]
  exact a

theorem closestSolo.balance (m : Neighbours R) (p : closestSolo R z t x y u v)
    (a : z x ≠ t u) (g : Injective σ) (h : pairedMask R z t x y u v σ U W) :
    let e := edits (recolourOn z σ U) (recolourOn t σ W)
    (edits z t \ e).card ≤ (e \ edits z t).card :=
  p.both_cost a (p.fst.switch m g h.first h.xy)
    (p.snd.switch m g h.second h.uv) (h.distinct g a)
end Frontier

end Xinghan.Plane
