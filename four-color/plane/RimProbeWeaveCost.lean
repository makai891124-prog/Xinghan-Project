import RimProbeWeaveAnchor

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

theorem paySites.identity (z t : S → Hue) (σ : Hue → Hue) (U W : S → Prop) :
    edits (recolourOn z σ U) (recolourOn t σ W) \ edits z t =
      (paySites z t σ).filter (splitRead U W) := by
  ext i
  rw [Finset.mem_sdiff,edits.mem,edits.mem,not_not,Finset.mem_filter,mem]
  by_cases k : z i = t i
  · by_cases b : U i <;> by_cases c : W i
    · rw [recolourOn.in_set b,recolourOn.in_set c]
      simp [splitRead,b,c,k]
    · rw [recolourOn.in_set b,recolourOn.out_set c]
      simp [splitRead,b,c,k]
    · rw [recolourOn.out_set b,recolourOn.in_set c]
      simp [splitRead,b,c,k,ne_comm]
    rw [recolourOn.out_set b,recolourOn.out_set c]
    simp [splitRead,b,c,k]
  simp [k]
end Frontier

end Xinghan.Plane
