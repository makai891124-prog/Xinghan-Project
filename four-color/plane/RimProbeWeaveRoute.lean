import RimProbeWeaveGuard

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

theorem closestSolo.retarget (p : closestSolo R z t x y u v) (a : z x ≠ t u)
    (b : soloPaint R f x y) (c : soloPaint R g u v)
    (s : (edits f g).card ≤ (edits z t).card) (d : f x ≠ g u) :
    closestSolo R f g x y u v := by
  refine ⟨b,c,?_⟩
  intro l w h k e r
  exact s.trans (p.both a h k (fun q => d (e.symm.trans (q.trans r))))

theorem panelFill.le (k : panelFill R z I f) (l : panelFill R t I g) :
    (splitCost z t I f g).card ≤ (splitCost z t I z t).card ↔
      (edits (refillPanel z I f) (refillPanel t I g)).card ≤ (edits z t).card := by
  have d := Finset.card_sdiff_add_card_inter (edits z t) (jointPanel z t I)
  have h := Finset.card_sdiff_add_card_inter
    (edits (refillPanel z I f) (refillPanel t I g)) (jointPanel z t I)
  rw [Finset.inter_comm] at d
  rw [k.edits_off l,Finset.inter_comm,panelFill.edits_on] at h
  rw [show splitCost z t I z t = jointPanel z t I ∩ edits z t from rfl]
  omega
end Frontier

end Xinghan.Plane
