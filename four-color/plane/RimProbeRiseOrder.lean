import RimProbeRiseLength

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

theorem closestSolo.cost (m : Neighbours R) (p : closestSolo R z t x y u v)
    (c : soloPaint R l u v) (q : keepsArcs R t l U)
    (r : U u → l u = t u) (s : U v → l v = t v) :
    ((gains z t l).filter U).card ≤ ((gains z l t).filter U).card := by
  obtain ⟨b,k⟩ := p.snd.join m c q r s
  rw [←gains.localize,←gains.reverse]
  exact gains.count (p.small _ _ p.fst b rfl k)

theorem closestSolo.path_cost (m : Neighbours R) (p : closestSolo R z t x y u v)
    (c : soloPaint R l u v) (q : keepsArcs R t l U)
    (a : l u = t u) :
    ((gains z t l).filter U).card ≤ ((gains z l t).filter U).card :=
  p.cost m c q (fun _ => a) (fun _ => c.equal.symm.trans (a.trans p.snd.equal))

end Frontier

end Xinghan.Plane
