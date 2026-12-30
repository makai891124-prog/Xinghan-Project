import RimProbeDuoThin

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {R : V → V → Prop} {x y v : V} {S : Finset V}
variable {p q : Fin 5 → V} {f : V → Hue}

variable [Fintype V]

theorem FiveDuo.no_wings (h : FiveDuo R S x p q)
    (l : (friends R S (p 0)).card = 5) (r : (friends R S (p 2)).card = 5) : False := by
  have j := h.around.hexagon h.graph.simple h.graph.drawn h.joined
  obtain ⟨v,w⟩ := h.thin l r
  obtain ⟨g,e,_⟩ := h.fan.some_step h.graph.toCriticalNet
  have m : Kempe.Proper (outOf R (duoSet x p)) g := by
    intro i k a
    exact rim_rows.mp e ⟨fun t => a.2.1 (in_duo.mpr (.inl t)),fun t => a.2.2 (in_duo.mpr (.inl t)),a.1⟩
  obtain ⟨_,_,c,d,b⟩ := diamond_return j h.unique v w m
  exact h.impossible c d b

theorem FullFan.no_diamond (h : FullFan R x p) (z : MaximalNet R S)
    (l : (friends R S (p 0)).card = 5) (m : (friends R S (p 1)).card = 5)
    (r : (friends R S (p 2)).card = 5) : False := by
  obtain ⟨q,g⟩ := h.outer_ring (by decide) z
  have a : FiveDuo R S x p q := ⟨z,h,g,m⟩
  exact a.no_wings l r

theorem FullFan.no_triple_five (h : FullFan R x p) (z : MaximalNet R S)
    (i : Fin 5) (l : (friends R S (p i)).card = 5) (m : (friends R S (p (i+1))).card = 5)
    (r : (friends R S (p (i+2))).card = 5) : False :=
  (h.rotate_five i).no_diamond z (by simpa only [ringShift,add_zero] using l) m r
end Frontier

end Xinghan.Plane
