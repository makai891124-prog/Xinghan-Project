import RimProbePipeAcross

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Pairing
variable {V D : Type} [Fintype D] {R : V → V → Prop} {S : Finset V}
variable {G : Hypermap D} {k : D → V}
variable {z : S → Hue} {e a d : D}

def FlatPrint.justEdge (p : FlatPrint R S G k) (z : S → Hue) (e : D) : Prop :=
  z (p.tag e) = z (p.tag (G.edge e)) ∧
  ∀ d, z (p.tag d) = z (p.tag (G.edge d)) → d = e ∨ d = G.edge e

theorem FlatPrint.open_pair (p : FlatPrint R S G k) (h : G.Cubic)
    (a : p.justEdge z e) : openPairFlow G (p.current z) e := by
  refine ⟨p.stream z,p.split_site h _,?_,p.zero h a.1,?_,?_⟩
  · rw [FlatPrint.current,a.1,hueStep.dead]
  · apply p.zero h
    rw [p.draw.flip]
    exact a.1.symm
  intro i x y
  have t : sourceAt G (atSite G i) = i := at_site G i
  rw [←t]
  refine p.steady h ?_
  intro d b g
  rcases a.2 d g with rfl|rfl
  · exact x (b.trans t).symm
  exact y (b.trans t).symm

theorem FlatPrint.clipped (p : FlatPrint R S G k) (h : G.PlainCubic)
    (a : p.justEdge z e) :
    oneOff G (sendOne G (p.current z) e) (plugSign G (p.current z) e) e :=
  (p.open_pair h.cubic a).plug h

end Frontier

end Xinghan.Plane
