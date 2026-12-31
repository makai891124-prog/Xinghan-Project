import RimProbePipeRecord

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Pairing
variable {V D : Type} [Fintype D] {R : V → V → Prop} {S : Finset V}
variable {G : Hypermap D} {k : D → V}
variable {z : S → Hue} {e a d : D}

theorem FlatPrint.near (p : FlatPrint R S G k) (h : G.PlainCubic)
    (t : CriticalNet R S) (e : D) :
    ∃ z, p.justEdge z e ∧ oneOff G (sendOne G (p.current z) e)
      (plugSign G (p.current z) e) e := by
  obtain ⟨z,u⟩ := p.single t e
  exact ⟨z,u,p.clipped h u⟩

theorem FlatPrint.two_cuts (p : FlatPrint R S G k) (h : G.PlainCubic)
    (t : CriticalNet R S) (q : p.justEdge z e) :
    let f := sendOne G (p.current z) e
    ∃ U W, oneBarrier G f (sourceAt G e) (targetAt G e) U ∧
      restCap G f W = 2 ∧ returningGate G f e W ∧
      ∀ d, sourceAt G d ∈ U \ W → targetAt G d ∈ W \ U → d = e :=
  (p.clipped h q).two h (p.excluded t h)

theorem FlatPrint.one_loss (p : FlatPrint R S G k) (h : G.PlainCubic)
    (t : CriticalNet R S) (q : p.justEdge z e)
    {g : D → ℤ} (b : bestDemand G (signLoad (plugSign G (p.current z) e)) g) :
    missedDemand G (signLoad (plugSign G (p.current z) e)) g = 1 :=
  (p.clipped h q).near.minimum h (fun c => p.excluded t h ⟨_,c⟩) b

end Frontier

end Xinghan.Plane
