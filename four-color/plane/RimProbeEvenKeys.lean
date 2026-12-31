import RimProbeEvenPerfect

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Fin.CommRing Pairing
variable {V D : Type} [Fintype D] {R : V → V → Prop} {S : Finset V}
variable {G : Hypermap D} {k : D → V}
variable {r w : S → Bool} {e : S × S} {i j : D}

theorem FlatPrint.complete (p : FlatPrint R S G k) (h : G.PlainCubic)
    (d : (arcPorts R S).card + 6 = 3 * Fintype.card ↥S)
    (g : maximalBits (arcPorts R S) (S.card-2) r) (a : allEven (arcPorts R S) r) :
    ∃ w, edgeLegal (arcPorts R S) (shadeHue r w) := by
  obtain ⟨_,t⟩ := p.cover h d g a
  obtain ⟨f,c,l⟩ := auxSignal.integral p h t
  obtain ⟨w,b⟩ := p.down f c
  refine ⟨w,(arcPorts.proper p.simple).mpr ?_⟩
  intro u v s j
  have x : r u = r v := congrArg Prod.fst j
  have y : w u = w v := congrArg Prod.snd j
  obtain ⟨i,t,q⟩ := p.link (a:=u) (b:=v) s
  have z := l i (p.hit.mpr (by rw [t,q,x]))
  rw [←b,←b,t,q,y,Pairing.double] at z
  exact zero_ne_one z

end Frontier

end Xinghan.Plane
