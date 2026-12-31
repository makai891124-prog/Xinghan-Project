import RimProbePipeShort

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Pairing
variable {V D : Type} [Fintype D] {R : V → V → Prop} {S : Finset V}
variable {G : Hypermap D} {k : D → V}
variable {z : S → Hue} {e a d : D}

theorem FlatPrint.no_bridge (p : FlatPrint R S G k) : G.PlanarBridgeless := by
  refine ⟨p.draw.planar,?_⟩
  rintro ⟨e,c⟩
  exact p.other e (Subtype.ext ((p.draw.region e _).mpr c))

/-- Every ordered edge admits a balanced sign assignment with a unit
    discrepancy localized to that edge. -/
def nearEverywhere (G : Hypermap D) :=
  ∀ e : D, ∃ (f : D → ℤ) (s : Site G → Bool), oneOff G f s e

theorem FlatPrint.all_near (p : FlatPrint R S G k) (h : G.PlainCubic)
    (t : CriticalNet R S) : nearEverywhere G := by
  intro e
  obtain ⟨_,_,q⟩ := p.near h t e
  exact ⟨_,_,q⟩

def NearEveryGoal : Prop :=
  ∀ {E : Type} [Fintype E] [DecidableEq E] (G : Hypermap E),
    G.PlanarBridgeless → G.PlainCubic → nearEverywhere G →
      ∃ s : Site G → Bool, fitsCuts G (signLoad s)

end Frontier

end Xinghan.Plane
