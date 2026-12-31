import RimProbePipeBound

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Pairing
variable {D : Type} [Fintype D] {G : Hypermap D}
variable {f g : D → ℤ} {b : Site G → ℤ} {e : D}
variable {U W : Finset (Site G)} {i j k : Site G}

def fitsCuts (G : Hypermap D) (b : Site G → ℤ) :=
  (∑ i, b i) = 0 ∧ ∀ U, wholeLoad b U ≤ unitBorder G U

theorem fitsCuts.iff (h : G.PlainCubic) (b : Site G → ℤ) :
    fitsCuts G b ↔ ∃ f, UnitStream G f ∧ ∀ i, divergence G f i = b i := by
  constructor
  · rintro ⟨t,a⟩
    obtain ⟨f,U,p,q,_⟩ := stream_minimax h b
    refine ⟨f,p,(missedDemand.zero h p t).mp (le_antisymm ?_ (missedDemand.nonneg _ _ _))⟩
    rw [q,cutDefect]
    exact sub_nonpos.mpr (a U)
  rintro ⟨f,p,a⟩
  have t := p.total h
  simp only [a] at t
  refine ⟨t,fun U => sub_nonpos.mp ?_⟩
  exact (p.lower_cut h b U).trans ((missedDemand.zero h p t).mpr a).le

end Frontier

end Xinghan.Plane
