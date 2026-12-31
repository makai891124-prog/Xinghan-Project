import RimProbePipeOpposite

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Pairing
variable {D : Type} [Fintype D] {G : Hypermap D}
variable {f g : D → ℤ} {b : Site G → ℤ} {e : D}
variable {U W : Finset (Site G)} {i j k : Site G}

variable {s : Site G → Bool} {M H : D → Bool}

variable {u v : Site G}

/-- A single edge joins the sites whose signed demands are off by one. -/
structure oneOff (G : Hypermap D) (f : D → ℤ) (s : Site G → Bool) (e : D) : Prop where
  near : shortByOne G f (signLoad s) (sourceAt G e) (targetAt G e)
  out : s (sourceAt G e) = true
  back : s (targetAt G e) = false
  full : f e = 1

theorem oneOff.two (h : G.PlainCubic) (p : oneOff G f s e)
    (c : ¬∃ t : Site G → Bool, fitsCuts G (signLoad t)) :
    ∃ U W, oneBarrier G f (sourceAt G e) (targetAt G e) U ∧
      restCap G f W = 2 ∧ returningGate G f e W ∧
      ∀ d, sourceAt G d ∈ U \ W → targetAt G d ∈ W \ U → d = e := by
  have b : ¬fitsCuts G (signLoad s) := fun k => c ⟨_,k⟩
  obtain ⟨U,u⟩ := not_not.mp (mt (p.near.pass h).mpr b)
  obtain ⟨W,a,d⟩ := p.near.returning h p.out p.back p.full (fun k => c ⟨_,k⟩)
  exact ⟨U,W,u,a,d,u.only h.plain p.near.toUnitStream d⟩

end Frontier

end Xinghan.Plane
