import RimProbeEvenTarget

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Pairing
variable {D : Type} [Fintype D] {G : Hypermap D}
variable {f g : D → ℤ} {b : Site G → ℤ} {e : D}
variable {U W : Finset (Site G)} {i j k : Site G}

abbrev sourceAt (G : Hypermap D) (e : D) := Xinghan.Plane.site G e
abbrev targetAt (G : Hypermap D) (e : D) := sourceAt G (G.edge e)

structure UnitStream (G : Hypermap D) (f : D → ℤ) : Prop where
  anti : ∀ e, f (G.edge e) = - f e
  le : ∀ e, f e ≤ 1

omit [Fintype D] in
lemma UnitStream.lower (p : UnitStream G f) (e : D) : -1 ≤ f e := by
  have a := p.le (G.edge e)
  rw [p.anti] at a
  omega

def sendOne (G : Hypermap D) (f : D → ℤ) (e a : D) : ℤ :=
  f a + (if a = e then 1 else 0) - (if a = G.edge e then 1 else 0)

lemma UnitStream.send (p : UnitStream G f) (h : G.Plain) (a : f e < 1) :
    UnitStream G (sendOne G f e) := by
  constructor
  · intro d
    have k : G.edge d = e ↔ d = G.edge e :=
      ⟨fun t => by rw [←t,G.plain_eq h],fun t => by rw [t,G.plain_eq h]⟩
    have u : G.edge d = G.edge e ↔ d = e := G.edgeI.eq_iff
    simp only [sendOne,p.anti,k,u]
    ring
  intro d
  have t := p.le d
  unfold sendOne
  split_ifs with q z
  all_goals first | omega | subst d; omega

end Frontier

end Xinghan.Plane
