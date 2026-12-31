import RimProbePipeEdgeTest

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Pairing
variable {D : Type} [Fintype D] {G : Hypermap D}
variable {f g : D → ℤ} {b : Site G → ℤ} {e : D}
variable {U W : Finset (Site G)} {i j k : Site G}

variable {s : Site G → Bool} {M H : D → Bool}

variable {a d : D} {r : D → ℤ}

/-- A step along the same face or across a saturated edge. -/
def crestStep (G : Hypermap D) (f : D → ℤ) (a d : D) : Prop :=
  G.cface a d ∨ (f a = 1 ∧ d = G.edge a)

def crestLoop (G : Hypermap D) (f : D → ℤ) (e : D) : Prop :=
  connect (crestStep G f) (G.edge e) e

lemma oneOff.target (h : G.Cubic) (p : oneOff G f s e) (i : Site G) :
    divergence G (sendOne G f e) i = signLoad s i := by
  rw [sendOne.balance h,p.near.eq]
  ring

lemma sendOne.anti (h : G.Plain) (p : UnitStream G f) (e x : D) :
    sendOne G f e (G.edge x) = - sendOne G f e x := by
  have k : G.edge x = e ↔ x = G.edge e :=
    ⟨fun t => by rw [←t,G.plain_eq h],fun t => by rw [t,G.plain_eq h]⟩
  have u : G.edge x = G.edge e ↔ x = e := G.edgeI.eq_iff
  simp only [sendOne,p.anti,k,u]
  ring

lemma oneOff.spike (h : G.Plain) (p : oneOff G f s e) : sendOne G f e e = 2 := by
  have w := (G.plainP.mp h e (Set.mem_univ _)).2
  simp [sendOne,p.full,w.symm]

omit [Fintype D] in
lemma oneOff.tops (p : oneOff G f s e) (q : f a = 1) :
    1 ≤ sendOne G f e a := by
  have n : a ≠ G.edge e := by
    intro t
    rw [t,p.near.anti,p.full] at q
    omega
  simp [sendOne,n,q]
  split <;> omega

end Frontier

end Xinghan.Plane
