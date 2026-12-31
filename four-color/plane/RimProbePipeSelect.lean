import RimProbePipePulse

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Pairing
variable {D : Type} [Fintype D] {G : Hypermap D}
variable {f g : D → ℤ} {b : Site G → ℤ} {e : D}
variable {U W : Finset (Site G)} {i j k : Site G}

variable {s : Site G → Bool} {M H : D → Bool}

lemma UnitStream.triple (h : G.Cubic) (p : UnitStream G f)
    (m : ∀ i, divergence G f i = signLoad s i) (e : D) :
    oneOf (quietEdge f e) (quietEdge f (G.node e)) (quietEdge f (G.node (G.node e))) ∧
    (f e = 0 ∨ f e = poleWeight (s (sourceAt G e))) :=
  quietEdge.sum (p.lower _) (p.le _) (p.lower _) (p.le _) (p.lower _) (p.le _)
    ((divergence.flag h f e).symm.trans (m _))

theorem UnitStream.perfect (h : G.Cubic) (p : UnitStream G f)
    (m : ∀ i, divergence G f i = signLoad s i) : Perfect G (quietEdge f) := by
  refine ⟨?_,fun e => (p.triple h m e).1⟩
  intro e
  simp [quietEdge,p.anti]

theorem UnitStream.contains (h : G.Cubic) (p : UnitStream G f)
    (m : ∀ i, divergence G f i = signLoad s i) (e : D)
    (a : sameEnds G s e = true) : quietEdge f e = true := by
  have k := (p.triple h m e).2
  have t := (p.triple h m (G.edge e)).2
  have w : s (sourceAt G (G.edge e)) = s (sourceAt G e) :=
    (of_decide_eq_true a : s (sourceAt G e) = s (targetAt G e)).symm
  rw [p.anti,w] at t
  rw [quietEdge,decide_eq_true_eq]
  omega

end Frontier

end Xinghan.Plane
