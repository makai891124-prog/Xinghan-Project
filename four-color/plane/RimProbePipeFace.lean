import RimProbePipeNode

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Pairing
variable {D : Type} [Fintype D] {G : Hypermap D}
variable {f g : D → ℤ} {b : Site G → ℤ} {e : D}
variable {U W : Finset (Site G)} {i j k : Site G}

variable {s : Site G → Bool} {M H : D → Bool}

theorem sameEnds.parity (h : G.Plain) (s : Site G → Bool) :
    Parity G (sameEnds G s) := by
  refine ⟨sameEnds.both h s,(lap_iff G.faceI _).mp ?_⟩
  apply by_labels (fun x b => b ^^ s (sourceAt G x))
  · intro x i j e
    generalize s (sourceAt G x) = b at e
    cases i <;> cases j <;> cases b <;> first | rfl | contradiction
  intro x b
  rw [onArc,sourceAt.face h,sameEnds.move G s x]
  cases b <;> cases s (sourceAt G x) <;> cases sameEnds G s x <;> rfl

theorem sameEnds.label (h : G.Plain) (a : G.Planar) (p : Parity G H) :
    ∃ s : Site G → Bool, H = sameEnds G s := by
  obtain ⟨v,q⟩ := (putNode p.both).integrate a (p.flat h)
  have k : ∀ x, v (G.node x) = v x := fun x => q.node x
  obtain ⟨s,r⟩ := on_sites k
  refine ⟨s,?_⟩
  funext x
  have f : v (G.edge x) = (v x ^^ (!H x)) := q.edge x
  simp only [sameEnds,targetAt,sourceAt,r,f]
  cases v x <;> cases H x <;> decide

end Frontier

end Xinghan.Plane
