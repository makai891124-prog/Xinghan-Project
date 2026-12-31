import RimProbePipeCorner

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Pairing
variable {V D : Type} [Fintype D] {R : V → V → Prop} {S : Finset V}
variable {G : Hypermap D} {k : D → V}
variable {z : S → Hue} {e a d : D}

theorem FlatPrint.single (p : FlatPrint R S G k) (t : CriticalNet R S)
    (e : D) : ∃ z, p.justEdge z e := by
  have v : R (k e) (k (G.edge e)) := p.live e
  obtain ⟨g,w⟩ := contraction_paint t v
  let z : S → Hue := fun i => g (fuse (k e) (k (G.edge e)) i.val)
  refine ⟨z,?_,?_⟩
  · change g (fuse (k e) (k (G.edge e)) (k e)) =
      g (fuse (k e) (k (G.edge e)) (k (G.edge e)))
    rw [fuse_here,fuse_there]
  intro d m
  have q : R (k d) (k (G.edge d)) := p.live d
  have y : fuse (k e) (k (G.edge e)) (k d) = fuse (k e) (k (G.edge e)) (k (G.edge d)) := by
    by_contra a
    exact w ⟨a,k d,k (G.edge d),q,rfl,rfl⟩ m
  rcases fuse.pair (t.simple.diff _ _ q) y with a|a
  · exact .inl (no_parallel p.simple p.draw p.tight a.1 a.2)
  exact .inr (no_parallel p.simple p.draw p.tight a.1 (by rw [p.draw.flip];exact a.2))

theorem FlatPrint.excluded (p : FlatPrint R S G k) (t : CriticalNet R S)
    (h : G.PlainCubic) :
    ¬∃ s : Site G → Bool, fitsCuts G (signLoad s) :=
  fun w => t.failure (read_faces p.draw ((signLoad.exists_sign h p.draw.planar).mp w))

end Frontier

end Xinghan.Plane
