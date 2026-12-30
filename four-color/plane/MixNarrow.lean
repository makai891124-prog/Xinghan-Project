import MixPolar

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Marginal

variable {D I : Type} {G : Hypermap D} [Fintype D]
variable {x y : D} {U W Z : Set (Site G)} {u v w : D → ℚ} {h : G.PlainCubic}
variable {a b c d e : I} {p : I → D}

open Pairing


lemma Wide.rev (b : Wide h p u) : Wide h (G.edge ∘ p) u := by
  refine ⟨b.legal,fun i => ?_⟩
  exact (b.legal.1.symm (p i)).trans (b.all _)

lemma Narrow.rev (b : Narrow h p v a) : Narrow h (G.edge ∘ p) v a := by
  refine ⟨b.legal,(b.legal.1.symm _).trans b.at_a,fun i d => ?_⟩
  exact (b.legal.1.symm (p i)).trans (b.rest _ d)

lemma Bank.inlet (r : Bank G U p) (b : Wide h p u)
    (x : D) (e : exiting G U x) : u x = 1 := by
  obtain ⟨i,rfl⟩ := r.all x e
  exact b.all i

theorem has_narrow (hp : G.PlanarBridgeless) (r : Bank G U p)
    (k : borderSize G U = 5) (t : Polar h U) (a : I) :
    ∃ v, Narrow h p v a := by
  obtain ⟨L,fl,q,A,m⟩ := thirds_on_plane h hp
  obtain ⟨i,e,g,d⟩ := avg_below (x:=p a) m t k
  obtain ⟨x,z⟩ := pick_one (P:=(net h).out U) e.1 d
  have y : p a = x := by
    by_contra n
    exact one_ne_zero (g.symm.trans (z.rest _ (r.leaves _) n))
  refine ⟨_,e,g,fun j h => z.rest _ (r.leaves _) ?_⟩
  exact fun b => h (r.inj (b.trans y.symm))

end Marginal

end Xinghan.Plane
