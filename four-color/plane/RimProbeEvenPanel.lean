import RimProbeEvenDecode

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Fin.CommRing Pairing
variable {V D : Type} [Fintype D] {R : V → V → Prop} {S : Finset V}
variable {G : Hypermap D} {k : D → V}
variable {r w : S → Bool} {e : S × S} {i j : D}

lemma FlatPrint.move_node (p : FlatPrint R S G k) (i : D) : G.node i ≠ i := by
  intro t
  have a := p.back i
  rw [t] at a
  exact p.simple.diff _ _ (p.live i) (congrArg Subtype.val a.symm)

lemma FlatPrint.two_step (p : FlatPrint R S G k)
    (g : ∀ a ∈ S, 1 < (friends R S a).card) (i : D) : G.node (G.node i) ≠ i := by
  intro e
  have b := return_label p.draw (G.node i)
  rw [e] at b
  have d : G.node i = G.edge i := no_parallel p.simple p.draw p.tight b.symm
      ((return_label p.draw i).trans (congrArg k (p.draw.flip i)).symm)
  have t := G.nodeK i
  rw [d,p.draw.flip] at t
  exact no_isolated_face p.simple p.draw p.tight p.names g i t

end Frontier

end Xinghan.Plane
