import RimProbeEvenPanel

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Fin.CommRing Pairing
variable {V D : Type} [Fintype D] {R : V → V → Prop} {S : Finset V}
variable {G : Hypermap D} {k : D → V}
variable {r w : S → Bool} {e : S × S} {i j : D}

theorem FlatPrint.euler (p : FlatPrint R S G k) (s : S.Nonempty)
    (g : ∀ a ∈ S, 1 < (friends R S a).card) :
    edgeEnds R S + 12 ≤ 6 * S.card ∧
      (edgeEnds R S + 12 = 6 * S.card → Fintype.card D = 3 * fcard G.node Set.univ) := by
  have n := node_bound p.simple p.draw p.tight p.names g
  have u := face_bound p.simple p.draw p.tight p.names
  have a := two_sides (simple_edge p.simple p.draw p.tight)
  rw [show Fintype.card (Side G) = fcard G.edge Set.univ from count_parts _] at a
  obtain ⟨x,b⟩ := s
  obtain ⟨w,t⟩ := Finset.card_pos.mp (by have := g x b; omega : 0 < (friends R S x).card)
  obtain ⟨i,_⟩ := p.draw.edge _ _ (friend_mem.mp t).2
  let _ : Fintype (Parts G.glink) := Fintype.ofFinite _
  have many : 0 < nComp G.glink Set.univ := by
    rw [←count_parts]
    exact Fintype.card_pos_iff.mpr ⟨block G.glink i⟩
  have eu := G.evenGenus
  unfold EvenGenus eulerLhs eulerRhs at eu
  rw [show G.genus = 0 from p.draw.planar] at eu
  have y := p.size.trans (arcPorts.size p.simple S)
  omega

end Frontier

end Xinghan.Plane
