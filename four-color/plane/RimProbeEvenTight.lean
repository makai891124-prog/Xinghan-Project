import RimProbeEvenOrbit

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Fin.CommRing Pairing
variable {V D : Type} [Fintype D] {R : V → V → Prop} {S : Finset V}
variable {G : Hypermap D} {k : D → V}
variable {r w : S → Bool} {e : S × S} {i j : D}

theorem FlatPrint.cubic (p : FlatPrint R S G k) (ns : 3 ≤ S.card)
    (d : (arcPorts R S).card + 6 = 3 * Fintype.card ↥S) : G.PlainCubic := by
  obtain ⟨g,u⟩ := p.dense ns d
  refine ⟨simple_edge p.simple p.draw p.tight,G.cubicP.mpr ?_⟩
  intro i _
  refine ⟨?_,p.move_node _⟩
  obtain ⟨e,v⟩ := nodeBundle.three p g i
  have t := Finset.eq_of_subset_of_card_le v ((nodeBundle.exactly p g u _).le.trans e.ge)
  have w : G.node (G.node (G.node i)) ∈ nodeBundle G (Xinghan.Plane.site G i) := by
    simp [nodeBundle,Xinghan.Plane.same_site]
  rw [←t] at w
  simp only [Finset.mem_insert,Finset.mem_singleton] at w
  rcases w with r|r|r
  · exact (p.move_node _ r).elim
  · exact (p.two_step g _ r).elim
  exact r

end Frontier

end Xinghan.Plane
