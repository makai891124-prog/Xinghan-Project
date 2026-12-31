import RimProbeEvenLeaves

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Fin.CommRing Pairing
variable {V D : Type} [Fintype D] {R : V → V → Prop} {S : Finset V}
variable {G : Hypermap D} {k : D → V}
variable {r w : S → Bool} {e : S × S} {i j : D}

lemma FlatPrint.dense (p : FlatPrint R S G k)
    (ns : 3 ≤ S.card) (d : (arcPorts R S).card + 6 = 3 * Fintype.card ↥S) :
    (∀ a ∈ S, 1 < (friends R S a).card) ∧
    Fintype.card D = 3 * fcard G.node Set.univ := by
  have k := arcPorts.size p.simple S
  rw [Fintype.card_coe] at d
  have t : edgeEnds R S + 12 = 6*S.card := by omega
  have f := (trim_leaf_bound p.simple (use_drawing p.draw) p.names ns).2 t
  exact ⟨f,(p.euler (Finset.card_pos.mp (by omega)) f).2 t⟩

def nodeBundle (G : Hypermap D) (b : Site G) :=
  Finset.univ.filter fun i => Xinghan.Plane.site G i = b

lemma nodeBundle.three (p : FlatPrint R S G k)
    (g : ∀ a ∈ S, 1 < (friends R S a).card) (i : D) :
    let T : Finset D := {G.node (G.node i),G.node i,i}
    T.card = 3 ∧ T ⊆ nodeBundle G (Xinghan.Plane.site G i) := by
  constructor
  · have e : G.node (G.node i) ≠ G.node i := p.move_node _
    have n := p.two_step g i
    have v := p.move_node i
    simp [e,n,v]
  intro j v
  simp only [Finset.mem_insert,Finset.mem_singleton] at v
  rcases v with rfl|rfl|rfl <;> simp [nodeBundle,Xinghan.Plane.same_site]

end Frontier

end Xinghan.Plane
