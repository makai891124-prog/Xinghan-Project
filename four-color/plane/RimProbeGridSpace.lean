import RimProbeGridBound

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Pairing
variable {V D : Type} [Fintype D] {R : V → V → Prop} {S : Finset V}
variable {G : Hypermap D} {k : D → V}
variable {z : S → Hue} {e a d : D}

variable {x y w : S} {σ : Hue → Hue}
variable {t l : S → Hue} {u v i j : S} {U : S → Prop}
variable {I J H : Finset Hue} {r s : Hue}
variable {F : Finset S} {j₀ : S × S}

/-- Hypotheses on the plane graph itself. This structure has no
    colouring, failure, or criticality field. -/
structure fanFrame (R : V → V → Prop) (S : Finset V) : Prop where
  simple : Neighbours R
  names : CoversNames R S
  drawn : Drawn R
  port_size : (arcPorts R S).card + 6 = 3 * Fintype.card ↥S
  low : ∀ i : S, 5 ≤ (friends R S i.val).card
  star : ∀ i : S, ∃ p : Fin (friends R S i.val).card → V, FullFan R i.val p
  connected : ¬ separatedBy R S ∅

theorem fanFrame.of_maximal [Fintype V] (m : MaximalNet R S) : fanFrame R S :=
  ⟨m.simple,m.names,m.drawn,m.port_size,fun i => at_least_five m.toCriticalNet i.property,
    fun i => m.fan i.property rfl,m.five_connected (Finset.empty_subset S) (by simp)⟩

theorem edgeFree.small (m : fanFrame R S) (p : edgeFree R F) :
    5*F.card ≤ 2*(S.card-2) := by
  have g := (arcPorts.full_bound m.simple m.drawn m.names m.port_size).1
  have c := (Finset.card_le_card (p.cut m.simple)).trans
    (g (fun i => decide (i ∈ F)))
  rw [Finset.card_biUnion (p.separate m.simple)] at c
  apply le_trans _ c
  rw [mul_comm]
  have a : ∀ i ∈ F, 5 ≤ (cutWall (arcPorts R S) (spotKey i)).card := by
    intro i _
    rw [cutWall.star m.simple]
    exact m.low i
  simpa using (Finset.sum_le_sum a)

def huePile (z : S → Hue) (r : Hue) : Finset S :=
  Finset.univ.filter (fun i => z i = r)

lemma huePile.mem : i ∈ huePile z r ↔ z i = r := by simp [huePile]

lemma soloPaint.hub_free (k : soloPaint R z x y) :
    edgeFree R ((huePile z (z x)).erase x) := by
  intro i a j b r
  obtain ⟨u,c⟩ := Finset.mem_erase.mp a
  obtain ⟨v,d⟩ := Finset.mem_erase.mp b
  rcases k.all _ _ r ((huePile.mem.mp c).trans (huePile.mem.mp d).symm) with
    ⟨e,_⟩|⟨_,e⟩
  · exact u e
  exact v e

end Frontier

end Xinghan.Plane
