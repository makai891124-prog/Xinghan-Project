import RimProbeGapTransfer

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical
variable {V : Type} {R L : V → V → Prop} {x : V} {n : ℕ} {u : Fin n → V}
variable {a b c d i j k l : Fin n}

variable {K B S : Finset V} {v w y : V}

variable {U W : Finset V} {t : V}

open Spin Canopy
variable {p : Fin 5 → V} {s r m : Fin 5} {Q : V → V → Prop}
variable {f g : V → Hue}

variable {a₀ b₀ : Fin 5 → Hue} {D : Fin 5 → Prop} {T : Tables V}
variable {p₁ p₂ : Fin 5 → V}

variable {z : Hue} {D : V → V → Prop}
variable {q : Fin 5 → V}

variable [Fintype V]

variable {S₂ : Finset V} {Q₂ : V → V → Prop}

lemma none_of_pent_zero (d : pentExit L p = 0) (i : Fin 5) : pairMark L p i = 0 := by
  unfold pentExit at d
  rw [pent_five_sum _ i] at d
  have a := pair_bound L p i
  have b := pair_bound L p (i+1)
  have c := pair_bound L p (i+2)
  have e := pair_bound L p (i+3)
  have k := pair_bound L p (i+4)
  omega

theorem FiveBand.neighbour_counts (h : FiveBand L p) (k : FiveBand D q)
    (e : chordTable L p = chordTable D q)
    (u : ∀ f ∈ chordTable L p, f (p 2) ≠ f (q 2)) (d : pentExit L p = 0) :
    oneMark D q 0 = 0 ∧ pairMark D q 4 + pairMark D q 0 = pentLevel L p 0 := by
  have l := h.three_votes
  have r := k.three_votes
  rw [← e] at r
  have w := never_both u q2
  rw [chord_vote,middle_chord,e,chord_vote,middle_chord,← e] at w
  have c : 0 ≤ neitherVotes (chordTable L p) (p 2) (q 2) q2 := by
    refine Finset.sum_nonneg fun _ _ => ?_
    split <;> decide
  have n : 0 ≤ oneMark D q 0 := pent_never_negative _ _ _
  rw [none_of_pent_zero d 4,none_of_pent_zero d 0] at l
  unfold pentLevel
  rw [none_of_pent_zero d (0+1),none_of_pent_zero d (0+3)]
  omega

theorem FiveCap.two_levels (h : FiveCap L Q S x p) (k : FiveCap D Q₂ S₂ y q)
    (e : chordTable L p = chordTable D q)
    (u : ∀ f ∈ chordTable L p, f (p 2) ≠ f (q 2)) (d : pentExit L p = 0) :
    pentLevel L p 0 ≤ pentLevel D q 0 ∧
    pentExit D q = pentLevel L p 0 + pentLevel D q 0 + pairMark D q 2 := by
  obtain ⟨a,b⟩ := h.rim.neighbour_counts k.rim e u d
  have j := (k.budget 0).right 4
  have l := (k.budget 0).right 3
  rw [show (4:Fin 5)+2 = 1 from rfl] at j
  rw [show (3:Fin 5)+2 = 0 from rfl] at l
  have n : pentLevel D q 0 = pairMark D q 1 + pairMark D q 3 := by
    rw [pentLevel,a,zero_add,zero_add,zero_add]
  unfold pentExit
  rw [pent_five_sum _ 0,zero_add,zero_add,zero_add,zero_add]
  omega

end Frontier

end Xinghan.Plane
