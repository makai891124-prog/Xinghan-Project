import RimProbeGapTable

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

def neitherVotes (T : Tables V) (v w : V) (c : Hue) : ℤ :=
  ∑ f ∈ T, if f v ≠ c ∧ f w ≠ c then (1:ℤ) else 0

omit [Fintype V] in
lemma never_both (u : ∀ f ∈ T, f v ≠ f w) (c : Hue) :
    votes T v c + votes T w c + neitherVotes T v w c = T.card := by
  unfold votes neitherVotes
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Eq.trans (b := ∑ _f ∈ T, (1:ℤ)) ?_ (by simp)
  refine Finset.sum_congr rfl (fun f r => ?_)
  have d := u f r
  by_cases e : f v = c
  · have t : f w ≠ c := fun y => d (e.trans y.symm)
    simp [e,t]
  by_cases k : f w = c <;> simp [e,k]

/-- An identity on exactly the same pinned full-graph records.
    The graphs need not have the same unrestricted colourings. -/
theorem coupled_gaps (b : FiveBand L p) (c : FiveBand Q q)
    (e : chordTable L p = chordTable Q q)
    (u : ∀ f ∈ chordTable L p, f (p 2) ≠ f (q 2)) :
    pentGap L p 0 + pentGap Q q 0 = pairMark L p 2 + pairMark Q q 2 +
      2 * neitherVotes (chordTable L p) (p 2) (q 2) q2 := by
  have a := never_both u q2
  rw [b.gap_vote,c.gap_vote,← e]
  omega

theorem coupled_floor (b : FiveBand L p) (c : FiveBand Q q)
    (e : chordTable L p = chordTable Q q)
    (u : ∀ f ∈ chordTable L p, f (p 2) ≠ f (q 2)) :
    pairMark L p 2 + pairMark Q q 2 ≤ pentGap L p 0 + pentGap Q q 0 := by
  rw [coupled_gaps b c e u]
  have t : 0 ≤ neitherVotes (chordTable L p) (p 2) (q 2) q2 := by
    refine Finset.sum_nonneg fun _ _ => ?_
    split <;> decide
  omega

end Frontier

end Xinghan.Plane
