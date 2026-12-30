import RimProbeGapCode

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

def chordTable (L : V → V → Prop) (p : Fin 5 → V) : Tables V :=
  (validRows (allEdges L)).filter (pinEnds p)

lemma mem_chord : f ∈ chordTable L p ↔ Kempe.Proper L f ∧ pinEnds p f := by
  simp only [chordTable,Finset.mem_filter,rim_rows]

def votes (T : Tables V) (v : V) (c : Hue) : ℤ :=
  ∑ f ∈ T, if f v = c then (1:ℤ) else 0

lemma chord_vote (L : V → V → Prop) (p : Fin 5 → V) (z : Hue) :
    votes (chordTable L p) (p 2) z = readCount L p (chordCode z) := by
  unfold votes chordTable readCount
  rw [Finset.sum_filter,weight_sum]
  refine Finset.sum_congr rfl (fun f _ => ?_)
  rw [chordCode.iff_pin]
  by_cases e : pinEnds p f <;> simp [e]

lemma FiveBand.three_votes (h : FiveBand L p) :
    pairMark L p 4 + oneMark L p 0 + pairMark L p 0 = (chordTable L p).card := by
  rw [← first_chord,← middle_chord,← last_chord,
    ← chord_vote,← chord_vote,← chord_vote]
  unfold votes
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  have d (c : Hue) (e : c ≠ q0) :
      (if c = q1 then (1:ℤ) else 0) + (if c = q2 then 1 else 0)
        + (if c = q3 then 1 else 0) = 1 :=
    (by decide : ∀ a : Hue, a ≠ q0 →
      (if a = q1 then (1:ℤ) else 0) + (if a = q2 then 1 else 0)
        + (if a = q3 then 1 else 0) = 1) c e
  refine Eq.trans (b := ∑ _f ∈ chordTable L p, (1:ℤ)) ?_ (by simp)
  refine Finset.sum_congr rfl (fun f m => d _ ?_)
  obtain ⟨a,b⟩ := mem_chord.mp m
  intro g
  exact (a (h.around 1)) (b.2.1.trans g.symm)

theorem FiveBand.gap_vote (h : FiveBand L p) :
    pentGap L p 0 = (chordTable L p).card -
      2 * votes (chordTable L p) (p 2) q2 + pairMark L p 2 := by
  rw [chord_vote,middle_chord,← h.three_votes]
  unfold pentGap
  rw [zero_add,zero_add]
  omega

end Frontier

end Xinghan.Plane
