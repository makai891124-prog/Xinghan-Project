import RimProbeRisePeriod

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

def edits (z t : S → Hue) : Finset S :=
  Finset.univ.filter (fun i => z i ≠ t i)

lemma edits.mem : i ∈ edits z t ↔ z i ≠ t i := by
  simp [edits]

lemma edits.swap (z t : S → Hue) : edits t z = edits z t := by
  ext i
  rw [mem,mem,ne_comm]

lemma edits.keep (z t : S → Hue) (U : S → Prop) (i : S) :
    i ∈ edits z (copyOn z t U) ↔ i ∈ edits z t ∧ U i := by
  rw [mem,mem]
  by_cases h : U i
  · simp [copyOn.in_set h,h]
  simp [copyOn.out_set h,h]

lemma edits.unchanged (q : (edits z t).card ≤ (edits z (copyOn z t U)).card)
    (k : i ∈ edits z t) : U i := by
  have sub : edits z (copyOn z t U) ⊆ edits z t :=
    fun j h => ((keep z t U j).mp h).1
  have u := Finset.eq_of_subset_of_card_le sub q
  exact ((keep z t U i).mp (u.symm ▸ k)).2

end Frontier

end Xinghan.Plane
