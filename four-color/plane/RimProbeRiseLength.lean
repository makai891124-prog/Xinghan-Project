import RimProbeRiseParity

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

/-- Where changing from t to l gains or loses an agreement with z. -/
def gains (z t l : S → Hue) : Finset S := edits z t \ edits z l

lemma gains.mem : i ∈ gains z t l ↔ z i ≠ t i ∧ z i = l i := by
  rw [gains,Finset.mem_sdiff,edits.mem,edits.mem,not_not]

lemma gains.localize (z t l : S → Hue) (U : S → Prop) :
    gains z t (copyOn t l U) = (gains z t l).filter U := by
  ext i
  rw [mem,Finset.mem_filter,mem]
  by_cases h : U i
  · simp [copyOn.in_set h,h]
  simp [copyOn.out_set h,h]

lemma gains.reverse (z t l : S → Hue) (U : S → Prop) :
    gains z (copyOn t l U) t = (gains z l t).filter U := by
  ext i
  rw [mem,Finset.mem_filter,mem]
  by_cases h : U i
  · simp [copyOn.in_set h,h]
  simp [copyOn.out_set h,h]

lemma gains.count (a : (edits z t).card ≤ (edits z l).card) :
    (gains z t l).card ≤ (gains z l t).card := by
  have f := Finset.card_sdiff_add_card_inter (edits z t) (edits z l)
  have g := Finset.card_sdiff_add_card_inter (edits z l) (edits z t)
  rw [Finset.inter_comm] at g
  unfold gains
  omega

end Frontier

end Xinghan.Plane
