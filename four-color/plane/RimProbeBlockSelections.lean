import RimProbeWindowNine

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V I : Type} [LinearOrder I] {i j k l : I} {P : I → I → Prop}
variable {b : Bool} {w : I → Hue} {s : Bool → ℤ}
variable {u : I → V} {E : Finset (V × V)} {A : V → V → Prop}
variable {T : Tables V} {f : V → Hue}

variable [Fintype I] {D : (I → Hue) → Prop} {price : (I → Hue) → ℤ}
variable {U : Finset I} {q : Hue}

def selections (P : I → I → Prop) :=
  (Finset.univ : Finset I).powerset.filter fun U => whole P (· ∈ U)

omit [LinearOrder I] in
theorem in_selections : U ∈ selections P ↔ whole P (· ∈ U) := by
  simp only [selections,Finset.mem_filter,Finset.mem_powerset,
    Finset.subset_univ,true_and]

omit [LinearOrder I] in
lemma root_selection (P : I → I → Prop) : ∅ ∈ selections P :=
  in_selections.mpr fun _ _ _ t => (Finset.notMem_empty _ t).elim

def selectPrice (b : Bool) (P : I → I → Prop) (price : (I → Hue) → ℤ) (w : I → Hue) :=
  ∑ U ∈ selections P, price (untilAt b (· ∈ U) w)

/-- No numerical approximation or division by an orbit size. -/
theorem batch_price (z : Batch b A u (live I) T) (price : (I → Hue) → ℤ) :
    (∑ f ∈ T, selectPrice b (pullDisk A u) price (f ∘ u)) =
      ((selections (pullDisk A u)).card : ℤ) * ∑ f ∈ T, price (f ∘ u) := by
  unfold selectPrice
  rw [Finset.sum_comm]
  refine Eq.trans (b := ∑ _ ∈ selections (pullDisk A u), ∑ f ∈ T, price (f ∘ u)) ?_ ?_
  · exact Finset.sum_congr rfl fun _ k => inner_swap_sum z (in_selections.mp k) price
  rw [Finset.sum_const,nsmul_eq_mul]

theorem batch_floor (z : Batch b A u (live I) T)
    (h : ∀ f ∈ T, 0 ≤ selectPrice b (pullDisk A u) price (f ∘ u)) :
    0 ≤ ∑ f ∈ T, price (f ∘ u) := by
  have v := Finset.sum_nonneg h
  rw [batch_price z] at v
  exact nonneg_of_mul_nonneg_right v (Int.natCast_pos.mpr
    (Finset.card_pos.mpr ⟨_,root_selection _⟩))

end Frontier

end Xinghan.Plane
