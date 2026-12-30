import MixMiddle

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Marginal

variable {D I J : Type} {G : Hypermap D} [Fintype D]
variable {x y : D} {U : Set (Site G)} {u w : D → ℚ} {h : G.PlainCubic}
variable {M : D → Bool} {r s t : D → Pairing.Bit}

open Pairing


variable [Fintype J] {Uj : J → Set (Site G)} {f : J → D → Bit}
variable {c : J → ℚ} {a : ℚ}


theorem critical_five (h : G.PlainCubic) (hp : G.PlanarBridgeless)
    (ok : ∀ j, OddTest G (f j)) (b : (∑ j, price (borderSize G (footprint G (f j)))) ≤ 1)
    (pivot : ∃ i, borderSize G (footprint G (f i)) = 5) : Passes G f := by
  obtain ⟨i,t⟩ := pivot
  obtain ⟨u,g,e⟩ := middle_five h hp t
  refine critical_family hp ok (j:=i) (by rw [expense_mean];exact b) g ?_ ?_
  · rw [e]
    norm_num
  rw [e,t]
  norm_num

theorem six_together (h : G.PlainCubic) (hp : G.PlanarBridgeless)
    (ok : ∀ j, OddTest G (f j)) (m : ∀ j, borderSize G (footprint G (f j)) = 5)
    (b : Fintype.card J ≤ 6) :
    ∃ M, Perfect G M ∧ Gates3 G M ∧ ∀ j, hits G M (f j) := by
  cases isEmpty_or_nonempty J with
  | inl z => exact five_fives h hp ok m (by simp)
  | inr z =>
    obtain ⟨j⟩ := z
    refine critical_five h hp ok ?_ ⟨j,m j⟩
    have l : (Fintype.card J : ℚ) ≤ 6 := by exact_mod_cast b
    simp only [m,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    rw [show price 5 = 1/6 by norm_num [price]]
    linarith

end Marginal

end Xinghan.Plane
