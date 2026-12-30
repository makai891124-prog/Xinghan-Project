import MixBill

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


def cheap (G : Hypermap D) (f : J → D → Bit) :=
  (∑ j, price (borderSize G (footprint G (f j)))) < 1

def Gates3 (G : Hypermap D) (M : D → Bool) :=
  ∀ r, OddTest G r → borderSize G (footprint G r) = 3 → hits G M r

theorem many_tests (h : G.PlainCubic) (hp : G.PlanarBridgeless)
    (ok : ∀ j, OddTest G (f j)) (small : cheap G f) :
    ∃ M, Perfect G M ∧ Gates3 G M ∧ ∀ j, hits G M (f j) := by
  let R := fun j => footprint G (f j)
  have low : bill h third R (fun _ => 1) < 1 := by
    simp only [bill,one_mul,pressure_third]
    exact small
  obtain ⟨u,g,b,e⟩ := select_below (thirds_on_plane h hp) low
  refine ⟨_,chosen_perfect g,fun _ => three_pass hp g b,?_⟩
  intro j
  by_contra n
  apply e.not_ge
  unfold bill
  simp only [one_mul]
  have a (i : J) (_ : i ∈ Finset.univ) : 0 ≤ pressure h u (R i) :=
    pressure_nn hp g ((ok i).odd_foot h)
  exact le_trans (failure_cost hp g (ok j) n).ge
    (Finset.single_le_sum a (Finset.mem_univ j))

theorem at_most_three (h : G.PlainCubic) (hp : G.PlanarBridgeless)
    (ok : ∀ j, OddTest G (f j)) (small : Fintype.card J ≤ 3) :
    ∃ M, Perfect G M ∧ Gates3 G M ∧ ∀ j, hits G M (f j) := by
  apply many_tests h hp ok
  unfold cheap
  cases isEmpty_or_nonempty J with
  | inl z => simp
  | inr z =>
    calc
      _ < ∑ _j : J, (1:ℚ)/3 := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
        (fun j _ => price_lt ((ok j).three_spokes h hp))
      _ ≤ 1 := by
        rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        have a : (Fintype.card J : ℚ) ≤ 3 := by exact_mod_cast small
        linarith

end Marginal

end Xinghan.Plane
