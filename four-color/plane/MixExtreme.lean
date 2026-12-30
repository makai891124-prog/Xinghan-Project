import MixEqual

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


def Passes (G : Hypermap D) (f : J → D → Bit) :=
  ∃ M, Perfect G M ∧ Gates3 G M ∧ ∀ j, hits G M (f j)

omit [Fintype J] in
lemma missed (hp : G.PlanarBridgeless) (ok : ∀ j, OddTest G (f j))
    (n : ¬ Passes G f) (k : Admissible h u) :
    ∃ j, pressure h u (footprint G (f j)) = 1 := by
  have b : ¬∀ j, hits G (chosen u) (f j) := fun z =>
    n ⟨_,chosen_perfect k.1,fun _ => three_pass hp k.1 k.2,z⟩
  obtain ⟨j,d⟩ := not_forall.mp b
  exact ⟨j,failure_cost hp k.1 (ok j) d⟩

lemma exact_expense (hp : G.PlanarBridgeless) (ok : ∀ j, OddTest G (f j))
    (bound : expense h f third ≤ 1) (n : ¬ Passes G f)
    (k : Admissible h u) : expense h f u = 1 := by
  refine equality_rule hp bound ?_ k
  intro v g
  obtain ⟨j,e⟩ := missed hp ok n g
  change 1 ≤ expense h f v
  simp only [expense,bill,tests,one_mul]
  exact e.ge.trans (Finset.single_le_sum
    (fun i _ => pressure_nn hp g.1 ((ok i).odd_foot h)) (Finset.mem_univ j))

omit [Fintype D] in
lemma ends_only {d : J → ℚ} (nn : ∀ i, 0 ≤ d i)
    (tot : ∑ j, d j = 1) (ex : ∃ j, d j = 1) (i : J) : d i = 0 ∨ d i = 1 := by
  obtain ⟨j,q⟩ := ex
  by_cases b : i = j
  · exact Or.inr (b.symm ▸ q)
  left
  have z := Finset.sum_erase_add _ d (Finset.mem_univ j)
  rw [q,tot] at z
  have r : (∑ k ∈ Finset.univ.erase j, d k) = 0 := by linarith
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => nn k)).mp r i
    (Finset.mem_erase.mpr ⟨b,Finset.mem_univ _⟩)

theorem extreme (hp : G.PlanarBridgeless) (ok : ∀ j, OddTest G (f j))
    (bound : expense h f third ≤ 1) (n : ¬ Passes G f)
    (k : Admissible h u) (i : J) :
    cut (net h) u (footprint G (f i)) = 1 ∨
      cut (net h) u (footprint G (f i)) = (borderSize G (footprint G (f i)) : ℚ) := by
  have a := exact_expense hp ok bound n k
  simp only [expense,bill,tests,one_mul] at a
  have b := ends_only (fun j => pressure_nn hp k.1 ((ok j).odd_foot h))
    a (missed hp ok n k) i
  have z : 3 ≤ (borderSize G (footprint G (f i)) : ℚ) := by
    exact_mod_cast (ok i).three_spokes h hp
  have d : (borderSize G (footprint G (f i)) : ℚ)-1 ≠ 0 := by linarith
  unfold pressure charge at b
  rcases b with b|b
  · left
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp b).resolve_right d)
  right
  have l := (div_eq_iff d).mp b
  linarith only [l]

end Marginal

end Xinghan.Plane
