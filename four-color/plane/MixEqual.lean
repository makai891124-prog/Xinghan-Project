import MixSixth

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


lemma rest_preserves (r : Restrained h third u) (o : Odd U.ncard)
    (a : cut (net h) third U = 1) : cut (net h) (rest u) U = 1 := by
  rw [sixth_cut,r _ o a]
  rw [third_cut] at a
  linarith

lemma rest_bill (h : G.PlainCubic) (u : D → ℚ) :
    bill h (rest u) Uj c = (6*bill h third Uj c - bill h u Uj c)/5 := by
  rw [bill,bill,bill,Finset.mul_sum,←Finset.sum_sub_distrib,div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  simp only [pressure,charge,sixth_cut,third_cut]
  ring

def Admissible (h : G.PlainCubic) (u : D → ℚ) := Integral (net h) u ∧ Restrained h third u

theorem equality_rule (hp : G.PlanarBridgeless)
    (bound : bill h third Uj c ≤ a)
    (floor : ∀ v, Admissible h v → a ≤ bill h v Uj c)
    (k : Admissible h u) : bill h u Uj c = a := by
  refine le_antisymm ?_ (floor _ k)
  by_contra n
  have z : bill h (rest u) Uj c < a := by
    rw [rest_bill]
    linarith only [bound,not_le.mp n]
  obtain ⟨v,g,r,e⟩ := select_below (decompose (sixth hp k.1 k.2)) z
  have y : Restrained h third v :=
    fun U o t => r _ o (rest_preserves k.2 o t)
  exact e.not_ge (floor _ ⟨g,y⟩)

def tests (G : Hypermap D) (f : J → D → Bit) (j : J) := footprint G (f j)

def expense (h : G.PlainCubic) (f : J → D → Bit) (u : D → ℚ) :=
  bill h u (tests G f) (fun _ => 1)

lemma expense_mean (h : G.PlainCubic) (f : J → D → Bit) :
    expense h f third = ∑ j, price (borderSize G (footprint G (f j))) := by
  simp only [expense,bill,tests,one_mul,pressure_third]

end Marginal

end Xinghan.Plane
