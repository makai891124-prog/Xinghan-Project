import MixPressure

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


/-- Each family is chosen before drawing the matching. -/
def bill (h : G.PlainCubic) (u : D → ℚ) (Uj : J → Set (Site G)) (c : J → ℚ) :=
  ∑ j, c j * pressure h u (Uj j)

lemma bill_mean [Fintype I] {p : I → ℚ} {A : I → D → ℚ}
    (m : Ensemble (net h) w I p A) :
    (∑ i, p i * bill h (A i) Uj c) = bill h w Uj c := by
  simp only [bill,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [pressure,mul_left_comm (p _) (c j),←Finset.mul_sum,m.charge_mean]

def Restrained (h : G.PlainCubic) (w u : D → ℚ) :=
  ∀ U : Set (Site G), Odd U.ncard → cut (net h) w U = 1 → cut (net h) u U = 1

theorem select_below (m : Mixed (net h) w) (e : bill h w Uj c < a) :
    ∃ u, Integral (net h) u ∧ Restrained h w u ∧ bill h u Uj c < a := by
  obtain ⟨I,fi,p,A,n⟩ := m
  obtain ⟨i,j,k⟩ := n.below (lt_of_eq_of_lt (bill_mean n) e)
  exact ⟨_,n.valid i j,fun _ => n.tight_on j,k⟩

lemma restrained_pass (hp : G.PlanarBridgeless) (g : Integral (net h) u)
    (p : Restrained h w u) (b : OddTest G r) (e : cut (net h) w (footprint G r) = 1) :
    hits G (chosen u) r := by
  by_contra n
  have k := failure_cost hp g b n
  rw [pressure,charge,p _ (b.odd_foot h) e,sub_self,zero_div] at k
  exact zero_ne_one k

theorem three_pass (hp : G.PlanarBridgeless) (g : Integral (net h) u)
    (p : Restrained h third u) (b : OddTest G r) (e : borderSize G (footprint G r) = 3) :
    hits G (chosen u) r := by
  apply restrained_pass hp g p b
  rw [third_cut,e]
  norm_num

end Marginal

end Xinghan.Plane
