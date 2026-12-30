import MixSix

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Marginal

variable {D I J : Type} {G : Hypermap D} [Fintype D]
variable {x y : D} {U : Set (Site G)} {u v w : D → ℚ} {h : G.PlainCubic}
variable {M : D → Bool} {r s t : D → Pairing.Bit}

open Pairing


variable {a b : ℚ}

/-- The part left to distribute after giving weight a to u. -/
def remnant (a : ℚ) (u : D → ℚ) (x : D) : ℚ := (1/3 - a * u x)/(1-a)

def Share (h : G.PlainCubic) (u : D → ℚ) (a : ℚ) : Prop :=
  0 ≤ a ∧ a ≤ 1/3 ∧ Mixed (net h) (remnant a u)

lemma remnant_cut (h : G.PlainCubic) (u : D → ℚ) (a : ℚ) (U : Set (Site G)) :
    cut (net h) (remnant a u) U =
      ((borderSize G U : ℚ)/3 - a * cut (net h) u U)/(1-a) := by
  rw [←third_cut h,cut,cut,cut,Finset.mul_sum,←Finset.sum_sub_distrib,
    div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  by_cases e : (net h).out U x
  · simp only [e,ite_true,third,remnant,div_eq_mul_inv]
  simp [e]

lemma remnant_load (hp : G.PlanarBridgeless) (g : Integral (net h) u) (b : a ≤ 1/3) :
    UnitLoad (net h) (remnant a u) := by
  have d : 0 < 1 - a := by linarith
  constructor
  · intro x
    apply div_nonneg _ d.le
    rcases g.binary x with t|t <;> rw [t] <;> linarith
  · intro x
    rw [remnant,g.symm]
    rfl
  · intro x t
    exact False.elim (no_loop h hp x t)
  intro i
  rw [←at_site G i,local_mass]
  have e := g.vertex (site G (atSite G i))
  rw [local_mass] at e
  unfold remnant
  rw [←add_div,←add_div,div_eq_iff d.ne']
  linarith only [congrArg (a * ·) e]

theorem share_iff (hp : G.PlanarBridgeless) (g : Integral (net h) u)
    (z : 0 ≤ a) (b : a ≤ 1/3) :
    Share h u a ↔ ∀ U : Set (Site G), Odd U.ncard →
      a * (cut (net h) u U - 1) ≤ (borderSize G U : ℚ)/3 - 1 := by
  have d : 0 < 1 - a := by linarith
  have l := remnant_load hp g b
  rw [Share,mixed_iff _ _ l]
  constructor
  · rintro ⟨_,_,k⟩ S e
    have t := k.lower S e
    rw [remnant_cut,le_div_iff₀ d] at t
    linarith only [t]
  intro r
  refine ⟨z,b,l,?_⟩
  intro S e
  rw [remnant_cut,le_div_iff₀ d]
  linarith only [r S e]

end Marginal

end Xinghan.Plane
