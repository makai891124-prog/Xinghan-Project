import RimProbeShortfall

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical
variable {V : Type} {R L : V → V → Prop} {x : V} {n : ℕ} {u : Fin n → V}
variable {a b c d i j k l : Fin n}

variable {K B S : Finset V} {v w y : V}

variable [Fintype V]

/-- Every listed point either touches another five or has a single neighbour of
    degree 7 to 10, or two high neighbours with degrees (7,7) or (7,8). -/
def selected (R : V → V → Prop) (S : Finset V) := S.filter (onList R S)

theorem MaximalNet.eighteen (z : MaximalNet R S)
    (e : ∀ i ∈ degreeFive R S, ¬besideFive R S i) :
    18 ≤ (selected R S).card := by
  have w := candidate_credit z
  have p (i : V) (v : i ∈ selected R S) : credit R S i ≤ 40 := by
    have q := (Finset.mem_filter.mp v).2.1
    exact no_adjacent_credit z q (e i q)
  have t := Finset.sum_le_sum p
  rw [Finset.sum_const,smul_eq_mul] at t
  unfold selected at *
  omega

/-- This is the outstanding finite-graph input. -/
def RemainingRings : Prop :=
  ∀ {V : Type} [Fintype V] (R : V → V → Prop) (S : Finset V),
    MaximalNet R S →
    (12 ≤ (selected R S).card) →
    (720 ≤ ∑ x ∈ selected R S, credit R S x) →
    ((∀ i ∈ degreeFive R S, ¬besideFive R S i) → 18 ≤ (selected R S).card) → False

theorem signs_of_remaining (h : RemainingRings) : SignGoal := by
  intro D _ _ G hp k
  apply (signs_iff hp.planar k).mpr
  by_contra n
  obtain ⟨R,S,z⟩ := names_failure hp k.plain n
  let _ : Fintype (Lands G) := Fintype.ofFinite _
  obtain ⟨Q,t⟩ := maximal_net z
  exact h Q S t t.twelve (candidate_credit t) t.eighteen

theorem plane_of_remaining (h : RemainingRings) :
    ∀ m : RealPlane.Map, RealPlane.SimpleMap m → RealPlane.ColorableWith 4 m :=
  real_plane_of_signs (signs_of_remaining h)

end Frontier

end Xinghan.Plane
