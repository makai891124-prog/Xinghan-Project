import JoinMatchingGoal
import FivePlane
import FiveCuts

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Pairing

variable {D : Type} {G : Hypermap D}
variable {M H z s : D → Bool} {a : D → Color}

open Fin.CommRing
variable {f g u v a₁ b₁ : D → Bit} {x y : D}

variable [Fintype D]

variable {U : Set (Site G)}


def borderSize (G : Hypermap D) (U : Set (Site G)) :=
  ∑ x, if exiting G U x then 1 else (0 : ℕ)

def mass (G : Hypermap D) (U : Set (Site G)) :=
  ∑ x, if site G x ∈ U then 1 else (0 : ℕ)

theorem total_mass (h : G.Cubic) (U : Set (Site G)) : mass G U = 3 * U.ncard := by
  have w := sum_divergence h (fun _ => 1) U
  have r : ∀ p, divergence G (fun _ => 1) p = 3 := fun _ => rfl
  simp only [r] at w
  have s : ∑ p, (if p ∈ U then 3 else (0 : ℤ)) = (3:ℤ)*U.ncard := by
    rw [← Set.fintypeCard_eq_ncard U,count_predicate,Nat.cast_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    by_cases k : p ∈ U <;> simp [k]
  change (∑ p, if p ∈ U then (3:ℤ) else 0) = ∑ x, if site G x ∈ U then 1 else 0 at w
  rw [s] at w
  apply Int.ofNat_inj.mp
  unfold mass
  rw [Nat.cast_sum]
  simp only [Nat.cast_ite,Nat.cast_zero,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat]
  exact w.symm

def paired (G : Hypermap D) (U : Set (Site G)) (x : D) : ℕ :=
  if site G x ∈ U ∧ site G (G.edge x) ∈ U ∧ x = flagAt G (side G x) then 1 else 0

lemma pair_split (h : G.Plain) (U : Set (Site G)) (x : D) :
    (if site G x ∈ U then 1 else (0:ℕ)) =
    (if exiting G U x then 1 else 0) + (paired G U x + paired G U (G.edge x)) := by
  have n := (G.plainP.mp h _ (Set.mem_univ x)).2
  have e' : exiting G U x ↔ site G x ∈ U ∧ site G (G.edge x) ∉ U := Iff.rfl
  rw [paired,paired,same_side,G.plain_eq h]
  rcases two_flags h (side_flag G (side G x)).symm with e|e <;>
    by_cases i : site G x ∈ U <;> by_cases j : site G (G.edge x) ∈ U <;>
    simp [e,i,j,e',n,n.symm]

end Pairing

end Xinghan.Plane
