import FourteenEdgeScoreFirst

/-! 对每条边的平方项逐次校正。给定端点后，每一步只改一条边上的数。 -/

namespace Xinghan.Joint.EdgeScore

open Classical
open Xinghan.Reduction
open Xinghan.Boundary (Color Proper Colorable)
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Face Edge sides border)
open Xinghan.Shadow (Seat)
open Xinghan.Flux (Surface)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {v x y z a b c d e u w i j : V} {s l : List V}
  {fs ts : List (Face V)} {D E : List (Edge V)} {Y : Seat → V}
  {W U : V → V → Int} {k : Int}

open Xinghan.Joint.Chambers (tri spread net)
variable {L M : Type} {R S : V → V → Prop} {g : V → Color}
open Xinghan.Joint.Wiring
variable {p q : Slot V → L} {i₁ i₂ i₃ i₄ : Slot V}
variable {α β γ δ ι κ : Int} {u₁ u₂ u₃ : V → Int}
open Xinghan.Joint.Moments (score equal_score gapValue extend)
open Xinghan.Joint.Orders (odd reduced unit reading)
open Xinghan.Joint.FiveScalar (unpack)

theorem cancel_five (h : 5 ∣ α * β) (a : ¬5 ∣ α) : 5 ∣ β := by
  have r := Int.natAbs_dvd_natAbs.mpr h
  rw [Int.natAbs_mul] at r
  apply Int.natAbs_dvd_natAbs.mp
  apply Nat.Coprime.dvd_of_dvd_mul_left _ r
  change Nat.gcd 5 α.natAbs = 1
  have u := Nat.gcd_dvd_left 5 α.natAbs
  have e : Nat.gcd 5 α.natAbs ≠ 5 := by
    intro k
    have t := Nat.gcd_dvd_right 5 α.natAbs
    rw [k] at t
    exact a (Int.natAbs_dvd_natAbs.mp t)
  obtain ⟨b,c⟩ := u
  generalize Nat.gcd 5 α.natAbs = n at *
  by_cases r : n ≤ 1
  · grind only
  have j : 2 ≤ b := by
    apply Classical.byContradiction
    intro k
    have : b = 0 ∨ b = 1 := by omega
    grind only
  have k : n ≤ 2 := by
    have d := Nat.mul_le_mul_left n j
    omega
  have t : n = 2 := by omega
  rw [t] at c
  omega

theorem inverse (a : ¬5 ∣ α) : 5 ∣ α^4 - 1 := by
  apply cancel_five _ a
  rw [show α*(α^4-1) = α^5-α by grind only]
  exact FiveScalar.fifth _

theorem lift (h : energy α β γ = δ*ι) (d : 5 ∣ δ) (k : ¬5 ∣ γ) (u : Int) :
    ∃ w t : Int, ¬5 ∣ w ∧ energy α β w = δ * (u+5*t) := by
  let b := (u-ι) * (2*γ)^3
  obtain ⟨r,e⟩ := inverse (α:=2*γ) (by omega)
  obtain ⟨a,z⟩ := d
  have j : γ + δ*b = γ + 5*(a*b) := by rw [z]; grind only
  have v : 2*γ*b = (u-ι)*(1+5*r) := by
    unfold b
    grind only
  refine ⟨γ + δ*b,(u-ι)*r+a*b*b,by omega,?_⟩
  unfold energy at h ⊢
  grind only

end Xinghan.Joint.EdgeScore
