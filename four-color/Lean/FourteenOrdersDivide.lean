import FourteenFiveScalarResult

/-! 把一个非零整数拆成五的幂次和一个不能再除以五的整数。读数时两部分分开。 -/

namespace Xinghan.Joint.Orders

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
open Xinghan.Joint.FiveScalar (dark swap roll collision unpack)
variable {n q r : Nat}

def reduced (α : Int) (n : Nat) (β : Int) := α = 5^n * β ∧ ¬5 ∣ β

def odd (α : Int) := ∃ n : Nat, ∃ β : Int, α = 25^n * (5*β) ∧ ¬5 ∣ β

theorem step (h : reduced α n β) : reduced (5*α) (n+1) β :=
  ⟨by rw [Int.pow_succ,h.1]; grind only,h.2⟩

theorem split (h : α ≠ 0) : ∃ n β, reduced α n β := by
  induction eqm : α.natAbs using Nat.strongRecOn generalizing α with
  | ind m ih =>
    by_cases i : 5 ∣ α
    · obtain ⟨γ,rfl⟩ := i
      have z : γ ≠ 0 := fun v => h (by rw [v,Int.mul_zero])
      have k : γ.natAbs < m := by
        rw [Int.natAbs_mul] at eqm
        have a := Int.natAbs_pos.mpr z
        change 5 * γ.natAbs = _ at eqm
        omega
      obtain ⟨n,β,u⟩ := ih _ k z rfl
      exact ⟨_,_,step u⟩
    exact ⟨0,α,by simp,i⟩

theorem compare (h : reduced α n β) (k : reduced α q γ) : n ≤ q := by
  apply Nat.le_of_not_lt
  intro e
  have t : 5^n * β = 5^q * γ := h.1.symm.trans k.1
  let d := n - (q+1)
  rw [show n = q + (d+1) by unfold d; omega,Int.pow_add,Int.mul_assoc] at t
  have u := Int.eq_of_mul_eq_mul_left (Int.pow_ne_zero (n:=5) (by omega)) t
  rw [Int.pow_succ] at u
  exact k.2 ⟨5^d*β,by rw [← u]; grind only⟩

theorem unique (h : reduced α n β) (k : reduced α q γ) : n = q ∧ β = γ := by
  have t := Nat.le_antisymm (compare h k) (compare k h)
  subst q
  exact ⟨rfl,Int.eq_of_mul_eq_mul_left (Int.pow_ne_zero (n:=5) (by omega)) (h.1.symm.trans k.1)⟩

noncomputable def reading (α : Int) :=
  if h : α ≠ 0 then Classical.choose (split h) else 0

noncomputable def unit (α : Int) := α / 5 ^ reading α

theorem known (h : reduced α n β) : reading α = n ∧ unit α = β := by
  have z : α ≠ 0 := by
    rw [h.1]
    exact Int.mul_ne_zero (Int.pow_ne_zero (by omega)) (fun e => h.2 (by rw [e]; simp))
  obtain ⟨γ,k⟩ := Classical.choose_spec (split z)
  have j : reading α = n := by rw [reading,dite_eq_left z]; exact (unique k h).1
  exact ⟨j,by rw [unit,j,h.1,Int.mul_ediv_cancel_left _ (Int.pow_ne_zero (by omega))]⟩

end Xinghan.Joint.Orders
