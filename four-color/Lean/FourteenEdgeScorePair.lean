import FourteenEdgeScoreLift

/-! 给定两端，所有允许深度的存在性由第一非零位完全决定。 -/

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

theorem arbitrary (a : ¬5 ∣ α) (b : ¬5 ∣ β) (e : α % 5 ≠ β % 5)
    (n : Nat) (u : Int) :
    ∃ w t : Int, ¬5 ∣ w ∧ energy α β w = 5^(n+1) * (u+5*t) := by
  induction n generalizing u with
  | zero =>
    obtain ⟨w,k,r,h⟩ := first a b e
    exact lift h (by omega) k u
  | succ n ih =>
    obtain ⟨w,t,k,h⟩ := ih 0
    rw [Int.zero_add,← Int.mul_assoc,← Int.pow_succ] at h
    exact lift h (by rw [Int.pow_succ]; exact ⟨_,Int.mul_comm _ _⟩) k u

theorem scale (α β γ ι : Int) :
    energy (ι*α) (ι*β) (ι*γ) = ι*ι * energy α β γ := by
  unfold energy
  grind only

theorem fixed_scale {n : Nat} (a : reduced α n ι) (b : reduced β n κ) (j : ι % 5 ≠ κ % 5)
    (r : Nat) (u : Int) :
    ∃ w t : Int, energy α β w = 25^n * (5^(r+1) * (u+5*t)) := by
  obtain ⟨w,t,_,h⟩ := arbitrary a.2 b.2 j r u
  refine ⟨5^n*w,t,?_⟩
  rw [a.1,b.1,scale,Orders.double_pow,h]

theorem same_scale :
    (∃ γ, odd (energy α β γ)) ↔
    α ≠ 0 ∧ β ≠ 0 ∧ reading α = reading β ∧ unit α % 5 ≠ unit β % 5 := by
  constructor
  · rintro ⟨γ,h⟩
    exact ⟨(changes h).1,(changes h).2.1,contrast h⟩
  rintro ⟨i,j,k,u⟩
  obtain ⟨n,a,e⟩ := Orders.split i
  obtain ⟨r,b,f⟩ := Orders.split j
  rw [(Orders.known e).1,(Orders.known f).1] at k
  rw [(Orders.known e).2,(Orders.known f).2] at u
  subst r
  obtain ⟨w,t,h⟩ := fixed_scale e f u 0 1
  exact ⟨w,n,1+5*t,h,by omega⟩

end Xinghan.Joint.EdgeScore
