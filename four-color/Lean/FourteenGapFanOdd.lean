import FourteenGapFanCycle

/-! 绕奇数步回到起点时，只看空位中出现奇数次的值，就能反推出中心。 -/

namespace Xinghan.Joint.GapFan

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
open Xinghan.Joint.Reading (faithful)
variable {α β : L} {l' : List V}

theorem exact [DecidableEq L] (m : net G) (h : faithful G R p)
    (t : tri G u v w) (d : run G x a a l) (k : α ∈ page p u v w) :
    l.length = l.length * hit α (p (vertex x)) +
      2 * (rim p l).count α + (word p x a l).count α := by
  have b := loop m h.1 t d α
  rwa [(h.2 _ _ _ t).count,ite_eq_left k,Nat.mul_one] at b

theorem zero [DecidableEq L] (m : net G) (h : faithful G R p)
    (t : tri G u v w) (d : run G x a a l) :
    (word p x a l).count (p (vertex x)) = 0 := by
  have r := loop m h.1 t d (p (vertex x))
  rw [(h.2 _ _ _ t).count,hit,ite_eq_left rfl] at r
  split at r <;> simp only [Nat.mul_zero,Nat.mul_one] at r <;> omega

theorem other [DecidableEq L] (m : net G) (h : faithful G R p)
    (t : tri G u v w) (d : run G x a a l)
    (k : α ∈ page p u v w) (i : p (vertex x) ≠ α) :
    2 * (rim p l).count α + (word p x a l).count α = l.length := by
  have b := exact m h t d k
  rwa [hit,ite_eq_right i,Nat.mul_zero,Nat.zero_add,eq_comm] at b

theorem odd [DecidableEq L] (m : net G) (h : faithful G R p)
    (t : tri G u v w) (d : run G x a a l) (r : l.length % 2 = 1)
    (k : α ∈ page p u v w) :
    (word p x a l).count α % 2 = 1 ↔ p (vertex x) ≠ α := by
  by_cases i : p (vertex x) = α
  · subst α
    rw [zero m h t d]
    simp
  have e := other m h t d k i
  exact ⟨fun _ => i,fun _ => by omega⟩

theorem required [DecidableEq L] (m : net G) (h : faithful G R p)
    (t : tri G u v w) (d : run G x a a l) (r : l.length % 2 = 1)
    (k : α ∈ page p u v w) :
    α ∈ word p x a l ↔ p (vertex x) ≠ α := by
  rw [← List.count_pos_iff]
  constructor
  · rintro u rfl
    rw [zero m h t d] at u
    omega
  intro i
  have q := (odd m h t d r k).mpr i
  omega

end Xinghan.Joint.GapFan
