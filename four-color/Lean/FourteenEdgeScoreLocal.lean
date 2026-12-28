import FourteenOrdersResult

/-! 任何图都适用的逐边等式。每条边可以自行提供一个数，不要求这个数是原图顶点。 -/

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

def energy (α β γ : Int) :=
  (α-β)*(α-β) + 2*(α+β)*(α+β) + γ*γ

theorem square (α β γ : Int) :
    2 * score α β γ = energy α β (α+β+2*γ) := by
  unfold score gapValue energy
  grind only

theorem reverse (α β γ : Int) :
    score (2*α) (2*β) (γ-α-β) = 2 * energy α β γ := by
  unfold score gapValue energy
  grind only

theorem twice (h : odd α) : odd (2*α) := by
  obtain ⟨n,b,rfl,k⟩ := h
  exact ⟨n,2*b,by grind only,by omega⟩

theorem separate (h : odd (energy α β γ)) :
    reading (2*α) = reading (2*β) ∧
    unit (2*α) % 5 ≠ unit (2*β) % 5 ∧
    unpack (unit (2*α)) ≠ unpack (unit (2*β)) :=
  Orders.distinct (γ:=γ-α-β) (by rw [reverse]; exact twice h)

theorem cancel (a : Int) : ¬5 ∣ a → ¬5 ∣ 2*a := by omega

theorem doubled {n : Nat} (k : reduced α n β) : reduced (2*α) n (2*β) :=
  ⟨by rw [k.1]; grind only,cancel _ k.2⟩

theorem read_twice (α : Int) : reading (2*α) = reading α ∧ unit (2*α) = 2*unit α := by
  by_cases e : α = 0
  · simp [e,Orders.unit]
  obtain ⟨n,b,h⟩ := Orders.split e
  rw [(Orders.known h).1,(Orders.known h).2,(Orders.known (doubled h)).1,
    (Orders.known (doubled h)).2]
  exact ⟨rfl,rfl⟩

theorem contrast (h : odd (energy α β γ)) :
    reading α = reading β ∧ unit α % 5 ≠ unit β % 5 := by
  obtain ⟨i,j,_⟩ := separate h
  rw [(read_twice α).1,(read_twice β).1] at i
  rw [(read_twice α).2,(read_twice β).2] at j
  exact ⟨i,by omega⟩

end Xinghan.Joint.EdgeScore
