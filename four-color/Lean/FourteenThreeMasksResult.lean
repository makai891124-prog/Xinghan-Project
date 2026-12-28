import FourteenThreeMasksPartition

/-! 固定首位的改动可以让另两套标记交换归属，二者的总数严格保持。 -/

namespace Xinghan.Joint.ThreeMasks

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

open Xinghan.Joint.Gauge
open Xinghan.Joint.StripFlow (sheet)
open Xinghan.Joint.OddFlow (insideList current)
open Xinghan.Joint.Repaint (first second)
open Xinghan.Joint.Detach (unbroken size)
open Xinghan.Joint.ChangeField (routes)
open Xinghan.Joint.Prescribe (realized fits)
open Xinghan.Joint.Orbit (records)
variable {g g₁ g₂ : V → Color} {r : Color → Color}
  {μ ν : V → Bool} {T M N : V → V → Int} {A : V → V → Prop}

noncomputable def rest (fs : List (Face V)) (D : List (Edge V)) (g : V → Color) :=
  size D (current fs (Prod.swap ∘ g)) + size D (current fs (Relay.retag ∘ g))

theorem rest_eq (m : sheet G v Y fs) (d : insideList Y fs D)
    (a : Proper (cut G v).edge g) :
    rest fs D g = total D (fixedCost fs (first g)) := by
  have h := split m d a (own m d g)
  rw [count m d a] at h
  unfold rest
  omega

theorem invariant (m : sheet G v Y fs) (d : insideList Y fs D)
    (a : Proper (cut G v).edge g) (b : Proper (cut G v).edge g₁)
    (h : first g = first g₁) :
    rest fs D g = rest fs D g₁ := by
  rw [rest_eq m d a,rest_eq m d b,h]

theorem tie (m : sheet G v Y fs) (d : insideList Y fs D)
    (u : least (cut G v) fs D g) (b : Proper (cut G v).edge g₁)
    (h : first g = first g₁) (i : size D (current fs g₁) ≤ size D (current fs g)) :
    least (cut G v) fs D g₁ := by
  refine ⟨b,fun g₂ a => Int.le_trans ?_ (u.2 g₂ a)⟩
  rw [split m d b (own m d g₁),split m d u.1 (own m d g),h]
  omega

theorem three (m : sheet G v Y fs) (d : insideList Y fs D)
    (a : Proper (cut G v).edge g) :
    ∃ g₁, least (cut G v) fs D g₁ ∧ optimal Y fs D g₁ ∧
      optimal Y fs D (Prod.swap ∘ g₁) ∧ optimal Y fs D (Relay.retag ∘ g₁) := by
  obtain ⟨g₁,u,j⟩ := simultaneous m d a
  exact ⟨g₁,u,minimal m d u,j _ interchange,j _ Relay.retag_inj⟩

end Xinghan.Joint.ThreeMasks
