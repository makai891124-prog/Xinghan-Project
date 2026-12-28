import FourteenAxisLayout

/-! 边界读数相同或整体反号时，任意两条外边是否同方向这一答案完全相同。 -/

namespace Xinghan.Joint.Axis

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
open Xinghan.Joint.Eliminate (validFaces)
variable {p q : V → Int}

open Xinghan.Joint.FanField
variable {σ τ ρ : V → V → V → Int} {g : V → Color}
open Xinghan.Shadow (next atSeat)
open Xinghan.Fixed (pos)
open Xinghan.Joint.SignField
variable {o : Seat} {Q R S T : Seat → Int} {m n h : Int}
open Xinghan.Joint.RimSignal
variable {r t : Int}
open Xinghan.Joint.Winding
open Xinghan.Joint.TripleField
open Xinghan.Joint.Clusters (part)
variable {A B C : V → V → V → Prop} {θ : V → V → V → Int}
open Xinghan.Joint.Pieces
variable {e f : Edge V}

def outer (Y : Seat → V) (U : V → V → Int) (i : Seat) := U (Y i) (Y (next i))

theorem boundary_step (m : Completion.scene G s v Y fs)
    (a : aligned (cut G v) U) (r : reads fs U σ) (i : Seat) :
    rim Y fs σ (next i) = (outer Y U i - outer Y U (next i)) % 3 := by
  rw [rim,measured r,outside_sum m.shortest.1 m.wheel,back_next,← a _ _ (m.wheel.edge i)]
  rfl

theorem constant (F : Seat → Int) (e : ∀ i, F i % 3 = F (next i) % 3) (i j : Seat) :
    F i % 3 = F j % 3 := by
  have a := e i
  have b := e (next i)
  have c := e (next (next i))
  have d := e (next (next (next i)))
  rcases circle i j with rfl|rfl|rfl|rfl|rfl <;> omega

theorem same_outer (m : Completion.scene G s v Y fs)
    (d : ternary U) (a : aligned (cut G v) U) (r : reads fs U σ)
    (f : ternary W) (b : aligned (cut G v) W) (s : reads fs W τ)
    (e : rim Y fs σ = rim Y fs τ ∨ opposite (rim Y fs σ) (rim Y fs τ))
    (i j : Seat) : outer Y U i = outer Y U j ↔ outer Y W i = outer Y W j := by
  have p (i : Seat) : outer Y U i % 3 = outer Y U i := d _ _
  have q (i : Seat) : outer Y W i % 3 = outer Y W i := f _ _
  have p₁ := p i
  have p₂ := p j
  have q₁ := q i
  have q₂ := q j
  rcases e with e|e
  · have t : ∀ i, (outer Y U i - outer Y W i)%3 =
          (outer Y U (next i) - outer Y W (next i))%3 := by
      intro k
      have u := congrFun e (next k)
      rw [boundary_step m a r,boundary_step m b s] at u
      omega
    have u := constant (fun k => outer Y U k - outer Y W k) t i j
    omega
  have t : ∀ i, (outer Y U i + outer Y W i)%3 =
      (outer Y U (next i) + outer Y W (next i))%3 := by
    intro k
    have u := e (next k)
    rw [boundary_step m a r,boundary_step m b s] at u
    omega
  have u := constant (fun k => outer Y U k + outer Y W k) t i j
  omega

end Xinghan.Joint.Axis
