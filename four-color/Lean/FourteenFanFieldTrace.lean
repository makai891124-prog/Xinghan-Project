import FourteenFanFieldCorner

/-! 在有向扇中取起点。每道门至多一个来路，重访起点之前，积分没有多值性。 -/

namespace Xinghan.Joint.FanField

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


def single (D : List (Edge V)) := ∀ a b c, (a,c) ∈ D → (b,c) ∈ D → a = b

theorem single_at (m : Completion.scene G s v Y fs) (x : V) : single (linkTable fs x) := by
  intro a b c h t
  exact Core.one_third m.wheel m.shortest (rotate (mem_table.mp h)) (rotate (mem_table.mp t))

theorem no_in (m : Completion.scene G s v Y fs) (o : Seat) (x : V) :
    (x,Y (Shadow.next o)) ∉ linkTable fs (Y o) := by
  have e : (Y o,Y (Shadow.next o)) ∈ border Y := by cases o <;> simp [border,Shadow.next]
  have h : 0 < flow (fs.flatMap sides) (Y o) (Y (Shadow.next o)) := by
    unfold flow
    rw [Surgery.side_sum m.shortest.1 (unit_skew _ _)]
    exact Core.forward_pos e (Surgery.rim_clean m.wheel _ _ e)
  intro f
  apply Eliminate.no_return (SmallControl.sides_once m.wheel m.shortest) h
  rcases mem_table.mp f with i|i|i <;> exact List.mem_flatMap.mpr ⟨_,i,by simp [sides]⟩

inductive trace (D : List (Edge V)) (W : V → V → Int) (r : V) : V → Int → Prop
  | start : trace D W r r 0
  | step {a b : V} {n : Int} (h : trace D W r a n) (e : (a,b) ∈ D) (t : b ≠ r) :
      trace D W r b (n + W a b)

theorem unique (h : single D) {r : V} {n m : Int}
    (i : trace D W r x n) (j : trace D W r x m) : n = m := by
  induction i generalizing m with
  | start =>
    cases j with
    | start => rfl
    | step _ _ t => exact False.elim (t rfl)
  | step i e t ih =>
    cases j with
    | start => exact False.elim (t rfl)
    | step j f _ =>
      cases h _ _ _ e f
      rw [ih j]

end Xinghan.Joint.FanField
