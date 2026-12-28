import FourteenSquareStepResult

/-! 边的两侧各有一次观测。一个区域若只取了一侧，该边就给它一个单位的容量。 -/

namespace Xinghan.Joint.UnitCuts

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
open Xinghan.Joint.StripFlow (sheet)
open Xinghan.Joint.OddFlow (insideList)
open Xinghan.Joint.BinaryRows (row row_at)
open Xinghan.Joint.Relative (one)
open Xinghan.Joint.Repaint (first second)
open Xinghan.Joint.OneSeat (single)
variable {g : V → Color} {μ h : V → Bool} {p : V → Int}
  {α β γ δ : Int} {i₁ i₂ : Seat}
open Xinghan.Joint.SquareStep (small double narrow feeds)
variable {A B : V → V → Prop} {F : (V → V → Prop) → Prop}
  {b₁ b₂ : (V → V → Prop) → Int}

def meet (A B : V → V → Prop) (x y : V) := A x y ∧ B x y

def join (A B : V → V → Prop) (x y : V) := A x y ∨ B x y

def other (A : V → V → Prop) (x y : V) := ¬ A x y

structure domain (F : (V → V → Prop) → Prop) : Prop where
  cap : ∀ A B, F A → F B → F (meet A B)
  cup : ∀ A B, F A → F B → F (join A B)
  flip : ∀ A, F A → F (other A)

structure regular (F : (V → V → Prop) → Prop) (b : (V → V → Prop) → Int) : Prop where
  add : ∀ A B, F A → F B → b (meet A B) + b (join A B) = b A + b B
  rev : ∀ A, F A → b (other A) = -b A

noncomputable def hit (A : V → V → Prop) (x y : V) : Int := if A x y then 1 else 0

noncomputable def sign (A : V → V → Prop) (x y : V) := hit A x y - hit A y x

noncomputable def toll (A : V → V → Prop) (x y : V) : Int := if A x y ↔ A y x then 0 else 1

noncomputable def capacity (D : List (Edge V)) (A : V → V → Prop) := total D (toll A)

def fits (F : (V → V → Prop) → Prop) (D : List (Edge V)) (b : (V → V → Prop) → Int) :=
  ∀ A, F A → b A ≤ capacity D A

theorem cap_cons (D : List (Edge V)) (A : V → V → Prop) (x y : V) :
    capacity ((x,y)::D) A = toll A x y + capacity D A := total_cons _ _ _ _

theorem cap_sub (A B : V → V → Prop) (x y : V) :
    toll (meet A B) x y + toll (join A B) x y ≤ toll A x y + toll B x y := by
  unfold toll meet join
  grind only

theorem uncross (A B : V → V → Prop) (D : List (Edge V)) :
    capacity D (meet A B) + capacity D (join A B) ≤ capacity D A + capacity D B := by
  induction D with
  | nil => exact Int.le_refl _
  | cons e D ih =>
    obtain ⟨x,y⟩ := e
    have t := cap_sub A B x y
    simp only [cap_cons]
    omega

theorem hit_add (A B : V → V → Prop) (x y : V) :
    hit (meet A B) x y + hit (join A B) x y = hit A x y + hit B x y := by
  unfold hit meet join
  grind only

theorem hit_other (A : V → V → Prop) (x y : V) :
    hit (other A) x y = 1 - hit A x y := by
  unfold hit other
  grind only

end Xinghan.Joint.UnitCuts
