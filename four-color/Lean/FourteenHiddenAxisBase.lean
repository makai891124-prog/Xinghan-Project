import FourteenCutPathResult

/-! 把第二批面的最后一条外边标成零，外圈读数就固定成二、二、零、二、零。 -/

namespace Xinghan.Joint.HiddenAxis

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
open Xinghan.Joint.Axis
variable {i j i₁ i₂ i₃ i₄ : Seat} {α β : Int} {J K : V → V → Int}
open Xinghan.Joint.CutPath

def rebase (U : V → V → Int) (t : Int) := fun x y => (U x y - t) % 3

def normalized (Y : Seat → V) (U : V → V → Int) (o : Seat) :=
  values (Axis.outer Y U) o 2 2 0 2 0

theorem based (m : Completion.scene G s v Y fs) (h : piece Y fs A σ) (o : Seat) :
    ∃ U, layout (cut G v) fs A U ∧ reads fs U σ ∧ Axis.outer Y U (back o) = 0 := by
  obtain ⟨W,_,a,t⟩ := develop m h
  let c := Axis.outer Y W (back o)
  let U := rebase W c
  have b : ternary U := by intro i j; unfold U rebase; omega
  have d : aligned (cut G v) U := by
    intro x y e
    unfold U rebase
    rw [a _ _ e]
  have r : reads fs U σ := by
    intro x y z f
    rw [← t _ _ _ f]
    unfold turn U rebase
    omega
  refine ⟨U,as_layout h b d r,r,?_⟩
  change (c - c) % 3 = 0
  omega

theorem normalize (m : Completion.scene G s v Y fs) (h : piece Y fs A σ)
    (q : values (rim Y fs σ) o 1 0 2 1 2) :
    ∃ U, layout (cut G v) fs A U ∧ reads fs U σ ∧ normalized Y U o := by
  obtain ⟨U,d,r,t⟩ := based m h o
  have p (i : Seat) : Axis.outer Y U i % 3 = Axis.outer Y U i := d.ring _ _
  obtain ⟨a,b,c,e,_⟩ := q
  have u := boundary_step m d.edges r (back o)
  rw [next_back,a] at u
  rw [boundary_step m d.edges r] at b c e
  have p₁ := p o
  have p₂ := p (next o)
  have p₃ := p (next (next o))
  have p₄ := p (next (next (next o)))
  refine ⟨U,d,r,?_,?_,?_,?_,t⟩ <;> omega

end Xinghan.Joint.HiddenAxis
