import FourteenCreasePattern

/-! 定向翻转只改变符号。以同一条边为起点，两面的符号是否相同恰好给出第三点同色与否。 -/

namespace Xinghan.Joint.Crease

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
open Xinghan.Joint.SignField
open Xinghan.Boundary (Pattern Renaming)
variable {g' : V → Color} {P : V → V → V → Prop}

def label (g : V → Color) := report (observed g)

theorem labels (m : Completion.scene G s v Y fs) (a : Proper (cut G v).edge g)
    (t : side fs x y z) :
    (label g x y z = 1 ∨ label g x y z = -1) ∧
    label g x y z = label g y z x ∧ label g x y z = -label g y x z ∧
    turn (observed g) x y z = label g x y z % 3 := by
  have ab := a _ _ (t.edge m)
  have bc := a _ _ (t.roll.edge m)
  have ca := a _ _ (t.roll.roll.edge m)
  obtain ⟨r,s,u⟩ := RimSignal.all_directions ab bc ca
  have p := dir_range (g x) (g y)
  have q := dir_range (g x) (g z)
  have h := dir_range (g y) (g z)
  unfold label report turn observed
  rw [dir_symm (g y) (g x)]
  have eq := different_turn (show direction (g x) (g y) % 3 ≠ direction (g x) (g z) % 3 by omega)
    (show direction (g x) (g z) % 3 ≠ direction (g y) (g z) % 3 by omega) (by omega)
  split <;> split <;> split <;> omega

theorem fold_read (m : Completion.scene G s v Y fs) (a : Proper (cut G v).edge g)
    (f : side fs x y z) (t : side fs x y w) :
    label g x y z = label g x y w ↔ g z = g w := by
  constructor
  · intro e
    have u := (labels m a f).2.2.2
    have r := (labels m a t).2.2.2
    rw [e] at u
    apply dir_injective (a _ _ (f.roll.roll.edge m)).symm (a _ _ (t.roll.roll.edge m)).symm
    have k := dir_range (g x) (g z)
    have l := dir_range (g x) (g w)
    unfold turn observed at u r
    omega
  intro e
  unfold label report turn observed
  rw [e]

end Xinghan.Joint.Crease
