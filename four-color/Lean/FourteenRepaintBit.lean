import FourteenRelativeResult

/-! 固定第一位后，绝对翻动和相对翻动怎样作用于实际着色与三方向读数。 -/

namespace Xinghan.Joint.Repaint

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
open Xinghan.Joint.SignField (report)
variable {μ h k₁ : V → Bool} {F R J : V → V → Prop} {g g₁ : V → Color}
  {p : V → Int} {A B : V → Prop} {C : (V → Prop) → (V → Prop) → Prop}
open Xinghan.Joint.Relative

def first (g : V → Color) : V → Bool := fun x => (g x).1
def second (g : V → Color) : V → Bool := fun x => (g x).2
def change (t b : Bool) := if t then !b else b

def paint (g : V → Color) (h : V → Bool) : V → Color :=
  fun x => (first g x,change (h x) (second g x))

theorem equality (a b c d : Bool) :
    change a b = change c d ↔ ((a = c) ↔ (b = d)) := by
  by_cases k : a = c
  · subst c
    unfold change
    split <;> simp
  have t := Bool.eq_not_of_ne k
  unfold change
  rw [t]
  have l := Bool.eq_false_or_eq_true c
  have i := Bool.eq_false_or_eq_true b
  have j := Bool.eq_false_or_eq_true d
  grind only

theorem valid (a : Proper G.edge g) (t : realizes G (first g) F h) :
    Proper G.edge (paint g h) := by
  intro i j e l
  have d := congrArg Prod.fst l
  have w : first g i = first g j := d
  have r : second g i = second g j :=
    (equality _ _ _ _).mp (congrArg Prod.snd l) |>.mp (t.1 _ _ e w)
  exact a _ _ e (Prod.ext w r)

theorem fixed (g : V → Color) (i : h x = false) : paint g h x = g x := by
  simp [paint,change,i,first,second]

theorem intact (t : realizes G (first g) F h) (e : G.edge x y) (r : ¬ F x y) :
    observed (paint g h) x y = observed g x y := by
  have l : h x = h y := Classical.byContradiction (fun j => r ((t.2 _ _ e).mpr j))
  simp [observed,direction,paint,equality,l,first,second]

theorem negative (t : realizes G (first g) F h) (e : G.edge x y) (r : F x y) :
    observed (paint g h) x y = (-observed g x y) % 3 := by
  have i := (t.2 _ _ e).mp r
  have k : first g x ≠ first g y := fun j => i (t.1 _ _ e j)
  unfold first at k
  simp [observed,direction,paint,equality,i,k,first,second]
  split <;> simp

end Xinghan.Joint.Repaint
