import FourteenAxisRoute

/-! 只沿一条两方向路径的可达部分对换。全同的面与全异的面在手术后各自保持原样。 -/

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
open Xinghan.Boundary (exchange exchange_twice)
variable {i j : Seat} {α β : Int}

theorem shifted (d : layout G fs A U) (a : α%3 = α) (b : β%3 = β) (e : Edge V) :
    layout G fs A (swap fs U α β e) := by
  refine ⟨?_,?_,d.set,?_⟩
  · intro x y
    change act fs U α β e (x,y) % 3 = act fs U α β e (x,y)
    have t : val U (x,y) % 3 = val U (x,y) := d.ring _ _
    unfold act Boundary.exchange
    grind only
  · intro x y h
    exact (on_pair (.inl (.reverse x y))).mpr (d.edges x y h)
  intro x y z t
  have h := on_pair (U := U) (e := e) (α := α) (β := β) (.inl (.corner t))
  exact (not_congr h).trans (d.distinct _ _ _ t)

theorem changed (p : selected α β (val U e)) (q : selected α β (val U f))
    (t : α ≠ β) (d : ¬route fs U α β e f) :
    ¬ (val U e = val U f ↔ act fs U α β e e = act fs U α β e f) := by
  have u : route fs U α β e e := .start p
  rw [stable d,act,ite_eq_left u]
  unfold selected at *
  unfold Boundary.exchange
  grind only

def edge (Y : Seat → V) (i : Seat) : Edge V := (Y i,Y (next i))

theorem boundary_fixed (m : Completion.scene G s v Y fs) (bad : ¬DoubleUse G v)
    (a : piece Y fs (rest A) τ) (t : seen Y fs τ)
    (d : layout (cut G v) fs A U) (k : layout (cut G v) fs A W)
    (i j : Seat) : outer Y U i = outer Y U j ↔ outer Y W i = outer Y W j :=
  same_outer m d.ring d.edges (read_spec U fs) k.ring k.edges (read_spec W fs)
    (rigid_piece m bad (restore_piece m d) a t (restore_piece m k)) i j

theorem all_linked (m : Completion.scene G s v Y fs) (bad : ¬DoubleUse G v)
    (a : piece Y fs (rest A) τ) (t : seen Y fs τ)
    (d : layout (cut G v) fs A U) (p : α % 3 = α) (q : β % 3 = β) (u : α ≠ β)
    (x : selected α β (outer Y U i)) (y : selected α β (outer Y U j)) :
    route fs U α β (edge Y i) (edge Y j) := by
  apply Classical.byContradiction
  intro no
  exact changed x y u no (boundary_fixed m bad a t d (shifted d p q (edge Y i)) i j)

end Xinghan.Joint.Axis
