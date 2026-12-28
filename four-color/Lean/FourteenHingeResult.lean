import FourteenHingeContact

/-! 方向一从未落在空面时，从两条路得到一对同号面，每面各交出负一。 -/

namespace Xinghan.Joint.Hinge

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
open Xinghan.Joint.HiddenAxis
open Xinghan.Joint.Area

def low (fs : List (Face V)) (Y : Seat → V) (U : V → V → Int) (o : Seat) (x y : V) :=
  route fs U 0 1 (Axis.edge Y (next (next o))) (x,y)
def high (fs : List (Face V)) (Y : Seat → V) (U : V → V → Int) (o : Seat) (x y : V) :=
  route fs U 2 1 (Axis.edge Y o) (x,y)

theorem two_levels (m : Completion.scene G s v Y fs) (d : layout (cut G v) fs A U)
    (r : route fs U 0 1 (Axis.edge Y (next (next o))) (Axis.edge Y (back o)))
    (t : route fs U 2 1 (Axis.edge Y o) (Axis.edge Y (next (next (next o))))) :
    ∃ p q, chart (cut G v) Y o p q (low fs Y U o) (high fs Y U o) ∧
      coupled (cut G v) U p q := by
  obtain ⟨p,a⟩ := integrate m (both_ways (channel d.edges 0 1) fs _) (restrict_path r)
  obtain ⟨q,b⟩ := integrate m (both_ways (channel d.edges 2 1) fs _) (restrict_path t)
  have h := chart_of m.wheel a b
  refine ⟨_,_,h,?_,?_⟩
  · intro x y e u
    apply Classical.byContradiction
    intro k
    have z : Axis.selected 0 1 (U x y) := (h.xstep _ _ e k).ends
    unfold Axis.selected at z
    omega
  intro x y e u
  apply Classical.byContradiction
  intro k
  have z : Axis.selected 2 1 (U x y) := (h.ystep _ _ e k).ends
  unfold Axis.selected at z
  omega

theorem strong (m : Completion.scene G s v Y fs) (bad : ¬DoubleUse G v)
    (a : piece Y fs (rest A) τ) (t : seen Y fs τ) (d : layout (cut G v) fs A U)
    (n : normalized Y U o) (u : pure fs A U) :
    ∃ p q x y z w, diamond fs U p q x y z w ∧ junction (cut G v) Y fs U o x y ∧
      ¬Core.outer Y x y := by
  obtain ⟨p,q,r,s,b⟩ := n
  have h := all_linked m bad a t d (i := next (next o)) (j := back o)
    (α := 0) (β := 1) rfl rfl (by omega) (.inl r) (.inl b)
  have i := all_linked m bad a t d (i := o) (j := next (next (next o)))
    (α := 2) (β := 1) rfl rfl (by omega) (.inl p) (.inl s)
  obtain ⟨P,Q,e,k⟩ := two_levels m d h i
  obtain ⟨x,y,z,w,c⟩ := pure_contact m d k e u
  have g := (tri_edges m.shortest.1.1 c.left).1
  exact ⟨P,Q,x,y,z,w,c,⟨g,c.hidden,e.xstep _ _ g c.hit.1,e.ystep _ _ g c.hit.2⟩,
    inside m d ⟨p,q,r,s,b⟩ c.hidden⟩

end Xinghan.Joint.Hinge
