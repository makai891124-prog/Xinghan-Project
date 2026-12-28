import FourteenCutPathIntegral

/-! 两条沿三角面走的路，外端点交替时必有共同的可用边。允许两路使用不同的边表限制。 -/

namespace Xinghan.Joint.CutPath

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
variable {F : V → V → Prop} {g₁ : Edge V}

def on_edge (G : Graph V) (e : Edge V) := G.edge e.1 e.2

theorem endpoint (m : Completion.scene G s v Y fs) (t : tie fs e f)
    (u : on_edge (cut G v) e) : on_edge (cut G v) f := by
  cases t with
  | reverse => exact (cut G v).symm u
  | corner t => exact (cut G v).symm (tri_edges m.shortest.1.1 t).2.2

theorem follow (m : Completion.scene G s v Y fs) {H : V → V → Prop}
    (p : V → Int) (c : ∀ x y, (cut G v).edge x y → H x y → p x = p y)
    (r : passes fs H e f) (t : on_edge (cut G v) e) :
    on_edge (cut G v) f ∧ p e.1 = p f.1 := by
  induction r with
  | start => exact ⟨t,rfl⟩
  | @step j k l d a ih =>
    obtain ⟨u,h⟩ := ih
    have z := c _ _ u l.ends
    rcases d with d|d
    · refine ⟨endpoint m d u,h.trans ?_⟩
      cases d with
      | reverse => exact z
      | corner => rfl
    have n : on_edge (cut G v) k := by
      cases d with
      | reverse => exact (cut G v).symm u
      | corner t => exact (tri_edges m.shortest.1.1 t).1
    refine ⟨n,h.trans ?_⟩
    cases d with
    | reverse => exact z
    | corner => rfl

theorem overlap (m : Completion.scene G s v Y fs) {H : V → V → Prop} (d : undirected (cut G v) F)
    (r : passes fs F (edge Y i) (edge Y j))
    (t : passes fs H (edge Y i₃) (edge Y i₄))
    (n : ∀ p, step (cut G v) F Y i j p → p (Y i₃) ≠ p (Y i₄)) :
    ∃ x y, (cut G v).edge x y ∧ F x y ∧ H x y := by
  apply Classical.byContradiction
  intro no
  obtain ⟨p,h⟩ := integrate m d r
  have c (x y : V) (e : (cut G v).edge x y) (a : H x y) : p x = p y :=
    h.off _ _ e fun b => no ⟨x,y,e,b,a⟩
  exact n p h (follow m p c t (m.wheel.edge _)).2

end Xinghan.Joint.CutPath
