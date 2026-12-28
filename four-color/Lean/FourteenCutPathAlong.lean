import FourteenCutPathCurrent

/-! 边位置上的任意有限路给出整数流。不要求路径简单，也不限定穿过多少个空面。 -/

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

def undirected (G : Graph V) (F : V → V → Prop) :=
  ∀ x y, G.edge x y → F x y → F y x

def passes (fs : List (Face V)) (F : V → V → Prop) (e f : Edge V) :=
  Walk (tie fs) (fun a => F a.1 a.2) e f

theorem one (m : Completion.scene G s v Y fs) (d : undirected (cut G v) F)
    (t : tie fs e f) (a : F e.1 e.2) (b : F f.1 f.2) :
    ∃ J, current fs F e f J := by
  cases t with
  | reverse x y =>
    refine ⟨_,skip _ _ ?_⟩
    intro i j
    simp only [pin,dot]
    grind only
  | corner u =>
    exact ⟨_,unit m u a (d _ _ ((cut G v).symm (tri_edges m.shortest.1.1 u).2.2) b)⟩

theorem along (m : Completion.scene G s v Y fs) (d : undirected (cut G v) F)
    (p : passes fs F e f) : ∃ J, current fs F e f J := by
  induction p with
  | start => exact ⟨_,skip _ _ fun _ _ => rfl⟩
  | step prev t b ih =>
    obtain ⟨J,h⟩ := ih
    rcases t with t|t
    · obtain ⟨K,u⟩ := one m d t prev.ends b
      exact ⟨_,h.add u⟩
    obtain ⟨K,u⟩ := one m d t b prev.ends
    exact ⟨_,h.add u.reverse⟩

theorem actual (m : Completion.scene G s v Y fs) (i : Seat) :
    edge Y i ∈ fs.flatMap sides ∧ (Y (next i), Y i) ∉ fs.flatMap sides := by
  have e : (Y i,Y (next i)) ∈ border Y := by cases i <;> simp [border,next]
  have h : 0 < flow (fs.flatMap sides) (Y i) (Y (next i)) := by
    unfold flow
    rw [Surgery.side_sum m.shortest.1 (unit_skew _ _)]
    exact Core.forward_pos e (Surgery.rim_clean m.wheel _ _ e)
  exact ⟨positive_mem h,Eliminate.no_return (SmallControl.sides_once m.wheel m.shortest) h⟩

end Xinghan.Joint.CutPath
