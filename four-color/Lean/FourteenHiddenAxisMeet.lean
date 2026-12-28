import FourteenHiddenAxisBase

/-! 外圈没有方向一。两条端点交替的路必须在内侧同一条方向一的边会合。 -/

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

def junction (G : Graph V) (Y : Seat → V) (fs : List (Face V)) (U : V → V → Int)
    (o : Seat) (x y : V) :=
  G.edge x y ∧ U x y = 1 ∧
    route fs U 0 1 (Axis.edge Y (next (next o))) (x,y) ∧
    route fs U 2 1 (Axis.edge Y o) (x,y)

theorem hidden (n : normalized Y U o) (i : Seat) : Axis.outer Y U i ≠ 1 := by
  obtain ⟨p,q,r,s,t⟩ := n
  rcases circle o i with rfl|rfl|rfl|rfl|rfl <;> omega

theorem inside (m : Completion.scene G s v Y fs) (d : layout (cut G v) fs A U)
    (n : normalized Y U o) (t : U x y = 1) : ¬Core.outer Y x y := by
  have k (i : Seat) : U (Y i) (Y (next i)) ≠ 1 ∧ U (Y (next i)) (Y i) ≠ 1 := by
    rw [← d.edges _ _ (m.wheel.edge i)]
    exact ⟨hidden n i,hidden n i⟩
  have a := k .p
  have b := k .q
  have c := k .r
  have e := k .s
  have f := k .t
  simp only [Core.outer,border,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,next] at *
  grind only

theorem meet (m : Completion.scene G s v Y fs) (d : layout (cut G v) fs A U)
    (r : route fs U 0 1 (Axis.edge Y (next (next o))) (Axis.edge Y (back o)))
    (t : route fs U 2 1 (Axis.edge Y o) (Axis.edge Y (next (next (next o))))) :
    ∃ x y, junction (cut G v) Y fs U o x y := by
  obtain ⟨x,y,e,a,b⟩ := interlace m (H := fun x y => Axis.selected 2 1 (U x y))
    (channel d.edges 0 1) o r t
  have k : Axis.selected 0 1 (U x y) := a.ends
  have w : Axis.selected 2 1 (U x y) := b.ends
  unfold Axis.selected at k w
  exact ⟨x,y,e,by omega,a,b⟩

theorem unavoidable (m : Completion.scene G s v Y fs) (bad : ¬DoubleUse G v)
    (a : piece Y fs (rest A) τ) (t : seen Y fs τ)
    (d : layout (cut G v) fs A U) (n : normalized Y U o) :
    ∃ x y, junction (cut G v) Y fs U o x y ∧ ¬Core.outer Y x y := by
  obtain ⟨p,q,r,s,u⟩ := n
  have z := all_linked m bad a t d (i := next (next o)) (j := back o)
    (α := 0) (β := 1) rfl rfl (by omega) (.inl r) (.inl u)
  have w := all_linked m bad a t d (i := o) (j := next (next (next o)))
    (α := 2) (β := 1) rfl rfl (by omega) (.inl p) (.inl s)
  obtain ⟨x,y,e⟩ := meet m d z w
  exact ⟨x,y,e,inside m d ⟨p,q,r,s,u⟩ e.2.1⟩

end Xinghan.Joint.HiddenAxis
