import FourteenCutPathAlong

/-! 在两个外端点补上缺失的反向读数，得到可直接在原顶点上积分的整数边差。 -/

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

noncomputable def patch (J : V → V → Int) (e f : Edge V) (a b : V) :=
  J a b - dot e.1 e.2 b a + dot f.1 f.2 b a

theorem amended (m : Completion.scene G s v Y fs)
    (i : Seat) (n : (a,b) ∈ fs.flatMap sides) :
    dot (edge Y i).1 (edge Y i).2 b a = 0 := by
  have h := (actual m i).2
  simp only [edge,dot]
  grind only

theorem original (m : Completion.scene G s v Y fs) (i j : Seat)
    (n : (a,b) ∈ fs.flatMap sides) (J : V → V → Int) :
    patch J (edge Y i) (edge Y j) a b = J a b := by
  rw [patch,amended m i n,amended m j n]
  omega

theorem current.skew (m : current fs F e f J) : skew G 0 (patch J e f) := by
  intro a b _
  have u := m.balance a b
  unfold patch
  unfold pin at u
  exact ⟨0,by omega⟩

theorem current.flat (m : Completion.scene G s v Y fs)
    (u : current fs F (edge Y i) (edge Y j) J) :
    flat fs 0 (patch J (edge Y i) (edge Y j)) := by
  intro a b c t
  rw [original m _ _ (mem t),original m _ _ (mem (rotate t)),
    original m _ _ (mem (rotate (rotate t))),u.face _ _ _ t]
  exact Int.dvd_zero _

theorem no_change (m : Completion.scene G s v Y fs) (d : undirected (cut G v) F)
    (u : current fs F (edge Y i) (edge Y j) J) (q : F (Y i) (Y (next i)))
    (r : F (Y j) (Y (next j))) (n : ¬F x y) :
    patch J (edge Y i) (edge Y j) x y = 0 := by
  have a := d _ _ (m.wheel.edge i) q
  have b := d _ _ (m.wheel.edge j) r
  have t := u.off _ _ n
  simp only [patch,edge,dot]
  grind only

end Xinghan.Joint.CutPath
