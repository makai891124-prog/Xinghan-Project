import FourteenTracePriceRoute

/-! 一旦允许交换，每条原绕行的费用都下降二，而且与交换前后的具体实现无关。 -/

namespace Xinghan.Joint.TracePrice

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
open Xinghan.Joint.UnitCuts
variable {Q : Face V → Int} {f : Face V} {P : V → V → Int}
open Xinghan.Joint.FaceCuts
open Xinghan.Joint.PortField (inlet admissible)
variable {i₃ i₄ o : Seat}
open Xinghan.Joint.PortPairs
open Xinghan.Joint.SquareStep (label centered)
open Xinghan.Joint.Completion (tones)
open Xinghan.Joint.Directed (path)
open Xinghan.Joint.CommonEdge (compatible cutSide)
open Xinghan.Joint.FaceSwitch (inner off fee over possible change)
open Xinghan.Joint.RouteCost (accepts trip atLeast)
variable {p₁ : V → Int}
open Xinghan.Joint.FaceSwitch (avoids)
open Xinghan.Joint.GrowRegion (bypass)
open Xinghan.Joint.FaceSwitch (adjust)
variable {P₁ : V → V → Int}
open Xinghan.Joint.RimLock
variable {weight : Int → Int}
open Xinghan.Joint.SignCount
open Xinghan.Joint.OddFlow (current live)
open Xinghan.Joint.Heights (sameFaces)
variable {R : V → V → Prop} {p₂ : V → Int}

def atStart (G : Graph V) (Y : Seat → V) (fs : List (Face V)) (W P : V → V → Int) :=
  narrow G fs P ∧ (∀ i, W (Y i) (Y (Shadow.next i)) = P (Y i) (Y (Shadow.next i))) ∧
  sameFaces fs W P

theorem repeat_at (h : atStart G Y fs W P) (t : adjust Y fs W U x y) :
    adjust Y fs P U x y := by
  refine ⟨fun i => (h.2.1 i).symm.trans (t.1 i),fun f i => ?_⟩
  rw [t.2 _ i]
  have l := h.2.2 _ i
  rw [l]

theorem two (m : sheet G v Y fs) (c : narrow (cut G v) fs W)
    (d : narrow (cut G v) fs U) (e : inner fs x y) (t : adjust Y fs W U x y)
    (r : route (off (cut G v) x y) Y x y D) :
    total D (fee U) = total D (fee W) - 2 := by
  obtain ⟨p,k⟩ := FaceSwitch.lift m c d t
  obtain ⟨i,j⟩ := ShortDetour.reverse m c d e t
  have b := FaceSwitch.present m.shortest.1.1 e
  have l : x ≠ y := fun h => (cut G v).irr _ (h ▸ b)
  have g := k _ _ b
  rw [change,FaceSwitch.hit_one l] at g
  have f : p y - p x = 2 := by omega
  have h : ∀ a b, off (cut G v) x y a b → U a b - W a b = p b - p a := by
    intro a b o
    rw [k _ _ o.1,change,FaceSwitch.off_zero o.2]
    omega
  rw [change_sum r h (ShortDetour.price m d t e k).2,f]

theorem unchanged (m : sheet G v Y fs) (c : narrow (cut G v) fs W)
    (e : inner fs x y) (f : possible (cut G v) Y fs W x y)
    (h : atStart (cut G v) Y fs W P) (r : route (off (cut G v) x y) Y x y D) :
    P x y = 1 ∧ total D (fee P) = total D (fee W) := by
  obtain ⟨U,d,t⟩ := f
  have g := repeat_at h t
  have i := two m c d e t r
  have j := two m h.1 d e g r
  exact ⟨(ShortDetour.reverse m h.1 d e g).1,by omega⟩

theorem exact_two (m : sheet G v Y fs) (c : narrow (cut G v) fs W)
    (e : inner fs x y) (f : possible (cut G v) Y fs W x y) :
    ∃ D, route (off (cut G v) x y) Y x y D ∧ total D (fee W) = 2 := by
  obtain ⟨z,n⟩ := side_hit e.1
  obtain ⟨w,l⟩ := side_hit e.2
  obtain ⟨U,d,t⟩ := f
  have q := ShortDetour.reverse m c d e t
  obtain ⟨k,r,a⟩ := ShortDetour.around m c n (SwitchCharge.on_two m c d t n l).1
  obtain ⟨D,h,j⟩ := list_of r
  have b := FaceSwitch.necessary m c e ⟨_,d,t⟩ k r
  unfold over at b
  exact ⟨D,h,by omega⟩

end Xinghan.Joint.TracePrice
