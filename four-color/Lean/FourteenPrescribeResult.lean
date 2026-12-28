import FourteenPrescribeProduce

/-! 精确实现给定非零位置的充要条件。约束只谈首位、标记的支撑和内点奇偶。 -/

namespace Xinghan.Joint.Prescribe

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
open Xinghan.Joint.BinaryRows (works)
variable {L : (V → V → Int) → Int} {T : V → V → Int}
open Xinghan.Joint.Forms (probe vanishes constantOn dot)
open Xinghan.Joint.FaceParity (countAt thin mixed)
open Xinghan.Joint.ChangeField (routes)
open Xinghan.Joint.OddFlow (payment)
open Xinghan.Joint.ParityMarks (reads)
variable {ν : V → Bool}

theorem live_mod (m : sheet G v Y fs) (d : insideList Y fs D)
    (i : (x,y) ∈ D) (g : V → Color) :
    OddFlow.current fs g x y % 2 = 1 ↔ OddFlow.current fs g x y ≠ 0 := by
  obtain ⟨⟨z,n⟩,⟨w,f⟩⟩ := OddFlow.sidesOf d i
  rw [OddFlow.value m n f]
  unfold one
  split
  · split <;> split <;> omega
  omega

theorem required (m : sheet G v Y fs) (d : insideList Y fs D)
    (p : realized (cut G v) fs D T μ) : thin fs μ ∧ fits D T μ ∧ routes fs Y D T := by
  obtain ⟨g,a,rfl,j⟩ := p
  obtain ⟨r,t⟩ := ChangeField.realize m d a
  refine ⟨FaceParity.not_flat a m.shortest.1.1,
    fun x y i h => t _ _ i ((j _ _ i).mpr h),?_⟩
  intro h k
  rw [r h k]
  apply ParityMarks.total_mod
  intro x y i
  have l := (live_mod m d i g).trans (j x y i)
  have b : OddFlow.current fs g x y % 2 = T x y % 2 := by omega
  unfold payment
  rw [Int.mul_emod,Int.mul_emod (T x y),b]

theorem exact (m : sheet G v Y fs) (d : insideList Y fs D) :
    realized (cut G v) fs D T μ ↔ thin fs μ ∧ fits D T μ ∧ routes fs Y D T := by
  refine ⟨required m d,?_⟩
  rintro ⟨a,t,k⟩
  obtain ⟨_,r⟩ := (ParityMarks.exact m d).mp k
  exact produce m d r t a

end Xinghan.Joint.Prescribe
