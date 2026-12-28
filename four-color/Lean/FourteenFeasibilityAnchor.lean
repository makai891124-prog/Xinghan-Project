import FourteenGapResult

/-! 给定一个首位场，若目标面场在第一条输入上为正，就能同时放正两条输入。 -/

namespace Xinghan.Joint.Feasibility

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
open Xinghan.Joint.Prescribe (fits realized)
open Xinghan.Joint.FaceParity (diff)
open Xinghan.Joint.SquareStep (pairOnly)
open Xinghan.Joint.Slots (choice includes completion lone compatibleWith)
variable {R : V → V → Int} {θ : Int}
open Xinghan.Joint.TopCut (front checks saturates paid)
open Xinghan.Joint.Prescribe (polarity)
open Xinghan.Joint.Gap (charge balanced)

def anchor (Y : Seat → V) (i : Seat) (P : V → V → Int) :=
  P (Y i) (Y (Shadow.next i)) % 2 = 0

theorem chosen (m : sheet G v Y fs) (d : insideList Y fs D)
    (a : reads fs D T P) (k : anchor Y i₁ P) (l : lone Y i₁ μ)
    (r : Prescribe.fits D T μ) (u : thin fs μ) :
    feeds Y i₁ (Prescribe.field Y D P μ) := by
  let W := Prescribe.field Y D P μ
  have t : pairOnly Y i₁ W := by
    intro j
    rw [← SquareStep.pattern i₁ l j]
    exact not_congr (Prescribe.zero m d a r (m.wheel.edge j))
  have z : (Y i₁,Y (Shadow.next i₁)) ∈ border Y := by cases i₁ <;> simp [border,Shadow.next]
  have p : W (Y i₁) (Y (Shadow.next i₁)) = 1 := by
    have h := (SquareStep.pattern i₁ l i₁).mpr (Or.inl rfl)
    unfold anchor at k
    unfold W Prescribe.field
    rw [on_rim m d z,Prescribe.put,ite_eq_right h,polarity,ite_eq_left k]
  have c := Prescribe.legal m d a r u
  rcases SquareStep.same_sign t (fun i => c.bound _ _ (m.wheel.edge i)) (SquareStep.odd_total m c)
    with b|b
  · exact b
  have j := b i₁
  simp [p,SquareStep.port] at j

theorem enough (m : sheet G v Y fs) (d : insideList Y fs D)
    (a : reads fs D T P) (k : anchor Y i₁ P)
    (c : completion (cut G v) Y fs D T i₁) : balanced Y fs D (inlet Y i₁) P := by
  obtain ⟨μ,l,t,r⟩ := (Slots.raw m d).mp c
  apply (Gap.ports m d a.1 _).mpr
  refine ⟨_,Prescribe.legal m d a r t,chosen m d a k l r t,?_⟩
  rintro ⟨x,y,z⟩ h
  exact Prescribe.net m d a r t (.inl h)

end Xinghan.Joint.Feasibility
