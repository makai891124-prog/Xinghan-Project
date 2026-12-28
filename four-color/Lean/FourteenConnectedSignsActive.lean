import FourteenConnectedSignsPair

/-! 所有可用位置都在同一个异号连通分量内。其他分量逐个净和为零。 -/

namespace Xinghan.Joint.ConnectedSigns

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
open Xinghan.Joint.Feasibility (anchor passes)
variable {M N : V → V → Int}
open Xinghan.Joint.Detach (unbroken contained size)
variable {P₂ : V → V → Int}
open Xinghan.Joint.SignCount (exterior)
open Xinghan.Joint.Enlarge (marks dominates)

theorem active_side (m : sheet G v Y fs) (d : insideList Y fs D) (r : reads fs D T P)
    (k : normal fs (charge P)) (e : i₁ ≠ i₂) (t : pays Y fs D (charge P) i₁ i₂)
    (a : region fs A) (h : sealed D T A) (b : active Y fs D (charge P) i₃) :
    holds Y A i₁ ↔ holds Y A i₃ := by
  have l := tied m d r k e t a h
  by_cases q : i₁ = i₃
  · rw [q]
  by_cases p : i₂ = i₃
  · rwa [← p]
  by_cases j : pays Y fs D (charge P) i₁ i₃
  · exact tied m d r k q j a h
  by_cases f : pays Y fs D (charge P) i₂ i₃
  · exact l.trans (tied m d r k p f a h)
  exact False.elim (PortPairs.trans (limited t) (present t) b (present (PortPairs.symm t))
    j (fun g => f (PortPairs.symm g)) t)

theorem empty (m : sheet G v Y fs) (d : insideList Y fs D) (r : reads fs D T P)
    (k : normal fs (charge P)) (e : i₁ ≠ i₂) (t : pays Y fs D (charge P) i₁ i₂)
    (a : region fs A) (h : sealed D T A) (b : ¬holds Y A i₁) :
    mass fs (charge P) A = 0 ∧ ∀ j, active Y fs D (charge P) j → ¬ holds Y A j := by
  obtain ⟨W,u,l,s⟩ := PortPairs.realize m d k e t
  obtain ⟨j,p⟩ := together m d r a h u s l
  refine ⟨?_,fun _ w z => b ((active_side m d r k e t a h w).mpr z)⟩
  rw [p,PortPairs.read,PortPairs.read,ite_eq_right b,ite_eq_right (mt j.mpr b)]
  rfl

end Xinghan.Joint.ConnectedSigns
