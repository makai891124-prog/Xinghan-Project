import FourteenLeastMarkCost

/-! 不许遗漏任何一份替代实现。每条允许边界上的半数界恰好刻画标记总数最小。 -/

namespace Xinghan.Joint.LeastMark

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

def least (Y : Seat → V) (fs : List (Face V)) (D : List (Edge V))
    (μ : V → Bool) (T : V → V → Int) :=
  ∀ M, routes fs Y D M → Prescribe.fits D M μ → size D T ≤ size D M

theorem exact (m : sheet G v Y fs) (d : insideList Y fs D)
    (a : routes fs Y D T) (t : Prescribe.fits D T μ) :
    half fs D μ T ↔ least Y fs D μ T := by
  constructor
  · intro h M r f
    obtain ⟨A,p,e⟩ := Detach.difference m d a r
    have u := same (μ:=μ) e
    have l := h A p ((compatible t).mp (u.2.mp f))
    rw [u.1,cost]
    omega
  intro h A p b
  have l := h _ (Detach.valid m d a p) ((compatible t).mpr b)
  rw [cost] at l
  omega

theorem unbroken_of (m : sheet G v Y fs) (d : insideList Y fs D)
    (a : routes fs Y D T) (t : Prescribe.fits D T μ) (h : least Y fs D μ T) :
    unbroken fs D T := by
  apply (Detach.iff_minimal m d a).mpr
  intro M r f
  exact (Detach.sizes f).2 (h M r (fun _ _ i k => t _ _ i (f _ _ i k)))

theorem reduce (m : sheet G v Y fs) (d : insideList Y fs D)
    (a : realized (cut G v) fs D T μ) :
    ∃ M, realized (cut G v) fs D M μ ∧ unbroken fs D M ∧
      half fs D μ M ∧ least Y fs D μ M := by
  obtain ⟨k,t,r⟩ := (Prescribe.exact m d).mp a
  let B (i : Int) := ∃ M, routes fs Y D M ∧ Prescribe.fits D M μ ∧ size D M = i
  have h : ∀ i, B i → 0 ≤ i := by
    rintro _ ⟨M,_,_,rfl⟩
    exact Detach.nonneg _ _
  obtain ⟨_,⟨M,j,p,u⟩,l⟩ := RouteCost.least B h
    (show B (size D T) from ⟨T,r,t,rfl⟩)
  have s : least Y fs D μ M := by
    intro N w z
    rw [u]
    exact l _ ⟨N,w,z,rfl⟩
  exact ⟨M,(Prescribe.exact m d).mpr ⟨k,p,j⟩,unbroken_of m d j p s,
    (exact m d j p).mpr s,s⟩

theorem all_choices (m : sheet G v Y fs) (d : insideList Y fs D)
    (a : realized (cut G v) fs D T μ) :
    realized (cut G v) fs D M μ ↔
      ∃ A, region fs A ∧ allowed D μ A ∧
        ∀ x y, (x,y) ∈ D → M x y % 2 = Detach.swap T A x y % 2 := by
  obtain ⟨k,t,r⟩ := (Prescribe.exact m d).mp a
  constructor
  · intro h
    obtain ⟨_,l,p⟩ := (Prescribe.exact m d).mp h
    obtain ⟨A,u,e⟩ := Detach.difference m d r p
    exact ⟨A,u,(compatible t).mp ((same e).2.mp l),e⟩
  rintro ⟨A,u,b,e⟩
  obtain ⟨P,o⟩ := (ParityMarks.exact m d).mp (Detach.valid m d r u)
  have q : reads fs D M P := ⟨o.1,fun x y i => by rw [e x y i]; exact o.2 _ _ i⟩
  exact Prescribe.produce m d q ((same e).2.mpr ((compatible t).mpr b)) k

end Xinghan.Joint.LeastMark
