import FourteenDetachResult

/-! 固定首位。能作整批反号的边界恰好只穿过同位边。计算反号增减的标记条数。 -/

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

def allowed (D : List (Edge V)) (μ : V → Bool) (A : V → V → Prop) :=
  ∀ x y, (x,y) ∈ D → ¬(A x y ↔ A y x) → μ x = μ y

noncomputable def over (D : List (Edge V)) (T : V → V → Int) (A : V → V → Prop) :=
  total D (fun x y => toll A x y * (T x y % 2))

def half (fs : List (Face V)) (D : List (Edge V)) (μ : V → Bool) (T : V → V → Int) :=
  ∀ A, region fs A → allowed D μ A → 2 * over D T A ≤ capacity D A

theorem cost (D : List (Edge V)) (T : V → V → Int) (A : V → V → Prop) :
    size D (Detach.swap T A) = size D T + capacity D A - 2 * over D T A := by
  induction D with
  | nil => rfl
  | cons e D ih =>
    obtain ⟨x,y⟩ := e
    unfold over size at *
    rw [total_cons,total_cons,cap_cons,total_cons]
    by_cases h : A x y ↔ A y x
    · rw [Detach.identical h,toll,ite_eq_left h]
      omega
    rw [Detach.switched h,toll,ite_eq_right h]
    omega

theorem compatible (t : Prescribe.fits D T μ) :
    Prescribe.fits D (Detach.swap T A) μ ↔ allowed D μ A := by
  constructor
  · intro f x y i h
    by_cases k : T x y % 2 = 1
    · exact t _ _ i k
    apply f x y i
    rw [Detach.switched h]
    omega
  intro f x y i k
  by_cases h : A x y ↔ A y x
  · rw [Detach.identical h] at k
    exact t _ _ i k
  exact f x y i h

theorem same (e : ∀ x y, (x,y) ∈ D → T x y % 2 = M x y % 2) :
    size D T = size D M ∧ (Prescribe.fits D T μ ↔ Prescribe.fits D M μ) := by
  refine ⟨total_on e,fun p x y i a => p _ _ i ((e _ _ i).trans a),
    fun p x y i a => p _ _ i ((e _ _ i).symm.trans a)⟩

end Xinghan.Joint.LeastMark
