import FourteenFeasibilityResult

/-! 任意两份满足内点奇偶的标记，恰好相差一批面的边界。反号操作同时作用于整条边界。 -/

namespace Xinghan.Joint.Detach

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

noncomputable def swap (T : V → V → Int) (A : V → V → Prop) (x y : V) :=
  T x y + hit A x y - hit A y x

def contained (D : List (Edge V)) (M T : V → V → Int) :=
  ∀ x y, (x,y) ∈ D → M x y % 2 = 1 → T x y % 2 = 1

def unbroken (fs : List (Face V)) (D : List (Edge V)) (T : V → V → Int) :=
  ∀ A, region fs A → (∀ x y, (x,y) ∈ D → T x y % 2 = 0 → (A x y ↔ A y x)) →
    SingleFrame.crosses D A

theorem rotate_sign (r : reads fs D T P) (a : region fs A) :
    reads fs D (swap T A) (fun x y => P x y + hit A x y) := by
  constructor
  · intro x y z n
    simp only [r.1 _ _ _ n,same_hit a n]
  intro x y i
  have l := r.2 _ _ i
  unfold swap
  dsimp only
  omega

theorem valid (m : sheet G v Y fs) (d : insideList Y fs D) (h : routes fs Y D T)
    (a : region fs A) : routes fs Y D (swap T A) := by
  obtain ⟨_,t⟩ := (ParityMarks.exact m d).mp h
  exact ParityMarks.recovers d (rotate_sign t a)

theorem identical (h : A x y ↔ A y x) : swap T A x y = T x y := by
  simp [swap,hit,h]

theorem switched (h : ¬(A x y ↔ A y x)) : swap T A x y % 2 = 1 - T x y % 2 := by
  unfold swap hit
  split <;> split <;> first | omega | grind only

theorem difference (m : sheet G v Y fs) (d : insideList Y fs D)
    (r : routes fs Y D T) (u : routes fs Y D M) :
    ∃ A, region fs A ∧ ∀ x y, (x,y) ∈ D → M x y % 2 = swap T A x y % 2 := by
  obtain ⟨P,p,q⟩ := (ParityMarks.exact m d).mp r
  obtain ⟨U,c,e⟩ := (ParityMarks.exact m d).mp u
  let B (x y : V) := P x y % 2 ≠ U x y % 2
  have t (x y : V) : hit B x y = (P x y - U x y) % 2 := by
    unfold hit B
    split <;> omega
  refine ⟨B,?_,?_⟩
  · intro x y z n
    unfold B
    rw [p _ _ _ n,c _ _ _ n]
  intro x y i
  have h := q _ _ i
  have j := e _ _ i
  rw [swap,t,t]
  omega

end Xinghan.Joint.Detach
