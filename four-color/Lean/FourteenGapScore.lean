import FourteenGapStart

/-! 朝向一致的区域都由同一张预填表同时写满。故超额等于逐面整数差之和。 -/

namespace Xinghan.Joint.Gap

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

theorem signs_at (d : insideList Y fs D) (t : constantOn fs P) (a : front fs D (charge P) A)
    (i : (x,y) ∈ D ∨ (y,x) ∈ D) (k : A x y) (l : ¬ A y x) :
    polarity (P x y) = 1 ∧ polarity (P y x) = -1 := by
  have j : ∃ f ∈ fs, (x,y) ∈ sides f := by
    apply List.mem_flatMap.mp
    apply d.mem_iff.mpr
    rcases i with u|u
    · exact List.mem_append_left _ (List.mem_append_right _ u)
    exact List.mem_append_right _ (List.mem_map_of_mem (f:=Prod.swap) u)
  have r : ∃ f ∈ fs, (y,x) ∈ sides f := by
    apply List.mem_flatMap.mp
    apply d.mem_iff.mpr
    rcases i with u|u
    · exact List.mem_append_right _ (List.mem_map_of_mem (f:=Prod.swap) u)
    exact List.mem_append_left _ (List.mem_append_right _ u)
  obtain ⟨f,p,q⟩ := j
  obtain ⟨g,u,v₁⟩ := r
  have h := (a _ p _ _ q i).1 k l
  have w := (a _ u _ _ v₁ i.symm).2 l k
  rw [signs t p q] at h
  rw [signs t u v₁] at w
  omega

theorem full (m : sheet G v Y fs) (d : insideList Y fs D)
    (t : constantOn fs P) (a : front fs D (charge P) A) (R : V → V → Int) :
    saturates D A (start Y D R P) := by
  intro x y i k l
  have h := signs_at d t a i k l
  rw [entry m d i,arrow]
  have j : P x y % 2 ≠ P y x % 2 := by unfold polarity at h; grind only
  rw [ite_eq_right j,h.1]

theorem sum (Y : Seat → V) (D : List (Edge V)) (R P : V → V → Int)
    (fs : List (Face V)) (A : V → V → Prop) :
    mass fs (residue Y D R P) A =
      mass fs (charge P) A - mass fs (row (start Y D R P)) A := by
  induction fs with
  | nil => rfl
  | cons i fs ih =>
    rw [mass_cons,mass_cons,mass_cons,ih,residue]
    grind only

theorem score (m : sheet G v Y fs) (d : insideList Y fs D)
    (p : ∀ x y, (x,y) ∈ border Y → small (R x y)) (t : constantOn fs P)
    (a : region fs A) (b : front fs D (charge P) A) :
    request Y fs R (charge P) A - capacity D A = mass fs (residue Y D R P) A := by
  rw [← TopCut.money m d a (legal m d p P) (full m d t b R),sum]
  unfold request
  omega

end Xinghan.Joint.Gap
