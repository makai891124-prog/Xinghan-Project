import FourteenTopCutBest

/-! 面表有限，故存在超额最大的区域。总请求为零时，补集同时达到反方向的最大值。 -/

namespace Xinghan.Joint.TopCut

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

theorem nonnegative (D : List (Edge V)) (A : V → V → Prop) : 0 ≤ capacity D A := by
  induction D with
  | nil => exact Int.le_refl _
  | cons e D ih =>
    obtain ⟨x,y⟩ := e
    rw [cap_cons,toll]
    split <;> omega

theorem charges (k : ∀ f ∈ fs, double (Q f)) (A : V → V → Prop) :
    mass fs Q A ≤ 2 * (fs.length : Int) := by
  induction fs with
  | nil => simp [mass]
  | cons f fs ih =>
    have l := ih (fun _ i => k _ (List.mem_cons_of_mem _ i))
    have q := k f List.mem_cons_self
    rw [mass_cons,hit,List.length_cons,Int.natCast_add,Int.natCast_one]
    unfold double at q
    split <;> omega

theorem incoming (p : ∀ x y, (x,y) ∈ D → small (P x y)) (A : V → V → Prop) :
    -(D.length : Int) ≤ total D (readOn A P) := by
  induction D with
  | nil => simp [total]
  | cons e D ih =>
    obtain ⟨x,y⟩ := e
    have l := ih (fun _ _ i => p _ _ (List.mem_cons_of_mem _ i))
    have u := (p _ _ List.mem_cons_self).1
    rw [total_cons,readOn,hit,List.length_cons,Int.natCast_add,Int.natCast_one]
    split <;> omega

theorem exists_best (D : List (Edge V)) (p : ∀ x y, (x,y) ∈ border Y → small (P x y))
    (k : ∀ f ∈ fs, double (Q f)) : ∃ A, best Y fs D P Q 1 A := by
  let n : Int := 2 * fs.length + (border Y).length
  let val (A : V → V → Prop) := n - score Y fs D P Q 1 A
  let J (i : Int) := ∃ A, region fs A ∧ i = val A
  have h : ∀ i, J i → 0 ≤ i := by
    rintro _ ⟨A,_,rfl⟩
    have a := charges k A
    have b := incoming p A
    have c := nonnegative D A
    unfold val n score request
    omega
  obtain ⟨_,⟨A,r,rfl⟩,u⟩ := RouteCost.least J h
    (show J (val allSides) from ⟨_,all_region _,rfl⟩)
  refine ⟨A,r,fun B i => ?_⟩
  have j := u _ ⟨B,i,rfl⟩
  unfold val at j
  omega

theorem flip_score (s : request Y fs P Q allSides = 0) (a : region fs A)
    (D : List (Edge V)) (θ : Int) :
    score Y fs D P Q θ (other A) = score Y fs D P Q (-θ) A := by
  have h : toll (other A) = toll A := by
    funext x y
    unfold toll other
    grind only
  unfold score capacity
  rw [h,(additivity s).rev _ a]
  grind only

theorem exchange (s : request Y fs P Q allSides = 0) (h : best Y fs D P Q 1 A) :
    best Y fs D P Q (-1) (other A) := by
  refine ⟨(family fs).flip _ h.1,fun B p => ?_⟩
  rw [flip_score s h.1,Int.neg_neg,← flip_score s p]
  exact h.2 _ ((family fs).flip _ p)

end Xinghan.Joint.TopCut
