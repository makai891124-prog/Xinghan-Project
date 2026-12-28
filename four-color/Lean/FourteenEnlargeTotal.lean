import FourteenEnlargeMove

/-! 在所有圈边非负的旧实现上，新表圈边逐项处于原值与其相反数之间。总和为二时逐项一致。 -/

namespace Xinghan.Joint.Enlarge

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

theorem rim_edge (m : sheet G v Y fs) (e : (x,y) ∈ border Y) : (cut G v).edge x y := by
  obtain ⟨D,d⟩ := m.shortest.1.2
  obtain ⟨z,n⟩ := side_hit (d.mem_iff.mpr (List.mem_append_left _ (List.mem_append_left _ e)))
  exact (tri_edges m.shortest.1.1 n).1

theorem bounds (m : sheet G v Y fs)
    (u : narrow (cut G v) fs U) (b : ∀ x y, (x,y) ∈ border Y → 0 ≤ W x y)
    (l : ∀ x y, (cut G v).edge x y → (U x y = 0 ↔ W x y = 0))
    (i : (x,y) ∈ border Y) : -W x y ≤ U x y ∧ U x y ≤ W x y := by
  have j := rim_edge m i
  have k := u.bound _ _ j
  have e := b _ _ i
  have n := l _ _ j
  unfold small at k
  omega

theorem interval (p : ∀ x y, (x,y) ∈ E → -W x y ≤ U x y ∧ U x y ≤ W x y) :
    -total E W ≤ total E U ∧ total E U ≤ total E W ∧
    (total E U = total E W → ∀ x y, (x,y) ∈ E → U x y = W x y) := by
  induction E with
  | nil => exact ⟨Int.le_refl _,Int.le_refl _,by simp⟩
  | cons e E ih =>
    obtain ⟨x,y⟩ := e
    obtain ⟨u,v₁,h⟩ := ih (fun _ _ i => p _ _ (List.mem_cons_of_mem _ i))
    have k := p _ _ List.mem_cons_self
    rw [total_cons,total_cons]
    refine ⟨by omega,by omega,fun l a b i => ?_⟩
    rcases List.mem_cons.mp i with r|r
    · cases r; omega
    exact h (by omega) _ _ r

theorem boundary (m : sheet G v Y fs) (a : narrow (cut G v) fs W)
    (s : ∀ f ∈ fs, row W f = charge P f) :
    mass fs (charge P) allSides = total (border Y) W := by
  obtain ⟨D,d⟩ := m.shortest.1.2
  have e : mass fs (charge P) allSides = mass fs (row W) allSides := by
    unfold mass
    apply congrArg List.sum
    apply List.map_congr_left
    intro f j
    rw [s _ j]
  rw [e,sum_faces (all_region _) W (List.Subset.refl _),← exterior m a d]
  apply total_on
  intro x y _
  simp [readOn,all_hit]

theorem negative (P : V → V → Int) (fs : List (Face V)) :
    mass fs (charge (fun x y => P x y + 1)) allSides = -mass fs (charge P) allSides := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rw [mass_cons,mass_cons,ih,all_hit]
    simp only [charge,polarity]
    split <;> split <;> omega

end Xinghan.Joint.Enlarge
