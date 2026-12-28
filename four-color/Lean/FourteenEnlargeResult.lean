import FourteenEnlargeNormalize

/-! 减少标记，圈边配对只会增加。对整族先选定一份新面场，此后不再随圈边位置改动。 -/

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

def dominates (Y : Seat → V) (fs : List (Face V)) (D : List (Edge V))
    (P P₂ : V → V → Int) :=
  ∀ i j, i ≠ j → pays Y fs D (charge P) i j → pays Y fs D (charge P₂) i j

theorem payment (Y : Seat → V) (i j : Seat) : positive Y (bill Y i j) := by
  intro x y _
  unfold bill coin
  split <;> split <;> omega

theorem accept (m : sheet G v Y fs) (d : insideList Y fs D) (a : narrow (cut G v) fs W)
    (s : ∀ x y, (x,y) ∈ border Y → W x y = bill Y i₁ i₂ x y)
    (h : ∀ f ∈ fs, row W f = Q f) :
    normal fs Q ∧ pays Y fs D Q i₁ i₂ := by
  obtain ⟨⟨r,k⟩,u⟩ := (PortPairs.exact m.wheel).mpr (FaceCuts.lower m d a s)
  have l (A : V → V → Prop) : mass fs Q A = mass fs (row W) A := by
    unfold mass
    apply congrArg List.sum
    apply List.map_congr_left
    intro f j
    rw [h _ j]
  refine ⟨⟨fun _ i => (h _ i) ▸ r _ i,(l _).trans k⟩,fun A b => ?_⟩
  unfold need
  rw [l]
  exact u A b

theorem transfer (m : sheet G v Y fs) (d : insideList Y fs D)
    (r : reads fs D T P) (t : reads fs D M P₂) (l : contained D M T)
    (k : normal fs (charge P)) (k₂ : normal fs (charge P₂)) :
    dominates Y fs D P P₂ := by
  intro i j e u
  obtain ⟨W,a,s,h⟩ := PortPairs.realize m d k e u
  obtain ⟨U,b,q,g,_⟩ := preserve m d r t l k k₂ (payment _ _ _) a h s
  exact (accept m d b g q).2

theorem enlarge (m : sheet G v Y fs) (d : insideList Y fs D) (r : reads fs D T P)
    (k : normal fs (charge P)) (a : pays Y fs D (charge P) .r .t) :
    ∃ M P₂, contained D M T ∧ unbroken fs D M ∧ reads fs D M P₂ ∧ normal fs (charge P₂) ∧
      dominates Y fs D P P₂ ∧
      ∀ i, active Y fs D (charge P) i → active Y fs D (charge P₂) i := by
  obtain ⟨M,h,l,c⟩ := Detach.trim m d (ParityMarks.recovers d r)
  obtain ⟨W,u,s,g⟩ := PortPairs.realize m d k (by simp) a
  obtain ⟨P₂,t,k₂⟩ := align m d r l h k (payment Y .r .t) ⟨W,u,g,s⟩
  have b := transfer m d r t l k k₂
  refine ⟨M,P₂,l,c,t,k₂,b,fun i e => ?_⟩
  obtain ⟨j,v₁,o⟩ := (PortReach.partner a i).mp e
  exact (PortReach.partner (b _ _ (by simp) a) i).mpr ⟨j,v₁,b _ _ v₁ o⟩

end Xinghan.Joint.Enlarge
