import FourteenTopCutAdd

/-! 若区域已经达到最大超额，任何在外紧邻区域的面必取相反号。正反两侧共用一次论证。 -/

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

noncomputable def score (Y : Seat → V) (fs : List (Face V)) (D : List (Edge V))
    (P : V → V → Int) (Q : Face V → Int) (θ : Int) (A : V → V → Prop) :=
  θ * request Y fs P Q A - capacity D A

def best (Y : Seat → V) (fs : List (Face V)) (D : List (Edge V)) (P : V → V → Int)
    (Q : Face V → Int) (θ : Int) (A : V → V → Prop) :=
  region fs A ∧ ∀ B, region fs B → score Y fs D P Q θ B ≤ score Y fs D P Q θ A

theorem scale (D : List (Edge V)) (A : V → V → Prop) (θ : Int) (P : V → V → Int) :
    total D (readOn A (fun x y => θ * P x y)) = θ * total D (readOn A P) := by
  induction D with
  | nil => simp [total]
  | cons e D ih =>
    obtain ⟨x,y⟩ := e
    rw [total_cons,total_cons,ih,readOn,readOn]
    grind only

theorem price (m : sheet G v Y fs) (d : insideList Y fs D) (r : region fs A)
    (c : paid (cut G v) Y (fun x y => θ * P x y) W) (t : saturates D A W)
    (Q : Face V → Int) : score Y fs D P Q θ A = θ * mass fs Q A - mass fs (row W) A := by
  rw [score,← money m d r c t]
  unfold request
  rw [scale]
  grind only

theorem forbid (m : sheet G v Y fs) (d : insideList Y fs D)
    (p : ∀ x y, (x,y) ∈ border Y → small (P x y)) (q : θ = 1 ∨ θ = -1)
    (s : best Y fs D P Q θ A) (i : f ∈ fs)
    (h : outside A f) (l : touches D A f) : θ * Q f ≤ 1 := by
  let B := join A (FaceCuts.singleton f)
  have a : region fs B := (family fs).cup _ _ s.1 (one_region m i)
  have u : ∀ x y, (x,y) ∈ border Y → small (θ * P x y) := by
    intro x y t
    have k := p x y t
    unfold small at *
    rcases q with e|e <;> rw [e] <;> omega
  obtain ⟨W,c,b,r⟩ := realizes (A:=A) (B:=B) m d u (fun _ _ t => Or.inl t)
  have k := one c (edge_neg m d c b h l)
  have v₁ := s.2 _ a
  rw [price m d a c r,price m d s.1 c b] at v₁
  unfold B at v₁
  rw [extra m i h,extra m i h,Int.mul_add] at v₁
  omega

end Xinghan.Joint.TopCut
