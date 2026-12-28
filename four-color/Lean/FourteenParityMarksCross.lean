import FourteenParityMarksProbe

/-! 内点奇偶所要求的是标记的补集恰好穿过所有平坦探针偶数次。 -/

namespace Xinghan.Joint.ParityMarks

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

theorem total_mod (h : ∀ x y, (x,y) ∈ D → W x y % 2 = U x y % 2) :
    total D W % 2 = total D U % 2 := by
  induction D with
  | nil => rfl
  | cons e D ih =>
    obtain ⟨x,y⟩ := e
    have l := h x y List.mem_cons_self
    have k := ih (fun _ _ i => h _ _ (List.mem_cons_of_mem _ i))
    rw [total_cons,total_cons]
    omega

theorem plain (d : insideList Y fs D) (r : ∀ i, h (Y i) = false)
    (l : ∀ x y, (x,y) ∈ D → W x y % 2 = (one (h x) - one (h y)) % 2) :
    total D W % 2 = countAt fs h % 2 := by
  rw [count d r]
  apply total_mod
  intro x y i
  have e := l x y i
  omega

theorem weighted (l : ∀ x y, (x,y) ∈ D → W x y % 2 = (one (h x) - one (h y)) % 2)
    (T : V → V → Int) : dot D T W % 2 = total D (payment T h) % 2 := by
  apply total_mod
  intro x y i
  dsimp only [payment]
  rw [Int.mul_emod,Int.mul_emod (T x y) (one (h x) - one (h y)),l _ _ i]

theorem orthogonal (m : sheet G v Y fs) (d : insideList Y fs D) (a : routes fs Y D T) :
    vanishes Y fs (dot D (fun x y => 1 - T x y)) := by
  intro W r s
  obtain ⟨h,k,f⟩ := cut_probe m r s
  have j := a h k
  have l : ∀ x y, (x,y) ∈ D → W x y % 2 = (one (h x) - one (h y)) % 2 :=
    fun _ _ i => f _ _ (OddFlow.edgeOf m d i)
  have e := plain d k l
  have b := weighted l T
  unfold dot at *
  simp only [Int.sub_mul,Int.one_mul,total_sub]
  omega

theorem sign_bit (m : sheet G v Y fs) (d : insideList Y fs D) (a : routes fs Y D T) :
    ∃ P, constantOn fs P ∧ ∀ x y, (x,y) ∈ D →
      (P x y % 2 = P y x % 2 ↔ T x y % 2 = 1) := by
  obtain ⟨P,t,k⟩ := Forms.dual m d (orthogonal m d a)
  refine ⟨P,t,fun x y i => ?_⟩
  have l := k _ _ i
  omega

end Xinghan.Joint.ParityMarks
