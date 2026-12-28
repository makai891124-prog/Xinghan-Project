import FourteenFormsResult

/-! 在五圈取零的平坦探针模二必是某个内点集的割。先把任意整数探针还原到这一位。 -/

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

theorem bit (n : Int) : one (parity n) = n % 2 := by
  simp [parity,one]
  split <;> omega

theorem cut_probe (m : sheet G v Y fs) (r : probe Y W) (s : works fs W) :
    ∃ h : V → Bool, (∀ i, h (Y i) = false) ∧
      ∀ x y, (cut G v).edge x y → W x y % 2 = (one (h x) - one (h y)) % 2 := by
  have a : skew (cut G v) 2 W := by
    intro x y _
    rw [r.1 x y]
    omega
  obtain ⟨p,u⟩ := StripFlow.integral m _ _ a (BinaryRows.flat_of s)
  have k (i : Seat) : p (Y i) % 2 = p (Y (Shadow.next i)) % 2 := by
    have n := u _ _ (m.wheel.edge i)
    have j : (Y i,Y (Shadow.next i)) ∈ border Y := by cases i <;> simp [border,Shadow.next]
    rw [r.2 _ _ j,Int.dvd_iff_emod_eq_zero] at n
    omega
  refine ⟨fun x => parity (p x - p (Y .p)),?_,?_⟩
  · intro i
    have t := Heights.on_steps (H₁:=fun x => p x % 2) k i
    simp [parity]
    omega
  intro x y i
  have l := u x y i
  rw [Int.dvd_iff_emod_eq_zero] at l
  simp only [bit]
  omega

theorem count (d : insideList Y fs D) (r : ∀ i, h (Y i) = false) :
    countAt fs h = total D (fun x y => one (h x) + one (h y)) := by
  have k : total (border Y) (fun x _ => one (h x)) = 0 := by simp [border,total,one,r]
  rw [countAt,Surgery.perm_total d,total_append,total_append,k,Int.zero_add,Area.reversed,← total_add]

end Xinghan.Joint.ParityMarks
