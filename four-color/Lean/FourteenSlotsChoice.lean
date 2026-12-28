import FourteenOrbitResult

/-! 暂不放任何点颜色。每张三角面必须挑一条零边，内边两侧共用同一个选择。 -/

namespace Xinghan.Joint.Slots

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

structure choice (G : Graph V) (fs : List (Face V)) (W : V → V → Int) : Prop where
  binary : ∀ x y, G.edge x y → W x y = 0 ∨ W x y = 1
  symmetric : ∀ x y, G.edge x y → W x y = W y x
  two : ∀ x y z, CyclicFace fs x y z → row W (x,y,z) = 2

def includes (D : List (Edge V)) (T W : V → V → Int) :=
  ∀ x y, (x,y) ∈ D → T x y % 2 = 1 → W x y = 0

def lone (Y : Seat → V) (i : Seat) (μ : V → Bool) := ∀ j, μ (Y j) = true ↔ j = i

theorem encode (a : thin fs μ) (G : Graph V) : choice G fs (diff μ) := by
  refine ⟨fun x y _ => ?_,fun x y _ => ?_,fun _ _ _ n => FaceParity.mixed_count (a _ _ _ n)⟩
  · unfold FaceParity.diff; split <;> simp
  unfold FaceParity.diff
  grind only

theorem border_bits (a : lone Y i₁ μ) : pairOnly Y i₁ (diff μ) := by
  intro j
  rw [← SquareStep.pattern i₁ a j]
  simp [FaceParity.diff]

theorem lift (m : sheet G v Y fs) (a : choice (cut G v) fs W) :
    ∃ μ : V → Bool, ∀ x y, (cut G v).edge x y → (W x y = 0 ↔ μ x = μ y) := by
  have r : skew (cut G v) 2 W := by
    intro x y i
    rw [a.symmetric _ _ i]
    omega
  have q : flat fs 2 W := by
    intro x y z n
    rw [← row_at,a.two _ _ _ n]
    omega
  obtain ⟨p,u⟩ := StripFlow.integral m _ _ r q
  refine ⟨fun i => parity (p i),fun x y i => ?_⟩
  have n := u _ _ i
  have t := a.binary _ _ i
  rw [Int.dvd_iff_emod_eq_zero] at n
  simp only [parity,decide_eq_decide]
  omega

theorem normalize (m : sheet G v Y fs) (a : choice (cut G v) fs W) (r : pairOnly Y i₁ W) :
    ∃ μ, lone Y i₁ μ ∧ ∀ x y, (cut G v).edge x y → (W x y = 0 ↔ μ x = μ y) := by
  obtain ⟨ν,h⟩ := lift m a
  have e := SquareStep.separate (μ:=ν) (i₁:=i₁) (Y:=Y)
    (fun j => (not_congr (h _ _ (m.wheel.edge j))).symm.trans (r j))
  refine ⟨fun x => decide (ν x = ν (Y i₁)),fun j => ?_,fun x y i => ?_⟩
  · simpa using e j
  rw [h _ _ i]
  simp only [decide_eq_decide]
  have u := Bool.eq_false_or_eq_true (ν x)
  have v := Bool.eq_false_or_eq_true (ν y)
  have w := Bool.eq_false_or_eq_true (ν (Y i₁))
  grind only

end Xinghan.Joint.Slots
