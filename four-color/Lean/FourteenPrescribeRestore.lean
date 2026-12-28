import FourteenPrescribePut

/-! 逐点对齐首位，连孤立点也对齐。沿每条实际边的平移量相同，因而三值表逐边不动。 -/

namespace Xinghan.Joint.Prescribe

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

def correct (μ : V → Bool) (p : V → Int) (x : V) :=
  if parity (p x) = μ x then 0 else (1 : Int)

theorem first_bit (μ : V → Bool) (p : V → Int) (x : V) :
    parity (p x + correct μ p x) = μ x := by
  unfold correct
  split
  · next h => simpa using h
  next h =>
    cases u : μ x <;> simp [parity,u] at h ⊢ <;> omega

theorem equal_correction (h : parity (p x) = parity (p y) ↔ μ x = μ y) :
    correct μ p x = correct μ p y := by
  have u := Bool.eq_false_or_eq_true (parity (p x))
  have v := Bool.eq_false_or_eq_true (parity (p y))
  have r := Bool.eq_false_or_eq_true (μ x)
  have s := Bool.eq_false_or_eq_true (μ y)
  unfold correct
  grind only

theorem restore (m : sheet G v Y fs) (a : narrow (cut G v) fs W)
    (t : ∀ x y, (cut G v).edge x y → (W x y = 0 ↔ μ x = μ y)) :
    ∃ g, Proper (cut G v).edge g ∧ first g = μ ∧
      ∀ x y, (cut G v).edge x y → W x y = centered (label ∘ g) x y := by
  obtain ⟨p,h,z⟩ := SquareStep.decode m a
  let q (x : V) := p x + correct μ p x
  let g := SquareStep.read ∘ q
  have r (x : V) : (label (g x) - q x) % 4 = 0 :=
    SquareStep.same_read.mp (SquareStep.inverse (g x))
  have e : ∀ x y, (cut G v).edge x y → W x y = centered (label ∘ g) x y := by
    intro x y i
    have s := t x y i
    rw [z _ _ i,SquareStep.recovered h i] at s
    have l := equal_correction (p:=p) (μ:=μ) (x:=x) (y:=y) s
    have k := r x
    have j := r y
    unfold q at k j
    rw [z _ _ i]
    simp only [Function.comp_apply,centered]
    omega
  refine ⟨g,?_,funext (first_bit μ p),e⟩
  intro x y i f
  have u := a.bound x y i
  rw [e _ _ i] at u
  simp [small,centered,f] at u

end Xinghan.Joint.Prescribe
