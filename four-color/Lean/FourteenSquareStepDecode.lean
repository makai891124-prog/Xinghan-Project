import FourteenSquareStepEncode

/-! 一张面只要净和为正二或负二，就能把三值边读数积分为一份真正的着色。 -/

namespace Xinghan.Joint.SquareStep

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

theorem decode (m : sheet G v Y fs) (a : narrow (cut G v) fs W) :
    ∃ p : V → Int, Proper (cut G v).edge (read ∘ p) ∧
      ∀ x y, (cut G v).edge x y → W x y = centered p x y := by
  have b : skew (cut G v) 4 (fun x y => W x y + 2) := by
    intro x y e
    have l := a.rev _ _ e
    simp only [Int.dvd_iff_emod_eq_zero]
    omega
  have c : flat fs 4 (fun x y => W x y + 2) := by
    intro x y z t
    have h := a.sum x y z t
    unfold double at h
    simp only [Int.dvd_iff_emod_eq_zero]
    omega
  obtain ⟨p,t⟩ := StripFlow.integral m _ _ b c
  have u : ∀ x y, (cut G v).edge x y → W x y = centered p x y := by
    intro x y e
    have f := t _ _ e
    simp only [Int.dvd_iff_emod_eq_zero] at f
    have j := a.bound _ _ e
    unfold small at j
    unfold centered
    omega
  refine ⟨p,?_,u⟩
  intro x y e r
  have f := u _ _ e
  have w := a.bound _ _ e
  have z := same_read.mp r
  unfold small at w
  unfold centered at f
  omega

theorem constructed (a : Proper G.edge g) (e : G.edge x y) :
    centered (label ∘ g) x y = 0 ↔ first g x = first g y := by
  have u := separated a e
  have t : parity ((label ∘ g) x) = first g x := congrArg Prod.fst (inverse (g x))
  have f : parity ((label ∘ g) y) = first g y := congrArg Prod.fst (inverse (g y))
  rw [← t,← f]
  simp only [centered,parity,decide_eq_decide]
  omega

theorem recovered (a : Proper G.edge (read ∘ p)) (e : G.edge x y) :
    centered p x y = 0 ↔ first (read ∘ p) x = first (read ∘ p) y := by
  have u : read (p x) ≠ read (p y) := a _ _ e
  simp only [ne_eq,same_read] at u
  change centered p x y = 0 ↔ parity (p x) = parity (p y)
  simp only [centered,parity,decide_eq_decide]
  omega

theorem pattern (i : Seat) (a : ∀ j, μ (Y j) = true ↔ j = i) (j : Seat) :
    μ (Y j) ≠ μ (Y (Shadow.next j)) ↔ j = i ∨ Shadow.next j = i := by
  have u := a j
  have t := a (Shadow.next j)
  have b : Shadow.next j ≠ j := by cases j <;> simp [Shadow.next]
  have l := Bool.eq_false_or_eq_true (μ (Y j))
  have p := Bool.eq_false_or_eq_true (μ (Y (Shadow.next j)))
  grind only

end Xinghan.Joint.SquareStep
