import FourteenNearSplitResult

/-! 排除三色分歧以后，所有失去严格多数的层都由长度三的窗口覆盖。一份 D 半数会连续给出 D、B、C 三层半数。 -/

namespace Xinghan.Joint.HalfWindow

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

open Xinghan.Fixed (Wheel pos)
open Xinghan.Shadow (atSeat next)
open Xinghan.Ten (Time Stamp outer recent Sparse Pair Triangle winding integer_lift)
open Xinghan.Flux (surface_iff)
open SquareTurn (compatible)
open Chambers (tri)
open TwinField (patch)
open TwinNumbers (beyond)
open OuterKernel (trace)
open RimPhase (state fringe phase roll tick track rooted)
open PhaseSteps (code wheel onward five_tick)
open SignedSum (acc mark change exchange marked)
open PhaseMass (mass)
open Xinghan.Fixed (switchCube cube_nodup)
variable {p q r t : V → Bool} {Z : Seat → V} {ρ τ : Seat → Bool}
  {i₁ i₂ : Seat} {i₀ j₀ : Time} {c₁ c₂ : Color} {N : Int}
  {A : Time → V → Color → Int} {f : Face V}

open PulseField (cA cB cC cD table quiet splitAt)
variable {B C : (V → Bool) → (V → Bool) → Prop} {X : Type} {s₀ : List X}
  {F H₀ : X → Int} {R : (V → Bool) → (V → Bool) → Int}

open PulseMass (count cell live)
open Xinghan.Fixed (turn)
open Xinghan.Shadow (back redo undo)

open PulseField (heavy)
open EqualEvents (forked)
open SoloClock (ab cd alternating)
open Xinghan.Ten (dial dial_one)
variable {i₃ i₄ j₁ j₂ : Time} {F P Q : Time → Int} {c₃ : Color}

open NearSplit (regular skips hits other)
open TenSlices (grid)

def half (A : Time → V → Color → Int) (N : Int) (y : V) (i : Time) (c : Color) :=
  2 * A i y c = N

theorem split (a : table G Y N A) (h : half A N y i₀ c₁) : splitAt A N i₀ y :=
  PulseLoop.halfSplit (u₁ := EqualEvents.spot i₀ y c₁) a h

theorem witness (e : regular A N y) (h : splitAt A N i₀ y) :
    half A N y i₀ cB ∨ half A N y i₀ cC ∨ half A N y i₀ cD := by
  obtain ⟨u,w,t,g,f⟩ := Classical.byContradiction fun k => e i₀ ⟨h,k⟩
  rcases PulseField.colors u with rfl|rfl|rfl|rfl
  · rcases PulseField.colors w with rfl|rfl|rfl|rfl
    · exact False.elim (t rfl)
    · exact .inl f
    · exact .inr (.inl f)
    exact .inr (.inr f)
  · exact .inl g
  · exact .inr (.inl g)
  exact .inr (.inr g)

theorem following (a : table G Y N A) (h : half A N y i₀ cD) :
    splitAt A N i₀ y ∧ splitAt A N (i₀+1) y ∧ splitAt A N (i₀+2) y := by
  unfold half at h
  exact ⟨split (c₁ := cD) a h,
    split (c₁ := cB) a (by unfold half; rw [← a.start]; exact h),
    split (c₁ := cC) a (by unfold half; rw [← PulseField.delayed a]; exact h)⟩

theorem covered (a : table G Y N A) (e : regular A N y) (h : splitAt A N i₀ y) :
    ∃ j, half A N y j cD ∧ (i₀ = j ∨ i₀ = j+1 ∨ i₀ = j+2) := by
  rcases witness e h with g|g|g
  · obtain ⟨j,rfl⟩ := SoloClock.prev i₀
    unfold half at g
    rw [← a.start] at g
    exact ⟨j,g,.inr (.inl rfl)⟩
  · obtain ⟨j,rfl⟩ := SoloClock.prev i₀
    obtain ⟨k,rfl⟩ := SoloClock.prev j
    unfold half at g
    rw [Ten.two_ticks,← PulseField.delayed a] at g
    exact ⟨k,g,.inr (.inr (Ten.two_ticks k))⟩
  exact ⟨i₀,g,.inl rfl⟩

theorem next (a : table G Y N A) (e : regular A N y) (i : Time)
    (h : splitAt A N (i+1) y) : splitAt A N i y ∨ splitAt A N (i+2) y := by
  rcases witness e h with g|g|g
  · unfold half at g
    rw [← a.start] at g
    exact .inl (split (c₁ := cD) a g)
  · unfold half at g
    rw [← a.second] at g
    exact .inl (split (c₁ := cB) a g)
  have k := (following a g).2.1
  rw [Ten.two_ticks] at k
  exact .inr k

end Xinghan.Joint.HalfWindow
