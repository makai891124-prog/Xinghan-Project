import FourteenTimeTraceResult

/-! 给 D、B、C 高度零、一、二。跨层时高度变化抵掉时差，余下的高度差只能由同点换色提供。跨原图实边的次数另计。 -/

namespace Xinghan.Joint.EventBudget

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

open TenSlices (frame signs grid interior)
open IndependentFields (member)
open PulseField (peaks)

variable {R₀ : X → X → Prop} {W₀ : X → X → Int}
  {H₁ : Time → V → Color → Prop} {g : Time → V → Color}
  {i₃ : Time}

open EqualEvents (Event spot tie link clash carry changeBit forked)
variable {u₁ w₁ z₁ : Event V} {ψ : Event V → Int} {es : List (Edge (Event V))}

variable {K : (V → Bool) → (V → Bool) → Prop} {η : Seat → Bool}

open SharedTruth (date happens sample spread Chain nextDay)
variable {T : Chain V} {n₀ m₀ : Nat}

open TimeTrace (lag)
variable {s₁ : List (Edge (Event V))} {α : Int}

def level (u : Event V) : Int :=
  if u.tone = cD then 0 else if u.tone = cC then 2 else 1

noncomputable def crossing (u w : Event V) : Int := if u.point = w.point then 0 else 1

theorem range (u : Event V) : 0 ≤ level u ∧ level u ≤ 2 := by
  unfold level
  split
  · decide
  split <;> decide

theorem grade (e : carry u₁ w₁) : level w₁ - level u₁ = 1 := by
  rcases e.2.2 with ⟨u,v⟩|⟨u,v⟩ <;> unfold level <;> rw [u,v] <;> decide

theorem pay (e : link G A N u₁ w₁) :
    -2 + 2 * crossing u₁ w₁ ≤ 3 * lag u₁ w₁ + level w₁ - level u₁ ∧
    3 * lag u₁ w₁ + level w₁ - level u₁ ≤ 2 - 2 * crossing u₁ w₁ := by
  rcases e.2.2 with m|m|m
  · rw [(TimeTrace.same m).1]
    rcases m.2 with ⟨g,_⟩|⟨_,g⟩
    · rw [crossing,ite_eq_left g]
      have u := range u₁
      have w := range w₁
      omega
    have p : level u₁ = level w₁ := by unfold level; rw [g]
    unfold crossing
    split <;> omega
  · rw [(TimeTrace.minus m).1,crossing,ite_eq_left m.2.1]
    have h := grade m
    omega
  rw [(TimeTrace.plus m).1,crossing,ite_eq_left m.2.1.symm]
  have h := grade m
  omega

theorem sum (k : Travel (link G A N) u₁ w₁ es) :
    -2 * (es.length : Int) + 2 * lineSum crossing es ≤
      3 * lineSum lag es + level w₁ - level u₁ ∧
    3 * lineSum lag es + level w₁ - level u₁ ≤
      2 * es.length - 2 * lineSum crossing es := by
  induction k with
  | here i => simp [lineSum]
  | @next u w y s h _ ih =>
    rw [line_cons,line_cons,List.length_cons]
    have g := pay h
    omega

theorem nn (es : List (Edge (Event V))) : 0 ≤ lineSum crossing es := by
  induction es with
  | nil => exact Int.le_refl _
  | cons e l ih =>
    obtain ⟨u,w⟩ := e
    rw [line_cons,crossing]
    split <;> omega

end Xinghan.Joint.EventBudget
