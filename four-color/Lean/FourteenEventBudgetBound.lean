import FourteenEventBudgetPay

/-! 非零净时差至少需要十五条事件边。每一次越过原图实边再多占一条，离开一个原顶点后还得回来。 -/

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

def stays (x : V) (es : List (Edge (Event V))) :=
  ∀ e ∈ es, e.1.point = x ∧ e.2.point = x

theorem none (k : Travel (link G A N) u₁ w₁ es) (e : lineSum crossing es = 0) :
    w₁.point = u₁.point ∧ stays u₁.point es := by
  induction k with
  | here => exact ⟨rfl,by simp [stays]⟩
  | @next u w y s h _ ih =>
    have a := nn s
    rw [line_cons,crossing] at e
    split at e <;> rename_i m
    · obtain ⟨i,j⟩ := ih (by omega)
      refine ⟨i.trans m.symm,?_⟩
      rw [m]
      intro t f
      rcases List.mem_cons.mp f with rfl|b
      · exact ⟨m,rfl⟩
      exact j t b
    omega

theorem single (k : Travel (link G A N) u₁ w₁ es) (e : lineSum crossing es = 1) :
    w₁.point ≠ u₁.point := by
  induction k with
  | here => simp [lineSum] at e
  | @next u w y s h p ih =>
    rw [line_cons,crossing] at e
    split at e <;> rename_i m
    · rw [m]
      exact ih (by omega)
    have g := (none p (by omega)).1
    rw [g]
    exact Ne.symm m

theorem bound (k : Travel (link G A N) u₁ u₁ es)
    (h : lineSum lag es = 10 * α) :
    15 * α + lineSum crossing es ≤ (es.length : Int) ∧
    -15 * α + lineSum crossing es ≤ (es.length : Int) := by
  have a := sum k
  omega

theorem minimum (k : Travel (link G A N) u₁ u₁ es)
    (h : lineSum lag es = 10 * α) (z : α ≠ 0) :
    15 ≤ es.length ∧ (stays u₁.point es ∨ 17 ≤ es.length) := by
  have a := bound k h
  have b := nn es
  refine ⟨by omega,?_⟩
  by_cases m : lineSum crossing es = 0
  · exact .inl (none k m).2
  have p : lineSum crossing es ≠ 1 := fun f => single k f rfl
  exact .inr (by omega)

theorem sharp (k : Travel (link G A N) u₁ u₁ es)
    (h : lineSum lag es = 10 * α) (z : α ≠ 0) (e : es.length = 15) :
    stays u₁.point es ∧ (α = 1 ∨ α = -1) := by
  have m := (minimum k h z).2
  have b := bound k h
  have f := nn es
  exact ⟨m.resolve_right (by omega),by omega⟩

end Xinghan.Joint.EventBudget
