import FourteenPulseFieldTable

/-! 只在 D 超过一半时落下记号。稀疏性和邻点互斥总成立。失效只能是同一条边两端同一窗口里都没有记号。 -/

namespace Xinghan.Joint.PulseField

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

def heavy (A : Time → V → Color → Int) (N : Int) (x : V) : Stamp :=
  fun i => N < 2 * A i x cD

def quiet (A : Time → V → Color → Int) (N : Int) (i : Time) (x : V) :=
  2 * A i x cB ≤ N ∧ 2 * A i x cC ≤ N ∧ 2 * A i x cD ≤ N

def splitAt (A : Time → V → Color → Int) (N : Int) (i : Time) (x : V) :=
  ∀ c, 2 * A i x c ≤ N

theorem gap (a : table G Y N A) (i : Time) (x : V) :
    ¬ recent (heavy A N x) i ↔ quiet A N (i+2) x := by
  unfold recent heavy quiet
  rw [delayed a, nextTwo a]
  omega

theorem sparse (a : table G Y N A) (x : V) : Sparse (heavy A N x) := by
  intro i e
  unfold heavy at e ⊢
  rw [delayed a] at e
  rw [nextTwo a]
  exact ⟨fun k => (show cC ≠ cB by decide) (unique a e (Int.le_of_lt k)),
    fun k => (show cC ≠ cD by decide) (unique a e (Int.le_of_lt k))⟩

theorem disjoint (a : table G Y N A) (e : G.edge x y) (i : Time) :
    heavy A N x i → ¬heavy A N y i := by
  unfold heavy
  have k := a.separate i x y e cD
  omega

theorem rim (a : table G Y N A) (j : Seat) : heavy A N (Y j) = outer j := by
  funext i
  apply propext
  unfold heavy
  rw [a.boundary]
  have k := a.pos
  split <;> rename_i m <;> simp [m] <;> omega

theorem pair (a : table G Y N A) (e : G.edge x y)
    (h : ∀ i, ¬(quiet A N i x ∧ quiet A N i y)) :
    Pair (heavy A N x) (heavy A N y) := by
  refine ⟨disjoint a e,fun i => ?_⟩
  refine Classical.byContradiction fun k => h (i+2) ?_
  exact ⟨(gap a i x).mp fun r => k (.inl r),(gap a i y).mp fun r => k (.inr r)⟩

end Xinghan.Joint.PulseField
