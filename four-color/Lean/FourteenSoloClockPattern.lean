import FourteenSoloClockFive

/-! 单点负闭路强制两种精确的颜色分布逐层交替。推导允许其他位置有三色分歧。 -/

namespace Xinghan.Joint.SoloClock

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

open EventBudget (flux crossing stays)
variable {i₄ : Time}

open Xinghan.Ten (dial dial_one)
open PulseLoop (windingCycle)

def ab (A : Time → V → Color → Int) (N : Int) (x : V) (i : Time) :=
  2 * A i x cA = N ∧ 2 * A i x cB = N ∧ A i x cC = 0 ∧ A i x cD = 0

def cd (A : Time → V → Color → Int) (N : Int) (x : V) (i : Time) :=
  A i x cA = 0 ∧ A i x cB = 0 ∧ 2 * A i x cC = N ∧ 2 * A i x cD = N

def alternating (A : Time → V → Color → Int) (N : Int) (x : V) :=
  ∀ i, (ab A N x i ∧ cd A N x (i+1)) ∨ (cd A N x i ∧ ab A N x (i+1))

theorem prev (i : Time) : ∃ j : Time, i = j+1 := by
  refine ⟨i+9,?_⟩
  apply Fin.ext
  simp only [Fin.val_add]
  change i.val = ((i.val+9)%10+1)%10
  omega

theorem onlyCD (a : table G Y N A) (r : ∀ i, gate A N x i + gate A N x (i+1) = 1)
    (k : gate A N x i₀ = 0) : cd A N x i₀ := by
  obtain ⟨i,e⟩ := prev i₀
  have g := r i
  rw [← e] at g
  have j := r i₀
  have c := (binary A N x i).mp (by omega)
  have d := (binary A N x (i₀+1)).mp (by omega)
  rw [a.second,← e] at c
  rw [← a.start] at d
  have u := a.nn i₀ x cA
  have v := a.nn i₀ x cB
  have m := a.sum i₀ x
  exact ⟨by omega,by omega,c,d⟩

theorem onlyAB (a : table G Y N A) (r : ∀ i, gate A N x i + gate A N x (i+1) = 1)
    (k : gate A N x i₀ = 1) : ab A N x i₀ := by
  obtain ⟨i,e⟩ := prev i₀
  have g := r i
  rw [← e] at g
  have j := r i₀
  have b := (binary A N x i₀).mp k
  have c := (onlyCD (i₀ := i) a r (by omega)).2.1
  have d := (onlyCD (i₀ := i₀+1) a r (by omega)).2.1
  rw [a.second,← e] at c
  rw [← a.start] at d
  have m := a.sum i₀ x
  exact ⟨by omega,b,c,d⟩

theorem pattern (a : table G Y N A) (r : ∀ i, gate A N x i + gate A N x (i+1) = 1) :
    alternating A N x := by
  intro i
  have h := r i
  rcases bit A N x i with b|b
  · exact .inr ⟨onlyCD a r b,onlyAB a r (by omega)⟩
  exact .inl ⟨onlyAB a r b,onlyCD a r (by omega)⟩

end Xinghan.Joint.SoloClock
