import FourteenSharedTruthLinks

/-! 从同一份起点沿展开时间轴产生真实报告。每次基于相邻两份报告更新，日期向后走，实际步数始终向前增加。 -/

namespace Xinghan.Joint.SharedTruth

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

def date (n : Nat) : Time := ⟨(9*n)%10, Nat.mod_lt _ (by decide)⟩

theorem nextDay (n : Nat) : date n = date (n+1) + 1 := by
  apply Fin.ext
  rw [Fin.val_add]
  change (9*n)%10 = ((9*(n+1))%10 + 1)%10
  omega

abbrev Chain (V : Type) := Nat → (V → Bool) × (V → Bool)

noncomputable def trail (G : Graph V) (l : List V) (Y : Seat → V) (p q : V → Bool) :
    Chain V
  | 0 => (p,q)
  | n+1 =>
    let t := trail G l Y p q n
    (t.2,PhaseMass.move G l (frame Y (date n)) t.2 t.1)

structure spread (G : Graph V) (l : List V) (Y Z : Seat → V) (ρ : Seat → Bool)
    (T : Chain V) : Prop where
  valid : ∀ n, sample G l Y Z ρ (date n) (T n).1 (T n).2
  same : ∀ n, (T (n+1)).1 = (T n).2
  progress : ∀ n, track (T n).1 (T n).2 (T (n+1)).2

theorem run (n : Supports (cut G v) l) (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (h : sample (cut G v) l Y Z ρ 0 p q) :
    spread (cut G v) l Y Z ρ (trail (cut G v) l Y p q) := by
  let T := trail (cut G v) l Y p q
  have g (i : Nat) (r : sample (cut G v) l Y Z ρ (date i) (T i).1 (T i).2) :
      sample (cut G v) l Y Z ρ (date (i+1)) (T (i+1)).1 (T (i+1)).2 ∧
      track (T i).1 (T i).2 (T (i+1)).2 := by
    rw [nextDay i] at r
    have k := step n w d a r
    dsimp only at k
    rw [← nextDay] at k
    exact k
  have j (i) : sample (cut G v) l Y Z ρ (date i) (T i).1 (T i).2 := by
    induction i with
    | zero => exact h
    | succ i ih => exact (g i ih).1
  exact ⟨j,fun _ => rfl,fun i => (g i (j i)).2⟩

theorem exists_run (n : Supports (cut G v) l) (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (ρ : Seat → Bool) (m : 0 < mass (cut G v) l Y Z ρ) :
    ∃ T, spread (cut G v) l Y Z ρ T := by
  obtain ⟨p,q,h⟩ := full n w d a ρ m 0
  exact ⟨_,run n w d a h⟩

end Xinghan.Joint.SharedTruth
