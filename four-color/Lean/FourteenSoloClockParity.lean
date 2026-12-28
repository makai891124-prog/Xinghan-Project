import FourteenSoloClockGate

/-! 单点闭路总反号的奇偶，等于有向圈数乘以这个原顶点的 B 对半次数的奇偶。 -/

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

theorem step (a : table G Y N A) (e : link G A N u₁ w₁)
    (i : u₁.point = x) (j : w₁.point = x) :
    (corr A N w₁ - corr A N u₁ + measure (gate A N x) u₁ w₁ - changeBit u₁ w₁) % 2 = 0 := by
  rcases e.2.2 with k|k|k
  · have f : u₁.tone ≠ w₁.tone := by
      rcases k.2 with ⟨_,y⟩|⟨y,_⟩
      · exact y
      rw [i,j] at y
      exact False.elim (G.irr x y)
    have t := side a e.1 e.2.1 k.1 (i.trans j.symm) f
    rw [lateral k.1,(TimeTrace.same k).2]
    omega
  · rw [direct k,(TimeTrace.minus k).2,up a e.1 k,j]
    omega
  rw [inverse k,(TimeTrace.plus k).2]
  have h := up a e.2.1 k
  rw [i] at h
  omega

theorem sum (a : table G Y N A) (h : Travel (link G A N) u₁ w₁ es) (k : stays x es) :
    (corr A N w₁ - corr A N u₁ + lineSum (measure (gate A N x)) es -
      lineSum changeBit es) % 2 = 0 := by
  induction h with
  | here => simp [lineSum]
  | @next u w v t e _ ih =>
    have b := k (u,w) List.mem_cons_self
    have f := step a e b.1 b.2
    have i := ih (fun r m => k _ (List.mem_cons_of_mem _ m))
    rw [line_cons,line_cons]
    omega

theorem odd (a : table G Y N A) (h : EqualEvents.cycle G A N u₁ es)
    (e : lineSum lag es = 10 * α) (k : stays x es) :
    α % 2 = 1 ∧ dial (gate A N x) % 2 = 1 := by
  have t := sum a h.1 k
  rw [common h.1 e] at t
  have p : lineSum changeBit es % 2 ≠ 0 := fun o => h.2.2 (Int.dvd_of_emod_eq_zero o)
  have q : (α * dial (gate A N x)) % 2 = 1 := by omega
  rw [Int.mul_emod] at q
  have g := Int.emod_nonneg α (by decide : (2:Int) ≠ 0)
  have b := Int.emod_lt_of_pos α (by decide : (0:Int) < 2)
  have d : α % 2 = 1 := by
    by_cases y : α % 2 = 0
    · simp [y] at q
    omega
  simp [d] at q
  exact ⟨d,q⟩

end Xinghan.Joint.SoloClock
