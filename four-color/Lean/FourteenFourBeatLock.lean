import FourteenFourBeatPeriod

/-! 在交替点上保持其中一位就保持另一位。在真实着色中若试图翻转所在分量，必有一条同号路碰到外圈或该坐标唯一未被定死的第三点。 -/

namespace Xinghan.Joint.FourBeat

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

open SoloClock (ab cd alternating)

open AgreeSwitch (flipAt)

theorem locked (a : alternating (grid G l Y Z ρ) N x)
    (u : sample G l Y Z ρ i₀ p q) (b : sample G l Y Z ρ i₀ r t) :
    p x = r x ↔ q x = t x := by
  rcases a i₀ with ⟨i,_⟩|⟨i,_⟩
  · rw [same i u,same i b]
  rw [SquareTurn.off (different i u),SquareTurn.off (different i b)]
  simp

def fixedAt (G : Graph V) (l : List V) (Y Z : Seat → V) (ρ : Seat → Bool)
    (i : Time) (x : V) :=
  ∀ p q r t, sample G l Y Z ρ i p q → sample G l Y Z ρ i r t → (p x = r x ↔ q x = t x)

theorem secondPin (n : Supports G l) (b : sample G l Y Z ρ i₀ p q)
    (j : x ∈ l) (f : fringe G Y Z) (z : fixedAt G l Y Z ρ i₀ x) :
    (∃ k, patch G q (q x) x (frame Y i₀ k)) ∨
      patch G q (q x) x (frame Z i₀ .t) := by
  let L := patch G q (q x) x
  let r := flipAt L p
  have a := TenSlices.fringeAt f i₀
  refine Classical.byContradiction fun e => ?_
  have d (k) : ¬ L (frame Y i₀ k) := fun t => e (.inl ⟨k,t⟩)
  have g : ¬ L (frame Z i₀ .t) := fun t => e (.inr t)
  have y : state G (frame Y i₀) r q := by
    have y : trace (frame Y i₀) r = trace (frame Y i₀) p := by
      funext k
      simp [trace,r,flipAt,d]
    exact ⟨y.trans b.2.2.1.left,b.2.2.1.right,
      LongChain.reverse (LongChain.change (LongChain.reverse b.2.2.1.ok) _ _)⟩
  have c : phase (frame Z i₀) r q = phase (frame Z i₀) p q := by
    obtain ⟨u,v,_,w,_⟩ := RimPhase.boundary a b.2.2.1
    obtain ⟨u',v',_,w',_⟩ := RimPhase.boundary a y
    have e₀ : r (frame Z i₀ .p) = p (frame Z i₀ .p) := by simpa using u'.symm.trans u
    have e₁ : r (frame Z i₀ .q) = p (frame Z i₀ .q) := by simpa using v'.symm.trans v
    have e₃ := w'.symm.trans w
    have e₄ : r (frame Z i₀ .t) = p (frame Z i₀ .t) := by simp [r,flipAt,g]
    funext k
    cases k <;> simp [phase,e₀,e₁,e₃,e₄]
  have t : sample G l Y Z ρ i₀ r q := ⟨TwinField.preserve n j b.1,b.2.1,y,c.trans b.2.2.2⟩
  have g' := (z _ _ _ _ b t).mpr rfl
  have m : L x := .start rfl
  simp [r,flipAt,m] at g'

end Xinghan.Joint.FourBeat
