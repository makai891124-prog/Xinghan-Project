import FourteenEqualEventsResult

/-! 两件互斥事件若计数相加正好用尽全部实现，就在每一份实现中恰好发生一件。保留真实实现的支撑条件。 -/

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

theorem misses (G : Graph V) (Y Z : Seat → V) (ρ : Seat → Bool) (l : List V)
    (e : ∀ p q, live G Y Z ρ p q → B p q → C p q → False) :
    count G l Y Z ρ B + count G l Y Z ρ C +
      count G l Y Z ρ (fun p q => ¬ B p q ∧ ¬ C p q) = mass G l Y Z ρ := by
  unfold count mass
  rw [PulseMass.plus,PulseMass.plus]
  refine change fun p _ => ?_
  rw [PulseMass.plus,PulseMass.plus]
  refine change fun q _ => ?_
  change _ = mark (live G Y Z ρ p q)
  by_cases a : live G Y Z ρ p q
  · by_cases h : B p q
    · have d : ¬ C p q := e p q a h
      simp [mark,h,d,a]
    by_cases k : C p q <;> simp [mark,h,k,a]
  simp [mark,a]

theorem one (e : ∀ p q, live G Y Z ρ p q → B p q → C p q → False)
    (k : count G l Y Z ρ B + count G l Y Z ρ C = mass G l Y Z ρ)
    (j : p ∈ switchCube l) (i : q ∈ switchCube l) (a : live G Y Z ρ p q) :
    B p q ↔ ¬ C p q := by
  refine ⟨e _ _ a,fun t => Classical.byContradiction fun m => ?_⟩
  have z := misses G Y Z ρ l e
  have b := (PulseMass.occurs G l Y Z ρ (fun u v => ¬ B u v ∧ ¬ C u v)).mpr
    ⟨p,j,q,i,a,m,t⟩
  omega

def sample (G : Graph V) (l : List V) (Y Z : Seat → V) (ρ : Seat → Bool)
    (i : Time) (p q : V → Bool) :=
  p ∈ switchCube l ∧ q ∈ switchCube l ∧ live G (frame Y i) (frame Z i) (TenSlices.signs ρ i) p q

def happens (p q : V → Bool) (u : Event V) := (p u.point,q u.point) = u.tone

theorem conflict (a : state G Y p q) (e : clash G u₁ w₁) :
    happens p q u₁ → happens p q w₁ → False := by
  intro f k
  unfold happens at f k
  rcases e.2 with ⟨g,h⟩|⟨g,h⟩
  · rw [g] at f
    exact h (f.symm.trans k)
  exact LongChain.read a.ok _ _ g (f.trans (h.trans k.symm))

end Xinghan.Joint.SharedTruth
