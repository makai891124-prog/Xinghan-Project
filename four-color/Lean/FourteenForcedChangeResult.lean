import FourteenForcedChangeSplice

/-! 若两个改动能沿某个方向拆开，拼接就给出第三份实现。在交替点处，计数下界随之升到四。 -/

namespace Xinghan.Joint.ForcedChange

open Classical
open Xinghan.Reduction
open Xinghan.Shadow (Seat)
open Xinghan.Boundary (Color)
open Xinghan.Ten (Time Face)
open Xinghan.Kempe (Walk Two Link paint paint_in paint_out flip swap_proper component_closed)
open Xinghan.Fixed (Wheel switchCube)
open PulseField (cA cB cC cD table)
open RimPhase (state fringe phase)
open TenSlices (frame grid signs)
open SharedTruth (sample)
open IndependentFields (member)
open Chambers (tri)
open SoloClock (ab cd alternating)
open JointSlots (frame3)
open DiamondRead (pair pattern restricted same3)

variable {V : Type} {G : Graph V} {x y z u w v a b c : V} {l s : List V}
  {p q r t : V → Bool} {Y Z : Seat → V} {ρ τ : Seat → Bool} {i j : Time}
  {α β γ : Color} {f g : V → Color} {N : Int} {fs : List (Face V)}

open ColorPatch (port pinned anchored rim)

open PulseMass (live count)
open SignedSum (mark acc)
variable {B C : (V → Bool) → (V → Bool) → Prop}

variable {P : V → Prop}

inductive route (G : Graph V) (f g : V → Color) (x : V) : V → Prop
  | nil : route G f g x x
  | next {y z : V} : route G f g x y → arrow G f g y z → route G f g x z

theorem closure (G : Graph V) (f g : V → Color) (x : V) : closed G f g (route G f g x) :=
  fun _ _ k t => .next k t

theorem endpoints (b : Kempe.Proper G.edge f) (c : Kempe.Proper G.edge g)
    (k : arrow G f g x y) : f x ≠ g x ∧ f y ≠ g y := by
  exact ⟨fun h => b k.1 (h.trans k.2),fun h => c k.1 (k.2.trans h)⟩

theorem witness (a : fringe G Y Z) (b : sample G l Y Z ρ i p q) (c : sample G l Y Z ρ i r t)
    (e : ¬route G (pair p q) (pair r t) u w) :
    ∃ p' q', sample G l Y Z ρ i p' q' ∧
      pair p' q' u = pair r t u ∧ pair p' q' w = pair p q w := by
  obtain ⟨v,z,k,j⟩ := splice a b c (closure G _ _ u)
  exact ⟨v,z,k,by rw [j,blend,ite_eq_left route.nil],by rw [j,blend,ite_eq_right e]⟩

theorem charge (a : fringe G Y Z) (m : alternating (grid G l Y Z ρ) N x)
    (b : sample G l Y Z ρ i p q) (c : sample G l Y Z ρ i r t)
    (d : p x ≠ r x) (h : pair p q u ≠ pair r t u) (k : pair p q w ≠ pair r t w)
    (e : ¬route G (pair p q) (pair r t) u w) : 4 ≤ N := by
  obtain ⟨v,z,j,f,g⟩ := witness a b c e
  by_cases r₁ : p x = v x
  · apply TinyFiber.four m b j r₁
    rintro ⟨rfl,rfl⟩
    exact h f
  have l : r x = v x := (SquareTurn.off d).trans (SquareTurn.off r₁).symm
  apply TinyFiber.four m c j l
  rintro ⟨rfl,rfl⟩
  exact k g.symm

theorem strong (a : fringe G Y Z) (m : alternating (grid G l Y Z ρ) 2 x)
    (b : sample G l Y Z ρ i p q) (c : sample G l Y Z ρ i r t)
    (h : pair p q u ≠ pair r t u) (k : pair p q w ≠ pair r t w) :
    route G (pair p q) (pair r t) u w := by
  have d : p x ≠ r x := by
    intro e
    obtain ⟨rfl,rfl⟩ := TinyFiber.by_center m b c e
    exact h rfl
  exact Classical.byContradiction fun e => (by have z := charge a m b c d h k e; omega)

end Xinghan.Joint.ForcedChange
