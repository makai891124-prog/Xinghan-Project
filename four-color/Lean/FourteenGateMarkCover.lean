import FourteenHalfGateResult

/-! 每一层每份实现都有初始原像。把初始的半组选择移到该层的一条交界读数。 -/

namespace Xinghan.Joint.GateMark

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

open Xinghan.Shadow (Ink)
open Xinghan.Ten (outer integer_lift)
open Xinghan.Flux (Surface)
open EqualEvents (decode)
open PhaseMass (mass move)
open RimPhase (track)
open SharedTruth (date)
variable {F H : Time → V → Color}

open ReturnGate (atLayer)
open Xinghan.Fixed (cube_nodup)
variable {k : Nat}

open ReturnMass (tally go tone)
open ReturnGate (first second)

open CrossGate (left right star)

open HalfGate (orbit reflectL)
open ReturnGate (forward)
variable {f' g' : V → Color} {T : ReturnGate.Film V}

def label (G : Graph V) (l : List V) (Y Z : Seat → V) (ρ : Seat → Bool)
    (i : Time) (f : V → Color) (k : Nat) (g : V → Color) :=
  ∃ p q, sample G l Y Z ρ i p q ∧ first f (pair p q) ∧ first (orbit G l Y i p q k) g

def present (G : Graph V) (l : List V) (Y Z : Seat → V) (ρ : Seat → Bool)
    (i : Time) (g : V → Color) :=
  ∃ p q, sample G l Y Z ρ i p q ∧ pair p q = g

theorem onto (n : Supports (cut G v) l) (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (i : Time) (k : Nat)
    (u : present (cut G v) l Y Z ρ (atLayer i k) g) :
    ∃ p q, sample (cut G v) l Y Z ρ i p q ∧ orbit (cut G v) l Y i p q k = g := by
  obtain ⟨r,t,c,rfl⟩ := u
  let B := fun r' t' => pair r' t' = pair r t
  have e := ReturnMass.pullback n w d a ρ i k B
  have y : 0 < tally (cut G v) l Y Z ρ (atLayer i k) B :=
    CrossGate.lower c (B := B) rfl
  rw [← e] at y
  obtain ⟨p,m,q,j,o,z⟩ := (PulseMass.occurs _ _ _ _ _ _).mp y
  exact ⟨p,q,⟨m,j,o⟩,z⟩

theorem read (n : Supports (cut G v) l) (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (s : Surface (cut G v).edge Y fs)
    (h : 2 * tally (cut G v) l Y Z ρ i (left f) = mass (cut G v) l Y Z ρ)
    (b : sample (cut G v) l Y Z ρ i p q) (z : k ≤ 10)
    (e : first (orbit (cut G v) l Y i p q k) g) :
    label (cut G v) l Y Z ρ i f k g ↔ first f (pair p q) := by
  refine ⟨?_,fun u => ⟨p,q,b,u,e⟩⟩
  rintro ⟨r,t,c,j,y⟩
  exact HalfGate.forbid n w d a s h c b z
    (fun x => ⟨(y x).1.trans (e x).1.symm,(y x).2.trans (e x).2.symm⟩) j

end Xinghan.Joint.GateMark
