import FourteenMixedAxesResult

/-! 先固定一份实现，再沿两种投影各走一次。检查两条边能否补成四边形。 -/

namespace Xinghan.Joint.GateContact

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

open GateExact (detail)
open GateForest (turn)
open LastPort (loose)
variable {D E W : List V} {φ : V → (V → Bool) → (V → Bool) → Prop}

open FreeAxes (independent covers basis flag)
open FieldWidth (left_exact right_exact left_min right_min)
variable {m j₁ k₁ : Nat}

open Xinghan.Kempe (Adj)
variable {P Q : V → Prop} {f₀ f₁ f₂ : V → Color}

open SeparatedFields (apart zone region family exchange covers_root)

variable {g' h : V → Color}

def diff (f g : V → Color) (x : V) := f x ≠ g x

def fills (G : Graph V) (g h : V → Color) :=
  ∃ u, Kempe.Proper G.edge u ∧ second u g ∧ first u h

theorem meet (j : first f g) (k : second f h) (a : diff f g x) (b : diff f h x) :
    f x = cA ∧ g x = cC ∧ h x = cD := by
  have o := GateExact.detailL j x
  have e := GateExact.detailR k x
  have t := o.2 a
  have r := e.2 b
  have u := o.1.mp t
  have v := e.1.mp r
  have s : cC ≠ cD := by decide
  unfold Two at t r u v
  unfold diff at a b
  grind only

theorem disjoint (j : first f g) (k : second f h) (a : fills G g h) :
    ∀ x, diff f g x → ¬diff f h x := by
  obtain ⟨u,_,y,z⟩ := a
  intro x e b
  obtain ⟨_,r,t⟩ := meet j k e b
  have p := (y x).2.mpr r
  have q := (z x).2.mpr t
  exact (by decide : cC ≠ cD) (p.symm.trans q)

theorem stored (j : first f g) (k : second f h) (s : second f₀ g) (t : first f₀ h) :
    (¬diff f h x → f₀ x = g x) ∧ (¬diff f g x → f₀ x = h x) := by
  constructor
  · intro a
    have v : f x = h x := Classical.byContradiction a
    have r := t x
    rw [← v] at r
    exact CrossGate.identify
      ⟨r.1.trans (j x).1,r.2.trans (j x).2⟩ (s x).2
  intro a
  have v : f x = g x := Classical.byContradiction a
  have r := s x
  rw [← v] at r
  exact CrossGate.identify (t x) (r.2.trans (k x).2)

theorem crossing (o₀ : Kempe.Proper G.edge f) (j : first f g) (k : second f h) (c : Kempe.Proper G.edge g)
    (d : Kempe.Proper G.edge h) (a : diff f g x) (b : diff f h y)
    (a' : ¬diff f h x) (b' : ¬diff f g y)
    (m : Adj G.edge x y) : f x = cC ∧ f y = cD ∧ g x = cA ∧ h y = cA := by
  have o := GateExact.detailL j x
  have e := GateExact.detailR k y
  have t := o.2 a
  have r := e.2 b
  have u := o.1.mp t
  have v := e.1.mp r
  have e₁ : f x ≠ f y := m.elim (fun v => o₀ v) (fun v => (o₀ v).symm)
  have s : h x ≠ h y := m.elim (fun v => d v) (fun v => (d v).symm)
  have p : g x ≠ g y := m.elim (fun v => c v) (fun v => (c v).symm)
  have A : f x = h x := Classical.byContradiction a'
  have B : f y = g y := Classical.byContradiction b'
  unfold Two at t r u v
  unfold diff at a b
  grind only

end Xinghan.Joint.GateContact
