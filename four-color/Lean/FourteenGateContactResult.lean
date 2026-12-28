import FourteenGateContactTouch

/-! 补作第四份的充要条件只看两批改动在原图上是否共点、是否接边。 -/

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

theorem needed (o : Kempe.Proper G.edge f) (j : first f g) (k : second f h)
    (c : Kempe.Proper G.edge g) (d : Kempe.Proper G.edge h)
    (a : fills G g h) : apart G (diff f g) (diff f h) := by
  have y := disjoint j k a
  refine ⟨y,?_⟩
  intro x v b u e
  obtain ⟨z,m,s,t⟩ := a
  obtain ⟨_,_,r,w⟩ := crossing o j k c d b u (y x b) (fun h => y v h u) e
  have l := (stored j k s t).1 (y x b)
  have p := (stored j k s t).2 (fun h => y v h u)
  have q : z x ≠ z v := e.elim (fun v => m v) (fun v => (m v).symm)
  exact q (l.trans (r.trans (w.symm.trans p.symm)))

theorem zones (j : first f g) (k : second f h) (z : apart G (diff f g) (diff f h)) :
    zone f g (diff f g) (diff f h) cC cD ∧ zone f h (diff f g) (diff f h) cC cD := by
  have a := GateExact.detailL j
  have b := GateExact.detailR k
  refine ⟨⟨fun x e => (a x).1.mp ((a x).2 e),?_,?_⟩,
    ⟨?_,fun x e => (b x).1.mp ((b x).2 e),?_⟩⟩
  · intro x e
    have t : f x = g x := Classical.byContradiction fun v => z.disjoint _ v e
    unfold Two
    rw [← t]
    exact (b x).2 e
  · intro x e _
    exact (Classical.byContradiction e : f x = g x).symm
  · intro x e
    have t : f x = h x := Classical.byContradiction (z.disjoint _ e)
    unfold Two
    rw [← t]
    exact (a x).2 e
  intro x _ e
  exact (Classical.byContradiction e : f x = h x).symm

theorem iff_fill (o : Kempe.Proper G.edge f) (j : first f g) (k : second f h)
    (c : Kempe.Proper G.edge g) (d : Kempe.Proper G.edge h) :
    fills G g h ↔ apart G (diff f g) (diff f h) := by
  refine ⟨needed o j k c d,?_⟩
  intro a
  obtain ⟨u,v⟩ := zones j k a
  exact ⟨_,SeparatedFields.proper a u v c d,SeparatedFields.join u v⟩

theorem third (a : fringe G Y Z) (b : sample G l Y Z ρ i p q)
    (c : sample G l Y Z ρ i r t) (j : Seat) :
    pair p q (frame Z i j) = pair r t (frame Z i j) := by
  have v := TenSlices.fringeAt a i
  have y := PhaseSteps.read v b.2.2.1 j
  rw [b.2.2.2,← c.2.2.2] at y
  exact y.trans (PhaseSteps.read v c.2.2.1 j).symm

theorem iff_sample {p₀ q₀ : V → Bool} (a : fringe G Y Z)
    (b : sample G l Y Z ρ i p₀ q₀)
    (c : sample G l Y Z ρ i p q) (d : sample G l Y Z ρ i r t)
    (j : first (pair p₀ q₀) (pair p q)) (k : second (pair p₀ q₀) (pair r t)) :
    (∃ u w, sample G l Y Z ρ i u w ∧ second (pair u w) (pair p q) ∧
      first (pair u w) (pair r t)) ↔
      apart G (diff (pair p₀ q₀) (pair p q)) (diff (pair p₀ q₀) (pair r t)) := by
  constructor
  · rintro ⟨u,v,z,s,t⟩
    exact needed (DiamondRead.proper b.2.2.1.ok) j k (DiamondRead.proper c.2.2.1.ok)
      (DiamondRead.proper d.2.2.1.ok) ⟨_,DiamondRead.proper z.2.2.1.ok,s,t⟩
  intro z
  obtain ⟨u,v⟩ := zones j k z
  exact SeparatedFields.rectangle z Y Z ρ l i _ (fun j₀ h => h (third a b c j₀))
    _ _ _ _ c d u v

end Xinghan.Joint.GateContact
