import FourteenSeparatedFieldsZone

/-! 按顶点拼接两份实现。每条跨区实边都可由原有某一份着色同时核对两个端点。 -/

namespace Xinghan.Joint.SeparatedFields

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

noncomputable def blend (P : V → Prop) (f g : V → Color) (x : V) :=
  if P x then f x else g x

theorem proper (h : apart G P Q) (b : zone f₀ f P Q β γ) (c : zone f₀ g P Q β γ)
    (t : Kempe.Proper G.edge f) (u : Kempe.Proper G.edge g) :
    Kempe.Proper G.edge (blend P f g) := by
  intro x y e
  by_cases j : P x <;> by_cases k : P y
  · simpa only [blend,ite_eq_left j,ite_eq_left k] using t e
  · have w : ¬Q y := fun v => h.far _ _ j v (.inl e)
    rw [blend,ite_eq_left j,blend,ite_eq_right k,c.2.2 y k w,← b.2.2 y k w]
    exact t e
  · have w : ¬Q x := fun v => h.far _ _ k v (.inr e)
    rw [blend,ite_eq_right j,blend,ite_eq_left k,c.2.2 x j w,← b.2.2 x j w]
    exact t e
  simpa only [blend,ite_eq_right j,ite_eq_right k] using u e

theorem join (b : zone f₀ f P Q cC cD) (c : zone f₀ g P Q cC cD) :
    second (blend P f g) f ∧ first (blend P f g) g := by
  constructor
  · intro x
    unfold blend
    by_cases k : P x
    · rw [ite_eq_left k]
      exact ⟨Iff.rfl,Iff.rfl⟩
    rw [ite_eq_right k]
    by_cases v : Q x
    · rcases b.2.1 x v with e|e <;> rcases c.2.1 x v with j|j <;>
        simp [e,j,cA,cB,cC,cD]
    rw [b.2.2 _ k v,c.2.2 _ k v]
    exact ⟨Iff.rfl,Iff.rfl⟩
  intro x
  unfold blend
  by_cases k : P x
  · rw [ite_eq_left k]
    rcases b.1 x k with e|e <;> rcases c.1 x k with j|j <;> simp [e,j,cA,cB,cC,cD]
  rw [ite_eq_right k]
  exact ⟨Iff.rfl,Iff.rfl⟩

def family (f : V → Color) (P Q : V → Prop) (p q : V → Bool) :=
  zone f (pair p q) P Q cC cD

theorem rectangle (h : apart G P Q) (Y Z : Seat → V) (ρ : Seat → Bool)
    (l : List V) (i : Time) (f : V → Color) (o : ∀ j, ¬P (frame Z i j)) :
    CrossGate.joinable G l Y Z ρ i (family f P Q) (family f P Q) := by
  intro p q r t b c u v
  let g := blend P (pair p q) (pair r t)
  have k : Kempe.Proper G.edge g :=
    proper h u v (DiamondRead.proper b.2.2.1.ok) (DiamondRead.proper c.2.2.1.ok)
  have j (x) (o : x ∉ l) : pair r t x = pair p q x :=
    Prod.ext ((member.mp c.1 x o).trans (member.mp b.1 x o).symm)
      ((member.mp c.2.1 x o).trans (member.mp b.2.1 x o).symm)
  refine ⟨_,_,ColorPatch.restore c k ?_ ?_ ?_,join u v⟩
  · intro x m
    simp [g,blend,j x m]
  · intro j₀
    have w := GateExact.edge b c (Shadow.atSeat (TenSlices.index i) j₀)
    change pair p q (frame Y i j₀) = pair r t (frame Y i j₀) at w
    simp [g,blend,w]
  intro j₀
  exact ite_eq_right (o j₀)

end Xinghan.Joint.SeparatedFields
