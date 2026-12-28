import FourteenGateRanksResult

/-! 同一实现中选两批分量。它们能否同时使用，取决于原图里的接触。 -/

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

structure apart (G : Graph V) (P Q : V → Prop) : Prop where
  disjoint : ∀ x, P x → ¬Q x
  far : ∀ x y, P x → Q y → ¬Adj G.edge x y

theorem exchange (h : apart G P Q) : apart G Q P :=
  ⟨fun x q p => h.disjoint x p q,
    fun x y q p u => h.far y x p q (u.elim Or.inr Or.inl)⟩

def region (G : Graph V) (f : V → Color) (α β : Color) (D : List V) (y : V) :=
  ∃ x ∈ D, Link G.edge f α β x y

theorem covers_root (h : independent G l Y f α β D) (a : x ∈ D) :
    region G f α β D x :=
  ⟨x,a,.start (h.valid x a).2.1⟩

theorem on_pair (a : region G f α β D x) : Two f α β x := by
  obtain ⟨_,_,t⟩ := a
  exact t.ends

theorem free (b : sample G l Y Z ρ i p q) (a : fringe G Y Z)
    (j : α ≠ β) (u : ∀ o, ¬port α β o)
    (r : independent G l (frame Y i) (pair p q) α β D)
    (t : region G (pair p q) α β D x) :
    (∀ o, x ≠ frame Y i o) ∧ (∀ o, x ≠ frame Z i o) := by
  obtain ⟨y,k,v⟩ := t
  have z : ¬pinned G (frame Y i) (frame Z i) (pair p q) α β y :=
    fun e => (r.valid _ k).2.2 (ColorPatch.avoid (TenSlices.fringeAt a i)
      b.2.2.1 j e u)
  constructor
  · rintro o rfl
    exact z ⟨o,.inl v⟩
  rintro o rfl
  exact z ⟨o,.inr v⟩

def zone (f g : V → Color) (P Q : V → Prop) (β γ : Color) :=
  (∀ x, P x → Two g cA β x) ∧ (∀ x, Q x → Two g cA γ x) ∧
    (∀ x, ¬P x → ¬Q x → g x = f x)

theorem reverse (h : zone f g P Q β γ) : zone f g Q P γ β :=
  ⟨h.2.1,h.1,fun x u v => h.2.2 x v u⟩

theorem inside (h : apart G (region G f cA β D) Q)
    (m : zone f g (region G f cA β D) Q β γ)
    (k : region G f cA β D x) (t : Link G.edge g cA β x y) :
    Link G.edge f cA β x y := by
  induction t with
  | start => exact .start (on_pair k)
  | @step y z _ e j ih =>
    obtain ⟨a,b,c⟩ := k
    have w : region G f cA β D y := ⟨a,b,CycleForest.join c ih⟩
    apply ih.step e
    by_cases u : region G f cA β D z
    · exact on_pair u
    have v : ¬Q z := fun q => h.far y z w q e
    unfold Two at j
    rw [m.2.2 z u v] at j
    exact j

end Xinghan.Joint.SeparatedFields
