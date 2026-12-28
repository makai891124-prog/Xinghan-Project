import FourteenMixedAxesChange

/-! 两区的代表位合在一起，识别所有只在这两区改动的实现。 -/

namespace Xinghan.Joint.MixedAxes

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

theorem transport (m : zone f g (region G f cA β D) Q β γ)
    (z : x ∈ D) (w : Link G.edge f cA β x y) :
    Link G.edge g cA β x y := by
  induction w with
  | start t => exact .start (m.1 _ ⟨x,z,.start t⟩)
  | step k j v ih => exact ih.step j (m.1 _ ⟨x,z,k.step j v⟩)

theorem in_region (u : zone f f₁ (region G f cA β D) Q β γ)
    (v : zone f f₂ (region G f cA β D) Q β γ)
    (b : Kempe.Proper G.edge f₁) (c : Kempe.Proper G.edge f₂)
    (z : ∀ x ∈ D, f₁ x = cA ↔ f₂ x = cA) (h : region G f cA β D y) :
    f₁ y = f₂ y := by
  obtain ⟨x,j,w⟩ := h
  have t := z x j
  have s : ∀ y, Link G.edge f cA β x y → f₁ y = f₂ y := by
    intro y r
    induction r with
    | start e =>
      have l := u.1 x ⟨x,j,.start e⟩
      have m := v.1 x ⟨x,j,.start e⟩
      unfold Two at l m
      grind only
    | @step a q k e p ih =>
      have l := u.1 _ ⟨x,j,k.step e p⟩
      have m := v.1 _ ⟨x,j,k.step e p⟩
      have g := u.1 _ ⟨x,j,k⟩
      unfold Two at l m g
      rcases e with e|e <;> have d := b e <;> have r := c e <;> grind only
  exact s _ w

theorem faithful (G : Graph V) (l : List V) (Y Z : Seat → V) (ρ : Seat → Bool)
    (i : Time) (f : V → Color) (D E : List V) :
    BinaryWidth.faithful G l Y Z ρ i (family f (region G f cA cC D) (region G f cA cD E))
      (flag cA) (D ++ E) := by
  intro p q r t b c u v z
  have k := DiamondRead.proper b.2.2.1.ok
  have k' := DiamondRead.proper c.2.2.1.ok
  have g (x) : pair p q x = pair r t x := by
    by_cases a : region G f cA cC D x
    · exact in_region u v k k' (fun y j => z y (List.mem_append.mpr (.inl j))) a
    by_cases e : region G f cA cD E x
    · exact in_region (SeparatedFields.reverse u) (SeparatedFields.reverse v)
        k k' (fun y j => z y (List.mem_append.mpr (.inr j))) e
    exact (u.2.2 x a e).trans (v.2.2 x a e).symm
  exact ⟨funext fun x => congrArg Prod.fst (g x),funext fun x => congrArg Prod.snd (g x)⟩

end Xinghan.Joint.MixedAxes
