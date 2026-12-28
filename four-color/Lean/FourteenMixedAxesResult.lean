import FourteenMixedAxesRead

/-! 空间中两批互不接触的方向可以相加，时间闭路又迫使集合之外至少同样大。 -/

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

theorem actual (p q : V → Bool) (G : Graph V) (D E : List V) :
    family (pair p q) (region G (pair p q) cA cC D) (region G (pair p q) cA cD E) p q :=
  ⟨fun _ => SeparatedFields.on_pair,fun _ => SeparatedFields.on_pair,fun _ _ _ => rfl⟩

theorem joint_width (n : Supports G l) (a : fringe G Y Z)
    (b : sample G l Y Z ρ i p q)
    (h : apart G (region G (pair p q) cA cC D) (region G (pair p q) cA cD E))
    (d : independent G l (frame Y i) (pair p q) cA cC D)
    (e : independent G l (frame Y i) (pair p q) cA cD E) :
    tally G l Y Z ρ i (family (pair p q) (region G (pair p q) cA cC D)
      (region G (pair p q) cA cD E)) = (2:Int)^(D.length + E.length) := by
  have t := BinaryWidth.exact_width n.1 (SeparatedFields.nodup h d e)
    (changes n a h d e) (faithful _ _ _ _ _ _ _ _ _) b (actual _ _ _ _ _)
  rw [List.length_append] at t
  exact t

theorem room (n : Supports (cut G v) l) (w : Wheel G v Y) (z : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (s : Surface (cut G v).edge Y fs)
    (b : sample (cut G v) l Y Z ρ i p q)
    (h : apart (cut G v) (region (cut G v) (pair p q) cA cC D)
      (region (cut G v) (pair p q) cA cD E))
    (d : independent (cut G v) l (frame Y i) (pair p q) cA cC D)
    (e : independent (cut G v) l (frame Y i) (pair p q) cA cD E) :
    (2:Int)^(D.length + E.length + 1) ≤ mass (cut G v) l Y Z ρ := by
  have o (j) : ¬region (cut G v) (pair p q) cA cC D (frame Z i j) :=
    fun g => (SeparatedFields.free b a (by decide) (fun r₀ => (ColorPatch.ports r₀).1) d g).2 j rfl
  have m := CrossGate.complete n w z a s (SeparatedFields.rectangle h Y Z ρ l i (pair p q) o)
  rw [joint_width n a b h d e] at m
  rw [Int.pow_succ,Int.mul_comm]
  exact m

end Xinghan.Joint.MixedAxes
