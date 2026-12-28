import FourteenGateSumReach

/-! 先固定一端，再遍历整个另一端。所有分支的权重之和还要额外让出起始类的位置。 -/

namespace Xinghan.Joint.GateSum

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

variable {J K : (V → Bool) → (V → Bool) → Int}
  {R : (V → Bool) → (V → Bool) → (V → Bool) → (V → Bool) → Prop}

theorem left_total (n : Supports (cut G v) l) (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (s : Surface (cut G v).edge Y fs)
    (ρ : Seat → Bool) (i : Time) (f : V → Color) :
    tally (cut G v) l Y Z ρ i (left f) +
      total (cut G v) l Y Z ρ i (left f)
        (fun p q => tally (cut G v) l Y Z ρ i (right (pair p q))) ≤
      mass (cut G v) l Y Z ρ := by
  rw [from_left n.1,Int.add_comm]
  apply CrossGate.capacity n w d a s
  rintro p q r t _ _ ⟨u,v,b,k,j⟩ e
  exact ⟨u,v,b,j,CrossGate.sameL k e⟩

theorem right_total (n : Supports (cut G v) l) (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (s : Surface (cut G v).edge Y fs)
    (ρ : Seat → Bool) (i : Time) (f : V → Color) :
    tally (cut G v) l Y Z ρ i (right f) +
      total (cut G v) l Y Z ρ i (right f)
        (fun p q => tally (cut G v) l Y Z ρ i (left (pair p q))) ≤
      mass (cut G v) l Y Z ρ := by
  rw [from_right n.1]
  apply CrossGate.capacity n w d a s
  rintro p q r t _ _ e ⟨u,v,b,k,j⟩
  exact ⟨u,v,b,CrossGate.sameR k e,j⟩

theorem uniform (n : Supports (cut G v) l) (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (s : Surface (cut G v).edge Y fs)
    (h : ∀ p q, sample (cut G v) l Y Z ρ i p q → left f p q →
      N ≤ tally (cut G v) l Y Z ρ i (right (pair p q))) :
    (1+N) * tally (cut G v) l Y Z ρ i (left f) ≤ mass (cut G v) l Y Z ρ := by
  have k := left_total n w d a s ρ i f
  have j := mono (J := fun _ _ => N) h
  rw [times] at j
  rw [Int.add_mul,Int.one_mul]
  omega

end Xinghan.Joint.GateSum
