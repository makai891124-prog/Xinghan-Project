import FourteenFieldWidthCell

/-! 每类交界读数的实现数恰好是二的幂。两个指数分别从同一份实现的两张双色图读出。 -/

namespace Xinghan.Joint.FieldWidth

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

theorem left_cell (G : Graph V) (f : V → Color) : cell G (left f) cA cC := by
  refine ⟨by decide,fun j => (ColorPatch.ports j).1,?_,?_⟩
  · exact fun _ _ _ _ u v => GateExact.detailL (CrossGate.sameL u v)
  intro p q u x _ y
  have j := GateForest.ac G (pair p q) x y
  exact ⟨(u y).1.trans j.1,(u y).2.trans j.2⟩

theorem right_cell (G : Graph V) (f : V → Color) : cell G (right f) cA cD := by
  refine ⟨by decide,fun j => (ColorPatch.ports j).2.1,?_,?_⟩
  · exact fun _ _ _ _ u v => GateExact.detailR (CrossGate.sameR u v)
  intro p q u x _ y
  have j := GateForest.ad G (pair p q) x y
  exact ⟨(u y).1.trans j.1,(u y).2.trans j.2⟩

theorem left_exact (n : Supports G l) (a : fringe G Y Z) (b : sample G l Y Z ρ i p q)
    (d : basis G l (frame Y i) (pair p q) cA cC W) :
    tally G l Y Z ρ i (left (pair p q)) = (2:Int)^W.length :=
  count_cell n a (left_cell _ _) b (CrossGate.reflL _) d

theorem right_exact (n : Supports G l) (a : fringe G Y Z) (b : sample G l Y Z ρ i p q)
    (d : basis G l (frame Y i) (pair p q) cA cD W) :
    tally G l Y Z ρ i (right (pair p q)) = (2:Int)^W.length :=
  count_cell n a (right_cell _ _) b (CrossGate.reflR _) d

theorem left_min (n : Supports G l) (a : fringe G Y Z) (b : sample G l Y Z ρ i p q)
    (d : independent G l (frame Y i) (pair p q) cA cC W) :
    (2:Int)^W.length ≤ tally G l Y Z ρ i (left (pair p q)) :=
  BinaryWidth.bound d.nodup (axes n a (left_cell _ _) (CrossGate.reflL _) d) b
    (CrossGate.reflL _)

theorem right_min (n : Supports G l) (a : fringe G Y Z) (b : sample G l Y Z ρ i p q)
    (d : independent G l (frame Y i) (pair p q) cA cD W) :
    (2:Int)^W.length ≤ tally G l Y Z ρ i (right (pair p q)) :=
  BinaryWidth.bound d.nodup (axes n a (right_cell _ _) (CrossGate.reflR _) d) b
    (CrossGate.reflR _)

theorem powers (n : Supports G l) (a : fringe G Y Z) (b : sample G l Y Z ρ i p q) :
    ∃ m k : Nat, tally G l Y Z ρ i (left (pair p q)) = (2:Int)^m ∧
      tally G l Y Z ρ i (right (pair p q)) = (2:Int)^k := by
  obtain ⟨W,d⟩ := FreeAxes.exists_basis G l (frame Y i) (pair p q) cA cC
  obtain ⟨D,e⟩ := FreeAxes.exists_basis G l (frame Y i) (pair p q) cA cD
  exact ⟨_,_,left_exact n a b d,right_exact n a b e⟩

end Xinghan.Joint.FieldWidth
