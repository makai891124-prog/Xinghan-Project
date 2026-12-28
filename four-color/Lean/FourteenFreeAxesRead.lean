import FourteenFreeAxesBasis

/-! 交界读数不变时，用来选轴的连通关系与接触外圈的条件也都不变。 -/

namespace Xinghan.Joint.FreeAxes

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

theorem same (h : detail f g α β) : Two f α β = Two g α β :=
  funext fun x => propext (h x).1

theorem mem (h : detail f g α β) :
    loose G l Y f α β x ↔ loose G l Y g α β x := by
  unfold loose rim Link
  rw [same h]

theorem distinct (d : independent G l Y f α β W) (h : detail f g α β) :
    independent G l Y g α β W := by
  refine ⟨d.nodup,fun x e => (mem h).mp (d.valid x e),?_⟩
  unfold Link
  rw [← same h]
  exact d.apart

theorem transfer (d : covers G l Y f α β W) (h : detail f g α β) :
    covers G l Y g α β W := by
  intro x e
  unfold Link
  rw [← same h]
  exact d x ((mem h).mpr e)

def flag (α : Color) (x : V) (p q : V → Bool) := pair p q x = α

theorem coordinates (h : detail (pair p q) (pair r t) α β)
    (d : covers G l Y (pair p q) α β W)
    (b : sample G l Y Z ρ i p q) (c : sample G l Y Z ρ i r t)
    (z : ∀ x ∈ W, flag α x p q ↔ flag α x r t) : p = r ∧ q = t := by
  have a (x) : pair p q x = pair r t x := by
    by_cases k : x ∈ l
    · apply Classical.byContradiction
      intro u
      have n := (h x).2 u
      have j {y} (v : Link G.edge (pair p q) α β x y) : pair p q y ≠ pair r t y :=
        mt (GateExact.along h (DiamondRead.proper b.2.2.1.ok)
          (DiamondRead.proper c.2.2.1.ok) v).mpr u
      by_cases m : rim G Y (pair p q) α β x
      · obtain ⟨y,v⟩ := m
        exact j v (GateExact.edge b c y)
      obtain ⟨y,e,v⟩ := d x ⟨k,n,m⟩
      have o := v.ends
      have q := (h y).1.mp o
      have a := z y e
      apply j v
      unfold Two at o q
      unfold flag at a
      grind only
    exact Prod.ext ((member.mp b.1 x k).trans (member.mp c.1 x k).symm)
      ((member.mp b.2.1 x k).trans (member.mp c.2.1 x k).symm)
  exact ⟨funext fun x => congrArg Prod.fst (a x),funext fun x => congrArg Prod.snd (a x)⟩

end Xinghan.Joint.FreeAxes
