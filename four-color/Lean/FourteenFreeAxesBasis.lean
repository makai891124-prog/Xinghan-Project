import FourteenBinaryWidthResult

/-! 在真实圆盘的支撑表上为不接外圈的每个双色分量取一个代表元。 -/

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

structure independent (G : Graph V) (l : List V) (Y : Seat → V) (f : V → Color)
    (α β : Color) (W : List V) : Prop where
  nodup : W.Nodup
  valid : ∀ x ∈ W, loose G l Y f α β x
  apart : ∀ x ∈ W, ∀ y ∈ W, y ≠ x → ¬Link G.edge f α β x y

def covers (G : Graph V) (l : List V) (Y : Seat → V) (f : V → Color)
    (α β : Color) (W : List V) :=
  ∀ x, loose G l Y f α β x → ∃ y ∈ W, Link G.edge f α β x y

structure basis (G : Graph V) (l : List V) (Y : Seat → V) (f : V → Color)
    (α β : Color) (W : List V) : Prop where
  indep : independent G l Y f α β W
  span : covers G l Y f α β W

theorem add (d : independent G l Y f α β W) (m : loose G l Y f α β x)
    (h : ¬∃ y ∈ W, Link G.edge f α β x y) :
    independent G l Y f α β (x::W) := by
  constructor
  · exact List.nodup_cons.mpr ⟨fun g => h ⟨x,g,.start m.2.1⟩,d.nodup⟩
  · intro y e
    rcases List.mem_cons.mp e with rfl|e
    · exact m
    exact d.valid y e
  intro y a z b k u
  rcases List.mem_cons.mp a with rfl|a₀ <;> rcases List.mem_cons.mp b with rfl|b₀
  · exact k rfl
  · exact h ⟨_,b₀,u⟩
  · exact h ⟨_,a₀,reverse_walk u⟩
  exact d.apart _ a₀ _ b₀ k u

theorem partial_basis (G : Graph V) (l : List V) (Y : Seat → V) (f : V → Color)
    (α β : Color) (D : List V) :
    ∃ W, independent G l Y f α β W ∧
      ∀ x ∈ D, loose G l Y f α β x → ∃ y ∈ W, Link G.edge f α β x y := by
  induction D with
  | nil =>
    exact ⟨[],⟨.nil,fun _ j => (by cases j),fun _ j => (by cases j)⟩,fun _ j => (by cases j)⟩
  | cons x D ih =>
    obtain ⟨W,d,u⟩ := ih
    by_cases k : loose G l Y f α β x → ∃ y ∈ W, Link G.edge f α β x y
    · refine ⟨W,d,?_⟩
      intro z a m
      rcases List.mem_cons.mp a with rfl|a
      · exact k m
      exact u _ a m
    have m : loose G l Y f α β x := Classical.byContradiction fun r => k fun e => False.elim (r e)
    refine ⟨x::W,add d m (fun g => k (fun _ => g)),?_⟩
    intro z a t
    rcases List.mem_cons.mp a with rfl|a
    · exact ⟨_,.head _,.start m.2.1⟩
    obtain ⟨y,b,c⟩ := u _ a t
    exact ⟨_,.tail _ b,c⟩

theorem exists_basis (G : Graph V) (l : List V) (Y : Seat → V) (f : V → Color)
    (α β : Color) : ∃ W, basis G l Y f α β W := by
  obtain ⟨W,d,u⟩ := partial_basis G l Y f α β l
  exact ⟨W,d,fun x m => u x m.1 m⟩

end Xinghan.Joint.FreeAxes
