import FourteenReturnGateClose

/-! 时间按层号递减。允许任意起始层，不把观测时刻和物理顶点混在一起。 -/

namespace Xinghan.Joint.ReturnGate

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

abbrev Film (V : Type) := Nat → V → Color

def atLayer (i : Time) (n : Nat) : Time := i + date n

def offset (i j : Time) : Nat := (i.val + 10 - j.val) % 10

def forward (f g : V → Color) :=
  ∀ x, (f x = cB ↔ g x = cD) ∧ (f x = cC ↔ g x = cB)

def first (f g : V → Color) :=
  ∀ x, (f x = cB ↔ g x = cB) ∧ (f x = cD ↔ g x = cD)

def second (f g : V → Color) :=
  ∀ x, (f x = cB ↔ g x = cB) ∧ (f x = cC ↔ g x = cC)

structure run (G : Graph V) (Y : Seat → V) (i : Time) (T : Film V) : Prop where
  valid : ∀ n, Kempe.Proper G.edge (T n)
  outerAt : ∀ n j, T n (Y j) = cD ↔ outer j (atLayer i n)
  pass : ∀ n, forward (T n) (T (n+1))

theorem next (i : Time) (n : Nat) : atLayer i n = atLayer i (n+1) + 1 := by
  unfold atLayer
  rw [SharedTruth.nextDay n]
  simp only [Fin.ext_iff,Fin.val_add]
  omega

theorem zero (i : Time) : atLayer i 0 = i := by
  unfold atLayer
  rw [show date 0 = 0 from rfl,Fin.add_zero]

theorem ten (i : Time) : atLayer i 10 = i := by
  unfold atLayer
  rw [show date 10 = 0 from rfl,Fin.add_zero]

theorem reach (i j : Time) : atLayer i (offset i j) = j := by
  apply Fin.ext
  simp only [atLayer,offset,date,Fin.val_add]
  omega

theorem cases_offset (i j : Time) :
    offset i (j+1) + 1 = offset i j ∨ (offset i (j+1) = 9 ∧ offset i j = 0) := by
  simp only [offset,Fin.val_add,show (1 : Time).val = 1 from rfl]
  omega


theorem transfer {f' g' : V → Color} (h : forward f g) (k : forward f' g')
    (e : second f f') : first g g' := by
  intro x
  exact ⟨(h x).2.symm.trans ((e x).2.trans (k x).2),
    (h x).1.symm.trans ((e x).1.trans (k x).1)⟩

end Xinghan.Joint.ReturnGate
