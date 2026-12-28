import FourteenCrossGateJoin

/-! 两种交界读数同时固定时只剩一份实现。两者的并集用一次容斥精确计算。 -/

namespace Xinghan.Joint.CrossGate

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
variable {T : ReturnGate.Film V}

theorem identify (h : (α = cB ↔ β = cB) ∧ (α = cD ↔ β = cD))
    (k : α = cC ↔ β = cC) : α = β := by
  rcases α with ⟨a,b⟩
  rcases β with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [cB,cC,cD]

theorem inject (e : first (pair p q) (pair r t)) (h : second (pair p q) (pair r t)) :
    p = r ∧ q = t :=
  ⟨funext fun x => congrArg Prod.fst (identify (e x) (h x).2),
    funext fun x => congrArg Prod.snd (identify (e x) (h x).2)⟩

theorem unique (n : l.Nodup) (b : sample G l Y Z ρ i p q) (k : B p q)
    (h : ∀ r t, sample G l Y Z ρ i r t → B r t → p = r ∧ q = t) :
    tally G l Y Z ρ i B = 1 := by
  unfold tally count
  rw [SignedSum.change (g := fun r => mark (r = p)) ?_]
  · exact AngleCount.single (cube_nodup n) _ p b.1 rfl fun _ _ e => e
  intro r m
  by_cases e : r = p
  · subst r
    rw [show mark (p = p) = 1 from by simp [mark]]
    exact AngleCount.single (cube_nodup n) _ q b.2.1 ⟨b.2.2,k⟩
      fun t u o => (h p t ⟨m,u,o.1⟩ o.2).2.symm
  rw [show mark (r = p) = 0 from by simp [mark,e]]
  apply SignedSum.zero
  intro t u
  have z : ¬(live G (frame Y i) (frame Z i) (TenSlices.signs ρ i) r t ∧ B r t) :=
    fun o => e (h r t ⟨m,u,o.1⟩ o.2).1.symm
  simp only [mark,ite_eq_right z]

theorem union (G : Graph V) (l : List V) (Y Z : Seat → V) (ρ : Seat → Bool)
    (i : Time) (B C : (V → Bool) → (V → Bool) → Prop) :
    tally G l Y Z ρ i (fun p q => B p q ∨ C p q) +
      tally G l Y Z ρ i (fun p q => B p q ∧ C p q) =
      tally G l Y Z ρ i B + tally G l Y Z ρ i C := by
  unfold tally count
  rw [PulseMass.plus,PulseMass.plus]
  refine SignedSum.change fun p _ => ?_
  rw [PulseMass.plus,PulseMass.plus]
  refine SignedSum.change fun q _ => ?_
  by_cases u : B p q <;> by_cases v : C p q <;> simp [mark,u,v,Int.add_comm]

theorem weight (n : l.Nodup) (b : sample G l Y Z ρ i p q) :
    tally G l Y Z ρ i (star (pair p q)) + 1 =
    tally G l Y Z ρ i (left (pair p q)) + tally G l Y Z ρ i (right (pair p q)) := by
  have u := union G l Y Z ρ i (left (pair p q)) (right (pair p q))
  rw [unique (B := fun r t => left (pair p q) r t ∧ right (pair p q) r t) n b
    ⟨reflL _,reflR _⟩ (fun _ _ _ h => inject h.1 h.2)] at u
  exact u

end Xinghan.Joint.CrossGate
