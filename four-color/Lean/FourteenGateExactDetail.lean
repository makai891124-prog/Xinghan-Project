import FourteenGateForestMany

/-! 同一交界读数内，两份实现的差异只能整分量传播。 -/

namespace Xinghan.Joint.GateExact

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

def detail (f g : V → Color) (α β : Color) :=
  ∀ x, (Two f α β x ↔ Two g α β x) ∧ (f x ≠ g x → Two f α β x)

theorem detailL (e : first f g) : detail f g cA cC := by
  intro x
  have t := e x
  rcases z : f x with ⟨u,v⟩
  rcases y : g x with ⟨w,a⟩
  cases u <;> cases v <;> cases w <;> cases a <;> simp_all [Two,cA,cB,cC,cD]

theorem detailR (e : second f g) : detail f g cA cD := by
  intro x
  have t := e x
  rcases z : f x with ⟨u,v⟩
  rcases y : g x with ⟨w,a⟩
  cases u <;> cases v <;> cases w <;> cases a <;> simp_all [Two,cA,cB,cC,cD]

theorem along (h : detail f g α β) (k : Kempe.Proper G.edge f) (k' : Kempe.Proper G.edge g)
    (l : Link G.edge f α β x y) : f x = g x ↔ f y = g y := by
  induction l with
  | start => exact Iff.rfl
  | @step y z a m b ih =>
    rw [ih]
    have r := a.ends
    have u := (h y).1.mp r
    have v := (h z).1.mp b
    unfold Two at r u v b
    rcases m with m|m <;> have j := k m <;> have t := k' m <;> grind only

theorem edge (b : sample G l Y Z ρ i p q) (c : sample G l Y Z ρ i r t) (j : Seat) :
    pair p q (Y j) = pair r t (Y j) := by
  rw [← TenSlices.physical Y i j]
  exact Prod.ext (congrFun (b.2.2.1.left.trans c.2.2.1.left.symm) _)
    (congrFun (b.2.2.1.right.trans c.2.2.1.right.symm) _)

theorem use_root (b : sample G l Y Z ρ i p q) (c : sample G l Y Z ρ i r t)
    (e : detail (pair p q) (pair r t) α β)
    (h : ∀ u ∈ l, Two (pair p q) α β u → rim G Y (pair p q) α β u) :
    p = r ∧ q = t := by
  have o (x) : pair p q x = pair r t x := by
    by_cases d : x ∈ l
    · apply Classical.byContradiction
      intro z
      obtain ⟨j,u⟩ := h x d ((e x).2 z)
      exact z ((along e (DiamondRead.proper b.2.2.1.ok)
        (DiamondRead.proper c.2.2.1.ok) u).mpr (edge b c j))
    exact Prod.ext ((member.mp b.1 x d).trans (member.mp c.1 x d).symm)
      ((member.mp b.2.1 x d).trans (member.mp c.2.1 x d).symm)
  exact ⟨funext fun x => congrArg Prod.fst (o x),funext fun x => congrArg Prod.snd (o x)⟩

end Xinghan.Joint.GateExact
