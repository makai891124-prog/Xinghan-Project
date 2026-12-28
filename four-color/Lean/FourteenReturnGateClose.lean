import FourteenLastPortResult

/-! 用十个真实时刻组成一张闭合的表。只需在相接处吻合 B 和 D 即会触犯总量十。 -/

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

def closed (F : Time → V → Color) :=
  ∀ i x, (F i x = cD ↔ F (i+1) x = cB) ∧ (F i x = cB ↔ F (i+1) x = cC)

theorem impossible (m : Surface G.edge Y fs) (a : ∀ i, Kempe.Proper G.edge (F i))
    (r : ∀ i j, F i (Y j) = cD ↔ outer j i) (b : closed F) : False := by
  let f : V → Time → Ink := fun x i => decode (F i x)
  have k (t u : Color) : decode t = decode u ↔ t = u :=
    ⟨fun e => EqualEvents.injective e,congrArg _⟩
  have c (x) : Ten.Clock (f x) := by
    intro i
    change (decode (F (i+1) x) = decode cB ↔ decode (F i x) = decode cD) ∧
      (decode (F (i+1) x) = decode cC ↔ decode (F i x) = decode cB)
    simp only [k]
    exact ⟨(b i x).1.symm,(b i x).2.symm⟩
  have step (x y) (e : G.edge x y) : Ten.Pair (Ten.stamp (f x)) (Ten.stamp (f y)) := by
    refine (c x).pair (c y) ?_
    exact fun i t => a i e (EqualEvents.injective t)
  have boundary (j : Seat) : Ten.stamp (f (Y j)) = outer j := by
    funext i
    apply propext
    rw [← r i j]
    exact k _ cD
  exact integer_lift.impossible (Flux.surface_iff.mpr ⟨fs,m⟩) (fun x => Ten.stamp (f x)) boundary
    fun x y z u v w => ⟨(c x).sparse,(c y).sparse,(c z).sparse,step x y u,step y z v,step z x w⟩

theorem boundary (b : sample G l Y Z ρ i p q) (j : Seat) :
    pair p q (Y j) = cD ↔ outer j i := by
  let k := TenSlices.localSeat i j
  have a : pair p q (Y j) = (TwinNumbers.beyond .p k,TwinNumbers.beyond .r k) := by
    have v : pair p q (frame Y i k) = (TwinNumbers.beyond .p k,TwinNumbers.beyond .r k) :=
      Prod.ext (congrFun b.2.2.1.left k) (congrFun b.2.2.1.right k)
    rw [show frame Y i k = Y j from TenSlices.physical Y i j] at v
    exact v
  rw [a,← TenSlices.atD]
  change _ ↔ k = .t
  generalize k = z
  cases z <;> simp [cD,TwinNumbers.beyond,SingleSeat.atOne,Shadow.atSeat,Shadow.next]

end Xinghan.Joint.ReturnGate
