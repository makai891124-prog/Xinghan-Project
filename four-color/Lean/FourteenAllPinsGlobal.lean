import FourteenAllPinsAxis

/-! 三角面只能整体作三循环时，任一处的不着根双色分量都会增加同一行的实现数。 -/

namespace Xinghan.Joint.AllPins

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

def all (G : Graph V) (l : List V) (Y Z : Seat → V) (f : V → Color) :=
  ∀ u ∈ l, ∀ α β, α ≠ β → Two f α β u → pinned G Y Z f α β u

theorem from_three (n : Supports G l) (m : alternating (grid G l Y Z ρ) N x)
    (e : tri G x y z) (h : frame3 (grid G l Y Z ρ) N x y z i)
    (b : sample G l Y Z ρ i p q) (k : ¬all G l (frame Y i) (frame Z i) (pair p q)) :
    4 ≤ N := by
  apply Classical.byContradiction
  intro v
  apply k
  intro u j α β d t
  apply Classical.byContradiction
  intro a
  obtain ⟨r,w,c,g,f,_⟩ := ColorPatch.alter n j b t d a
  have z := (DiamondRead.two_colors e h b c g).1
  apply v
  apply TinyFiber.four m b c (congrArg Prod.fst z)
  rintro ⟨rfl,rfl⟩
  exact f rfl

theorem every (n : Supports G l) (m : alternating (grid G l Y Z ρ) 2 x)
    (e : tri G x y z) (h : frame3 (grid G l Y Z ρ) 2 x y z i)
    (b : sample G l Y Z ρ i p q) : all G l (frame Y i) (frame Z i) (pair p q) := by
  apply Classical.byContradiction
  intro k
  have u := from_three n m e h b k
  omega

theorem all_cd (n : Supports G l) (a : table G Y 2 (grid G l Y Z ρ))
    (h : Flux.Surface G.edge Y fs) (e : FanWinding.core G (grid G l Y Z ρ) 2 x)
    (o : (Xinghan.Joint.Stream.linkTable fs x).length % 2 = 1) (t : cd (grid G l Y Z ρ) 2 x i)
    (b : sample G l Y Z ρ i p q) : all G l (frame Y i) (frame Z i) (pair p q) := by
  obtain ⟨y,z,j,rfl,k⟩ := JointFan.each a h e o t
  exact every n e.1 k.face k.mid b

end Xinghan.Joint.AllPins
