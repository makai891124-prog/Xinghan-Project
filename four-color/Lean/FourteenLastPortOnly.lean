import FourteenCycleForestResult

/-! 只有一个可用第三点的色对，全部不接五圈的部分至多是同一个分量。 -/

namespace Xinghan.Joint.LastPort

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

open AllPins (axis)
open DualBands (rooted)
variable {j₀ : Seat}

def single (α β : Color) (j : Seat) := ∀ k, port α β k → k = j

theorem bc : single cB cC .t := fun k => (ColorPatch.ports k).2.2.2.1.mp

theorem bd : single cB cD .r := fun k => (ColorPatch.ports k).2.2.2.2.1.mp

theorem only (a : fringe G Y Z) (b : state G Y p q) (e : α ≠ β) (k : single α β j₀)
    (h : pinned G Y Z (pair p q) α β u) (z : ¬rim G Y (pair p q) α β u) :
    Link G.edge (pair p q) α β u (Z j₀) := by
  obtain ⟨j,d⟩ := h
  have t := d.resolve_left (fun g => z ⟨j,g⟩)
  rw [← k j ((ColorPatch.flipped a b e z j).2 t)]
  exact t

def loose (G : Graph V) (l : List V) (Y : Seat → V) (f : V → Color) (α β : Color) (u : V) :=
  u ∈ l ∧ Two f α β u ∧ ¬rim G Y f α β u

theorem classify (n : Supports G l) (a : fringe G Y Z)
    (m : alternating (grid G l Y Z ρ) 2 x) (b : sample G l Y Z ρ i p q)
    (e : α ≠ β) (d : axis α β) (k : single α β j₀)
    (u₀ : loose G l (frame Y i) (pair p q) α β u) :
    Link G.edge (pair p q) α β u (frame Z i j₀) :=
  only (TenSlices.fringeAt a i) b.2.2.1 e k (AllPins.all_axis n m b u₀.1 e d u₀.2.1) u₀.2.2

theorem unique (n : Supports G l) (a : fringe G Y Z)
    (m : alternating (grid G l Y Z ρ) 2 x) (b : sample G l Y Z ρ i p q)
    (e : α ≠ β) (d : axis α β) (k : single α β j₀)
    (u₀ : loose G l (frame Y i) (pair p q) α β u)
    (w₀ : loose G l (frame Y i) (pair p q) α β w) :
    Link G.edge (pair p q) α β u w :=
  CycleForest.close (classify n a m b e d k u₀) (classify n a m b e d k w₀)

theorem bound (n : Supports G l) (a : fringe G Y Z)
    (m : alternating (grid G l Y Z ρ) N x) (b : sample G l Y Z ρ i p q)
    (e : α ≠ β) (d : axis α β) (k : single α β j₀)
    (u₀ : loose G l (frame Y i) (pair p q) α β u)
    (w₀ : loose G l (frame Y i) (pair p q) α β w)
    (f : ¬Link G.edge (pair p q) α β u w) : 4 ≤ N := by
  rcases TinyFiber.dichotomy m b with t|t
  · subst N
    exact False.elim (f (unique n a m b e d k u₀ w₀))
  exact t

end Xinghan.Joint.LastPort
