import FourteenAllPinsResult

/-! 从第一份标价的闭流转入另一份标价的分量。以下顶点集合先不要求来自着色。 -/

namespace Xinghan.Joint.DualBands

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

open Xinghan.Ten (Edge sides border)
open Xinghan.Joint.Stream (flow out total flow_skew)
open Eliminate (circulationOn)
open FaceWeight (weights quiet)
open TwinField (patch)
variable {D E : List (Edge V)} {T U : V → V → Int} {P Q : V → Prop}

def supported (D : List (Edge V)) (P : V → Prop) :=
  ∀ u w, flow D u w ≠ 0 → P u ∧ P w

def meets (fs : List (Face V)) (P : V → Prop) :=
  ∀ x y z, CyclicFace fs x y z → P x ∨ P y ∨ P z

def rooted (G : Graph V) (Y : Seat → V) (P : V → Prop) (x : V) :=
  ∃ i, Walk G.edge P x (Y i)

def forest (G : Graph V) (P : V → Prop) :=
  ∀ D : List (Edge V), circulationOn G D → supported D P → ∀ x y, flow D x y = 0

theorem resolve (m : Completion.scene G s v Y fs) (c : circulationOn (cut G v) D) :
    ∃ T, weights fs D T := by
  have a : cut G v = cut (TableCore.reduced G v fs) v := by
    apply Gauge.graph_eq
    funext x y
    exact propext ((m.edges x y).symm.trans ((LiftWalk.all_edges m.wheel m.shortest).trans
      TableCore.reduced_edge.symm))
  rw [a] at c
  exact FaceWeight.on_disc m.wheel m.shortest c

theorem still (h : supported D (fun u => ¬P u)) (a : P x) (y : V) : flow D x y = 0 :=
  Classical.byContradiction fun t => (h x y t).1 a

theorem carry (m : Completion.scene G s v Y fs) (k : weights fs D T)
    (h : supported D (fun u => ¬P u)) (w : Walk (cut G v).edge P x y) (a : quiet T x) :
    quiet T y := by
  induction w with
  | start => exact a
  | @step j z _ e t ih =>
    have f : (cut G v).edge z j := e.elim (cut G v).symm id
    exact k.silence m.wheel m.shortest (still h t) ((m.edges z j).mpr f)
      ((k.flat (still h t) j).trans (ih z))

theorem grounded (m : Completion.scene G s v Y fs) (k : weights fs D T)
    (h : supported D (fun u => ¬P u)) (u : rooted (cut G v) Y P x) : quiet T x := by
  obtain ⟨i,w⟩ := u
  exact carry m k h (reverse_walk w) (k.at_rim m.wheel m.shortest i (still h w.ends))

end Xinghan.Joint.DualBands
