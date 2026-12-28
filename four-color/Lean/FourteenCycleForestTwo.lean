import FourteenCycleForestPath

/-! 在一张着色上任选两种颜色。每张三角面必有一个顶点落在这两色之外。 -/

namespace Xinghan.Joint.CycleForest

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

open DualBands (forest supported meets rooted)
open Crossing (skip)
open Xinghan.Joint.Stream (net_mem unitEdge total_cons out_single)

theorem outside (o : Flux.Surface G.edge Y fs) (k : Kempe.Proper G.edge f) (α β : Color) :
    meets fs (fun u => ¬Two f α β u) := by
  intro x y z t
  have e := Shore.read_cyclic o t
  have a := k e.1
  have b := k e.2.1
  have c := k e.2.2
  unfold Two
  grind only

theorem complementary (m : Completion.scene G s v Y fs) (k : Kempe.Proper (cut G v).edge f)
    (α β : Color) :
    Support.forest (cut G v) (Two f α β) ↔ ∀ u ∈ s.erase v, ¬Two f α β u →
      rooted (cut G v) Y (fun x => ¬Two f α β x) u := by
  simpa only [not_not] using iff_root m (outside m.shortest.1 k α β)

theorem moved (Y : Seat → V) (P : V → Prop) (i : Time)
    (h : rooted G (frame Y i) P x) : rooted G Y P x := by
  obtain ⟨j,t⟩ := h
  exact ⟨Shadow.atSeat (TenSlices.index i) j,t⟩

theorem complements (p q : V → Bool) :
    ((fun u => ¬Two (pair p q) cB cD u) = (fun u => p u = false)) ∧
    ((fun u => ¬Two (pair p q) cB cC u) = (fun u => q u = false)) := by
  constructor <;> funext u <;> cases h : p u <;> cases t : q u <;> simp [Two,pair,cB,cC,cD,h,t]

theorem contrast (o : Flux.Surface G.edge Y fs) (e : SquareTurn.compatible G p q) :
    meets fs (fun x => p x = false) ∧ meets fs (fun x => q x = false) := by
  have k := DiamondRead.proper e
  rw [← (complements p q).1,← (complements p q).2]
  exact ⟨outside o k _ _,outside o k _ _⟩

theorem fixed (m : Completion.scene G s v Y fs) (a : fringe (cut G v) Y Z)
    (h : alternating (grid (cut G v) (s.erase v) Y Z ρ) 2 x)
    (b : sample (cut G v) (s.erase v) Y Z ρ i p q) :
    Support.forest (cut G v) (Two (pair p q) cB cD) ∧
    Support.forest (cut G v) (Two (pair p q) cB cC) := by
  have k := DiamondRead.proper b.2.2.1.ok
  have t (u) (j : u ∈ s.erase v) := AllPins.zero (cut_support m.supp) a h b j
  obtain ⟨r,l⟩ := complements p q
  rw [complementary m k,complementary m k]
  constructor
  · intro u j d
    rw [r]
    exact moved Y _ i ((t u j).1 ((congrFun r u).mp d))
  intro u j d
  rw [l]
  exact moved Y _ i ((t u j).2 ((congrFun l u).mp d))

end Xinghan.Joint.CycleForest
