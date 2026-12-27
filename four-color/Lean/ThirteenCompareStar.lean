import ThirteenCompareSeen

/-! 对同一控制分量分别核算一个角、两个角属于分量的面，均在最短表上同时取到最少次数。 -/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut DoubleUse)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin laneSupport Good back5 switchCube)
open Xinghan.Twin (K)
open Xinghan.Ten (border)


variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V} {f : Ink → Color}
variable {c : V → Color} {a b d e : V} {σ τ : Bits G v x l c} {i j : K G v x l c} {u z w g h : V}
variable {c' : V → Color} {P : Panel G v x l f c} {Q : Panel G v x l f c'} {d₁ : V → Color}
variable {α : Type} {φ ψ : α → Bits G v x l c} {χ : α → Bits G v x l c'}

variable {ι κ : Bits G v x l c' → Bits G v x l c}
variable {c'' : V → Color} {R : Panel G v x l f c''}
variable {ι' κ' : Bits G v x l c'' → Bits G v x l c}
variable {p₀ q₀ : Bool}

open Xinghan.Ten (Face Edge sides)
open Xinghan.Flux (Surface)
variable {fs : List (Face V)}


open Xinghan.Shadow.Seat
open Xinghan.Kempe (Link Two Walk)

variable {θ : Bool}


open Crossing Ordered Xinghan.Joint.Stream
variable {S : List (V → Color)}

variable {i₀ : Bool} {L₀ R₀ : List V}

variable {δ : Bits G v x l c} {η : Bits G v x l c'} {ξ : Bits G v x l c''}
variable {run : StarRun P Q R j p₀ q₀}

open Xinghan.Joint.Shore Pulse Surgery Core Bridge Interface Support Linkage Visible Hexagon Split SmallControl BoundaryCore LiftWalk TableCore Eliminate Disc Observed FaceWeight Calibration Compare

variable {ts : List (Face V)}

theorem Panel.star_min (P : Panel G v x l f c) (o : P.outBC j)
    (q : Surgery.minimum (cut G v) x fs) (m : Surface (cut G v).edge x ts) :
    (P.star j fs).length ≤ (P.star j ts).length := by
  rw [P.star_sum o q.1,P.star_sum o m]
  exact Nat.add_le_add (trace_min P.wheel q m _) (trace_min P.wheel q m _)

theorem Panel.seenArms.more (h : P.seenArms j fs u)
    (q : Surgery.minimum (cut G v) x fs) (m : Surface (cut G v).edge x ts) :
    P.seenArms j ts u := by
  obtain ⟨z,a,d,e,g,l,k,w⟩ := h
  exact ⟨z,a,d,e,g,seen_min P.wheel q m l,seen_min P.wheel q m k,w⟩

def Panel.witnessed (P : Panel G v x l f c) (j : K G v x l c)
    (ts : List (Face V)) :=
  14 ≤ (P.star j ts).length ∧ ∃ u, Seen ts u ∧ P.onBit j u ∧ P.seenArms j ts u

theorem Panel.largeOn.more (h : P.largeOn j fs) (o : P.outBC j)
    (q : Surgery.minimum (cut G v) x fs) (m : Surface (cut G v).edge x ts) :
    P.witnessed j ts := by
  obtain ⟨_,l,⟨u,g,k⟩,e⟩ := h
  exact ⟨Nat.le_trans l (P.star_min o q m),u,seen_min P.wheel q m g,k,(e u g k).more q m⟩

end Xinghan.Joint
