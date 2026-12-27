import ThirteenBoundaryFar

/-! 控制分量内的分隔在原图上成立，辅助接根边只供外部使用。 -/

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

open Xinghan.Joint.Shore Pulse

theorem Panel.joined_planar (P : Panel G v x l f c) : Reduction.Planar (joinedGraph G v x) := by
  have edge (i) : G.edge v (x i) := (P.wheel.rim.2 _).mp (by cases i <;> simp)
  exact Reduction.planarMinor P.wheel.planar (tie_minor (edge p) (edge s))

theorem Panel.edge_split (P : Panel G v x l f c)
    (out : P.outBC j) (on : P.onBit j u) (m : ¬P.onBit j a) (n : ¬P.onBit j b)
    (ua : (cut G v).edge u a) (ub : (cut G v).edge u b) (ab : (cut G v).edge a b)
    (σ : Bits G v x l c) (k : Bool) : P.axis σ k a ≠ P.axis σ k b := by
  intro f₀
  have h := P.not_inside out on ua m σ k
  rw [f₀,←P.not_inside out on ub n σ k] at h
  exact (valid (pin := lanePin x l) P.proper σ).1 _ _ ab h

theorem lift_avoid {J : V → Prop} (p : avoids (cut G v) J a b d) :
    avoids (joinedGraph G v x) J a b d := by
  unfold avoids at *
  induction p with
  | start m => exact .start m
  | step _ n m ih => exact ih.step (.inl (.inl (n.elim id (cut G v).symm))) m

theorem Panel.reach_order (P : Panel G v x l f c) {k : Bool}
    (e : (cut G v).edge a b) (n : P.axis σ k a ≠ P.axis σ k b)
    (u₀ : P.reaches j σ k a b u) (z₀ : P.reaches j σ k a b z)
    (w₀ : P.reaches j σ k a b w) (uz : u ≠ z) (uw : u ≠ w) (zw : z ≠ w) :
    separates (cut G v) (P.onBit j) u z w := by
  rcases both.separate P.joined_planar (.inl e) n u₀ z₀ w₀ uz uw zw with p|p|p
  · exact .inl (fun q => p (lift_avoid q))
  · exact .inr (.inl (fun q => p (lift_avoid q)))
  exact .inr (.inr (fun q => p (lift_avoid q)))

end Xinghan.Joint
