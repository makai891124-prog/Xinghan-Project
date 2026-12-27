import ThirteenSupportRim

/-! Forests on both sides of each partition and the boundary data for a supported route. -/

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

open Xinghan.Joint.Shore Pulse Surgery Core Bridge Interface Support

variable {k k' r₀ : Bool} {U W Z T : Face V} {M : V → Prop}


theorem Panel.lane_forest (P : Panel G v x l f c) (t : P.tightRows)
    (σ : Bits G v x l c) (k i : Bool) :
    Support.forest (joinedGraph G v x) (P.lane σ k i) :=
  forest.of_layer (P.joined_forest t σ).2.2.2.2 (P.joined_forest t σ).2.2.1
    (P.layer_shift k i) fun a h => (P.axis_read σ k i a).mp h

theorem Panel.forest_other (P : Panel G v x l f c) (t : P.tightRows)
    (σ : Bits G v x l c) (k i : Bool) :
    Support.forest (joinedGraph G v x) (fun a => ¬P.lane σ k i a) :=
  forest.of_layer (P.joined_forest t σ).2.2.2.2 (P.joined_forest t σ).2.2.1
    (P.layer_shift k (!i)) fun a h => (P.axis_read σ k (!i) a).mp (Bool.eq_not_of_ne h)

theorem Panel.lane_border (P : Panel G v x l f c) (m : Surface (cut G v).edge x fs)
    (σ : Bits G v x l c) (k i : Bool) (a b : V)
    (tag : P.lane σ k i a) (n : flow ((cap x fs).flatMap sides) a b ≠ 0) :
    Walk (Support.support (joinedGraph G v x) (cap x fs)).edge (P.lane σ k i)
      (x (laneRoot k i)) a := by
  rw [boundary4 m] at n
  have h := net_mem n
  simp only [rim4,List.mem_cons,List.not_mem_nil,Prod.mk.injEq] at h
  exact P.join_rim m σ k i a (by grind only) tag

end Xinghan.Joint
