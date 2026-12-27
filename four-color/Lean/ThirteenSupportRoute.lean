import ThirteenSupportLane

/-! 同层的可见端点在面表内可达，同层边也必在表中。 -/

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


theorem Panel.visible_path (P : Panel G v x l f c) (t : P.tightRows)
    (mini : Surgery.minimum (cut G v) x fs)
    (m : Seen fs a) (n : Seen fs b)
    (r : P.lane σ k r₀ a) (s : P.lane σ k r₀ b) :
    Walk (Support.support (joinedGraph G v x) (cap x fs)).edge (P.lane σ k r₀) a b :=
  all_join (P.cap_min t mini) (P.cap_ok mini.1) (P.forest_other t σ k r₀)
    (P.lane_border mini.1 σ k r₀) ((P.cap_seen mini.1).mpr m) ((P.cap_seen mini.1).mpr n) r s

theorem Panel.lane_edge (P : Panel G v x l f c) (t : P.tightRows)
    (mini : Surgery.minimum (cut G v) x fs)
    (m : Seen fs a) (n : Seen fs b)
    (r : P.lane σ k r₀ a) (s : P.lane σ k r₀ b)
    (e : (joinedGraph G v x).edge a b) :
    Support.touches (cap x fs) a b :=
  every_edge (P.lane_forest t σ k r₀) e r s (P.visible_path t mini m n r s)

theorem Panel.junction_face (P : Panel G v x l f c) (t : P.tightRows)
    (mini : Surgery.minimum (cut G v) x fs)
    (m : Seen fs a) (n : Seen fs b)
    (r : P.lane σ k r₀ a) (s : P.lane σ k r₀ b)
    (e : (cut G v).edge a b) :
    Support.touches fs a b :=
  P.cap_real mini.1 t e (P.lane_edge t mini m n r s (.inl e))

theorem Panel.port_path (P : Panel G v x l f c) (t : P.tightRows)
    (mini : Surgery.minimum (cut G v) x fs)
    (m : Seen fs a) (n : Seen fs b) (k : Bool)
    (r : P.start σ a = f (outerInk r₀)) (s : P.start σ b = f (outerInk r₀)) :
    P.follows σ k r₀ (Seen fs) a b := by
  have y := P.visible_path (σ := σ) (k := k) (r₀ := r₀) t mini m n
    (P.axis_outer σ k r₀ r) (P.axis_outer σ k r₀ s)
  exact Fixed.stay_inside (inside_support y ((P.cap_seen mini.1).mpr m)) fun i w =>
    ⟨(P.cap_seen mini.1).mp w.ends.1,(P.axis_read σ k r₀ i).mp w.ends.2⟩

end Xinghan.Joint
