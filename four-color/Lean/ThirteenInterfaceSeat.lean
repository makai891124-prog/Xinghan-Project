import ThirteenInterfaceFree

/-! 若有固定的外邻点，能通往五圈的外部区域里不能再有另一个可翻向的外邻点。 -/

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

open Xinghan.Joint.Shore Pulse Surgery Core Bridge Interface

variable {k k' r₀ : Bool} {U W Z T : Face V} {M : V → Prop}

def Panel.exterior (P : Panel G v x l f c) (j : K G v x l c) (a b : V) :=
  Walk (joinedGraph G v x).edge (fun z => ¬P.onBit j z) a b

theorem Panel.seat_path (P : Panel G v x l f c) (j : K G v x l c) (i : Seat) :
    P.exterior j (x p) (x i) := by
  have h : P.exterior j (x p) (x q) :=
    .step (.start (P.control_off j p)) (.inl (.inl (P.wheel.edge p))) (P.control_off j q)
  have k : P.exterior j (x p) (x t) :=
    .step (.start (P.control_off j p)) (.inr (.inl (P.wheel.edge t))) (P.control_off j t)
  cases i
  · exact .start (P.control_off j p)
  · exact h
  · exact .step h (.inl (.inl (P.wheel.edge q))) (P.control_off j r)
  · exact .step k (.inr (.inl (P.wheel.edge s))) (P.control_off j s)
  exact k

theorem Panel.pin_to_p (P : Panel G v x l f c) (m : a ∈ l)
    (pin : tag (cut G v).edge (lanePin x l) c a = none) (j : K G v x l c) :
    P.exterior j (x p) a := by
  obtain ⟨i,g⟩ := P.pin_reaches_seat m pin
  have off {b} (q : Reach (cut G v).edge c a b) : ¬P.onBit j b := by
    intro h
    have eq := (BitFiber.tag_eq (lanePin x l) q).trans h
    rw [pin] at eq
    cases eq
  have path {b} (q : Reach (cut G v).edge c a b) : P.exterior j a b := by
    induction q with
    | start => exact .start (off (here _ _ _))
    | step r e _ ih =>
      have k := e.elim (fun f => f.1) (fun f => (cut G v).symm f.1)
      exact ih.step (.inl (.inl k)) (off (.step r e trivial))
  exact Walk.append (P.seat_path j i) (Reduction.reverse_walk (path g))

theorem Panel.exterior.mem (h : P.exterior j a b) (t : P.tightRows) (m : a ∈ l) : b ∈ l := by
  have s := (P.joined_forest t (fun _ => false)).2.1
  unfold exterior at h
  induction h with
  | start => exact m
  | step _ e _ _ => exact (s.2 _ _ (Reduction.undirect e)).2
end Xinghan.Joint
