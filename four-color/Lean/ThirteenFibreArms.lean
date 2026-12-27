import ThirteenFibreStar

/-! 任意来回运行的去向位与可见支撑。两个方向各有同一位上的实点，且每个可见控制点连着另外两点。 -/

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

open Xinghan.Joint.Shore Pulse Surgery Core Bridge Interface Support Linkage Visible Hexagon Split SmallControl BoundaryCore LiftWalk TableCore Eliminate Disc Observed

variable {k k' r₀ : Bool} {U W Z T : Face V} {M : V → Prop}


variable {s₁ : List V} {b₀ d₀ d₂ : V → Color}

variable {σ₁ τ₁ : Bits (reduced G v fs) v x s₁ (seenColor fs b₀ c)}
variable {η₁ : Bits (reduced G v fs) v x s₁ (seenColor fs b₀ c')}
variable {j₁ : K (reduced G v fs) v x s₁ (seenColor fs b₀ c)}
variable {q : Surgery.minimum (cut G v) x fs} {r : roster fs s₁}

theorem StarRun.by_bit (t : StarRun P Q R j p₀ q₀) (h : Trio P Q R) :
    P.byBit Q j p₀ := by
  intro σ
  constructor
  · intro y
    obtain ⟨η,g⟩ := P.read_block Q t.bad h.ab y
    exact (t.h _).mpr ⟨η,P.half_inj t.bad ((t.go.1 η).trans g.symm)⟩
  intro e
  obtain ⟨η,rfl⟩ := (t.h _).mp e
  rw [Panel.leads,t.go.1]
  exact (Q.space_spec.mp (Q.start_mem η)).2

def Panel.seenArms (P : Panel G v x l f c) (j : K G v x l c)
    (fs : List (Face V)) (u : V) :=
  ∃ z a, z ≠ u ∧ a ≠ u ∧ a ≠ z ∧ Seen fs z ∧ Seen fs a ∧ P.onBit j z ∧ P.onBit j a ∧
    (cut G v).edge u z ∧ ((cut G v).edge u a ∨ (cut G v).edge z a)

theorem Trio.focus_arms (h : Trio P Q R) (bad : ¬DoubleUse G v)
    (m : P.byBit Q j p₀)
    (n : (P.focused q r b₀).byBit (Q.focused q r b₀) j₁ q₀)
    (t : (P.focused q r b₀).twoArms j₁ u) : P.seenArms j fs u := by
  have e := fun {i} => (h.focus_control (a := i) (q := q) (r := r) bad m n).mp
  obtain ⟨z,a,d,y,k,l,b,f,g⟩ := t
  exact ⟨z,a,d,y,k,(e l).1,(e b).1,(e l).2,(e b).2,(reduced_edge.mp f).1,
    g.imp (fun t => (reduced_edge.mp t).1) (fun t => (reduced_edge.mp t).1)⟩

end Xinghan.Joint
