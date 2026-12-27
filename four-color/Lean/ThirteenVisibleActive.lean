import ThirteenVisibleThird

/-! 一处改配使任意给定的一行里至少有三个同色的非零边端点。 -/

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

open Xinghan.Joint.Shore Pulse Surgery Core Bridge Interface Support Linkage Visible

variable {k k' r₀ : Bool} {U W Z T : Face V} {M : V → Prop}


theorem Panel.liveGate.seen (h : P.liveGate j fs a) : Seen fs a := by
  obtain ⟨b,m⟩ := h
  rcases net_mem m with g|g
  · obtain ⟨d,e,_⟩ := mem_belt.mp g
    exact ⟨_,_,cyclic_next e⟩
  obtain ⟨d,e,_⟩ := mem_belt.mp g
  exact ⟨_,_,cyclic_next (cyclic_next e)⟩

def Panel.activeThree (P : Panel G v x l f c) (j : K G v x l c) (fs : List (Face V))
    (σ : Bits G v x l c) :=
  ∃ a b z, P.liveGate j fs a ∧ P.liveGate j fs b ∧ P.liveGate j fs z ∧
    a ≠ b ∧ z ≠ a ∧ z ≠ b ∧ P.start σ a = P.start σ b ∧ P.start σ a = P.start σ z

theorem Panel.jump.three_active (h : P.jump j σ τ k k' a b)
    (mini : Surgery.minimum (cut G v) x fs) (fill : TriangleSpan (cut G v).edge)
    (t : P.tightRows) (out : P.outBC j)
    (m : P.liveGate j fs a) (n : P.liveGate j fs b) : P.activeThree j fs σ := by
  obtain ⟨z,e,f,_,g,r,s⟩ := h.traced mini fill t out m.seen n.seen
  exact ⟨a,b,z,m,n,g,(h.gates t out).1,e,f,r,s⟩

theorem Panel.moves.active_ends (h : P.moves j fs U)
    (mini : Surgery.minimum (cut G v) x fs) :
    P.liveGate j fs U.2.1 ∧ P.liveGate j fs U.2.2 :=
  ⟨⟨_,Int.ne_of_gt (h.live_edge mini)⟩,⟨_,Panel.current.turn_back (Int.ne_of_gt (h.live_edge mini))⟩⟩

theorem Panel.moves.active_three (h : P.moves j fs U)
    (mini : Surgery.minimum (cut G v) x fs) (fill : TriangleSpan (cut G v).edge)
    (t : P.tightRows) (out : P.outBC j) (σ : Bits G v x l c) : P.activeThree j fs σ := by
  obtain ⟨W,g⟩ := h.1.has_mate mini t out σ false
  have neg : ¬ ∀ τ k', P.mates j fs τ k' U W := fun p => h.2 ⟨W,p⟩
  simp only [not_forall] at neg
  obtain ⟨τ,k',n⟩ := neg
  obtain ⟨Z,b⟩ := h.1.has_mate mini t out τ k'
  have wz : W ≠ Z := fun e => n (e.symm ▸ b)
  have l := h.active_ends mini
  have r := (g.pass mini t out h).active_ends mini
  rcases g.change mini t out b wz with p|p
  · exact p.three_active mini fill t out l.1 r.2
  exact p.three_active mini fill t out l.2 r.1

end Xinghan.Joint
