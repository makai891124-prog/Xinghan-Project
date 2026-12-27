import ThirteenSplitRing

/-! 真实改配给出一对断开的余边端点，它们在六圈上隔一点相邻。 -/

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

open Xinghan.Joint.Shore Pulse Surgery Core Bridge Interface Support Linkage Visible Hexagon Split

variable {k k' r₀ : Bool} {U W Z T : Face V} {M : V → Prop}


theorem Panel.moves.gap (h : P.moves j fs U) (mini : Surgery.minimum (cut G v) x fs)
    (t : P.tightRows) (out : P.outBC j) (σ : Bits G v x l c) (k : Bool) :
    ∃ a b τ k', P.liveGate j fs a ∧ P.liveGate j fs b ∧ P.jump j σ τ k k' a b := by
  obtain ⟨W,g⟩ := h.1.has_mate mini t out σ k
  have neg : ¬ ∀ τ k', P.mates j fs τ k' U W := fun p => h.2 ⟨W,p⟩
  simp only [not_forall] at neg
  obtain ⟨τ,k',n⟩ := neg
  obtain ⟨Z,b⟩ := h.1.has_mate mini t out τ k'
  have wz : W ≠ Z := fun e => n (e.symm ▸ b)
  have l := h.active_ends mini
  have r := (g.pass mini t out h).active_ends mini
  rcases g.change mini t out b wz with p|p
  · exact ⟨_,_,τ,k',l.1,r.2,p⟩
  exact ⟨_,_,τ,k',l.2,r.1,p⟩

theorem Panel.jump.reverse (p : P.jump j σ τ k k' a b) : P.jump j σ τ k k' b a :=
  ⟨p.2.1,p.1,region.symm p.2.2.1,fun h => p.2.2.2 (region.symm h)⟩

theorem Panel.jump.on_ring (g : P.jump j σ τ k k' a b)
    (t : P.tightRows) (o : P.outBC j)
    (q : Hexagon.six (Interface.trace fs (P.onBit j)) (P.axis σ k))
    (p : P.liveGate j fs a) (r : P.liveGate j fs b) :
    ∃ a b d e z u, Hexagon.ring (Interface.trace fs (P.onBit j)) a b d e z u ∧
      P.jump j σ τ k k' a d := by
  obtain ⟨_,m⟩ := p
  obtain ⟨l,n⟩ := Hexagon.outgoing q.even m
  obtain ⟨d,e,z,u,w⟩ := q.build_ring n
  have ba := g.2.2.1.ends.2
  have d₀ := q.two n w.2.2.1
  have z₀ := q.two w.2.2.2.1 w.2.2.2.2.1
  have t₁ : b ∈ [a,l,d,e,z,u] := w.only q.bound r
  have h := q.colors _ _ (Int.ne_of_gt n)
  have h₁ := q.two w.2.2.1 w.2.2.2.1
  have h₂ := q.two w.2.2.2.2.1 w.2.2.2.2.2.1
  have ab := (g.gates t o).1
  simp only [List.mem_cons,List.not_mem_nil] at t₁
  rcases (show b = d ∨ b = z by grind only) with rfl|rfl
  · exact ⟨_,_,_,_,_,_,w,g⟩
  exact ⟨_,_,_,_,_,_,w.rotate.rotate.rotate.rotate,g.reverse⟩

end Xinghan.Joint
