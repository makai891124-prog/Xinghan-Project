import ThirteenInterfaceOther

/-! 若存在改配，每行都有五个不同的真实交接点，其中三个同色、两个异于前三个。 -/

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

def Panel.fiveGates (P : Panel G v x l f c) (j : K G v x l c)
    (σ : Bits G v x l c) :=
  ∃ a b z d e, [a,b,z,d,e].Nodup ∧ (∀ i ∈ [a,b,z,d,e], P.gateJ j i) ∧
    P.start σ a = P.start σ b ∧ P.start σ a = P.start σ z ∧
    P.start σ d = P.start σ e ∧ P.start σ a ≠ P.start σ d

theorem Panel.moves.five (h : P.moves j fs U)
    (mini : Surgery.minimum (cut G v) x fs) (fill : TriangleSpan (cut G v).edge)
    (t : P.tightRows) (out : P.outBC j) (σ : Bits G v x l c) :
    P.fiveGates j σ := by
  obtain ⟨a,b,z,p,q,r,n,m,g,i,w⟩ := h.wide_every mini fill t out σ
  obtain ⟨d,e,l,y,ne,f,k⟩ := Panel.current.two_off mini out (h.live_edge mini) σ p.1
  have same : P.start σ d = P.start σ e := by
    have := P.ad_two (p.1.ad out) σ
    have := P.ad_two (l.1.ad out) σ
    have := P.ad_two (y.1.ad out) σ
    grind only
  refine ⟨a,b,z,d,e,?_,?_,i,w,same,f.symm⟩
  · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]
    grind only
  intro u a₀
  simp only [List.mem_cons,List.not_mem_nil] at a₀
  grind only

def Panel.fourGates (P : Panel G v x l f c) (j : K G v x l c) :=
  ∃ a b d e, ∀ z, P.gateJ j z → z = a ∨ z = b ∨ z = d ∨ z = e

theorem Panel.fiveGates.large (f : P.fiveGates j σ) : ¬P.fourGates j := by
  obtain ⟨a,b,z,d,e,nd,g,_⟩ := f
  rintro ⟨r,s,t,u,h⟩
  have p : [a,b,z,d,e] ⊆ [r,s,t,u] := fun x m => by
    have := h x (g x m)
    simp only [List.mem_cons,List.not_mem_nil]
    grind only
  exact Nat.not_succ_le_self 4 (nd.length_le_of_subset p)
end Xinghan.Joint
