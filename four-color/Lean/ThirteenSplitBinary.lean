import ThirteenSplitGap

/-! 用一个固定的起点记录所有实现的两种选择。 -/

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


def Panel.binaryTriple (P : Panel G v x l f c) (j : K G v x l c) (a d z : V) :=
  P.barred j z a ∧ P.openPair j a d ∧ P.openPair j d z ∧
    ∀ σ k, P.bank j σ k a d ↔ ¬P.bank j σ k d z

def Panel.binaryRing (P : Panel G v x l f c) (j : K G v x l c) (fs : List (Face V))
    (a b d e z u : V) :=
  Hexagon.ring (Interface.trace fs (P.onBit j)) a b d e z u ∧ P.binaryTriple j a d z

theorem Panel.moves.binary (h : P.moves j fs U)
    (mini : Surgery.minimum (cut G v) x fs) (fill : TriangleSpan (cut G v).edge)
    (t : P.tightRows) (o : P.outBC j)
    (bnd : Hexagon.small (Interface.trace fs (P.onBit j))) :
    ∃ a b d e z u, P.binaryRing j fs a b d e z u := by
  have six := fun σ => (h.active_three mini fill t o σ).six mini o
  let σ : Bits G v x l c := fun _ => false
  obtain ⟨x,y,τ,k',p,r,g⟩ := h.gap mini t o σ false
  obtain ⟨a,b,d,e,z,u,w,n⟩ := g.on_ring t o ((six σ).net false mini o bnd) p r
  have tri := P.ring_triad mini o six bnd w
  have v : P.openPair j a d := ⟨σ,false,n.2.2.1⟩
  rcases tri.two_options mini fill t o (n.gates t o).1 v n.2.2.2 with
    ⟨f,q,l⟩|⟨f,q,l⟩
  · exact ⟨a,b,d,e,z,u,w,f,v,q,l⟩
  exact ⟨z,u,a,b,d,e,w.rotate.rotate.rotate.rotate,f,q,v,
    fun δ k => by rw [l]; simp⟩

end Xinghan.Joint
