import ThirteenSplitInside

/-! 六条余边发生改配时，全部行同时服从同一对二选一关系及两种分组的内路约束。 -/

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


def Panel.switched (P : Panel G v x l f c) (j : K G v x l c) (fs : List (Face V)) :=
  ∃ a b d e z u, P.binaryRing j fs a b d e z u ∧ P.binaryTriple j e u b ∧
    (∀ x y, 0 < P.current j fs x y ↔ (x,y) ∈ Hexagon.order a b d e z u) ∧
    (∀ σ k, P.bank j σ k e u ↔ P.bank j σ k a d) ∧
    ∀ σ, ∃ i, ∀ k, P.innerWay j (Seen fs) σ k i a z ∧
      P.innerWay j (Seen fs) σ k (!i) e b

theorem Panel.moves.switched (h : P.moves j fs U)
    (mini : Surgery.minimum (cut G v) x fs) (fill : TriangleSpan (cut G v).edge)
    (t : P.tightRows) (o : P.outBC j)
    (bound : Hexagon.small (Interface.trace fs (P.onBit j)) ∨
      Hexagon.few (Interface.trace fs (P.onBit j))) : P.switched j fs := by
  have b := bound.elim id (Hexagon.few.small_bound (P.trace_balanced _ mini.1))
  have six := fun σ => (h.active_three mini fill t o σ).six mini o
  obtain ⟨a,l,d,e,z,u,g⟩ := h.binary mini fill t o b
  have q := (six (fun _ => false)).net false mini o b
  exact ⟨a,l,d,e,z,u,g,g.other mini t o six b,g.1.table q,
    fun σ k => (g.sync mini t o six b σ k).2.1,g.paths mini fill t o six b⟩

def Panel.binaryBC (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (R : Panel G v x l f c'') (fs : List (Face V)) :=
  P.ringBC Q R fs ∧ ∀ j, P.outBC j →
    Hexagon.small (Interface.trace fs (P.onBit j)) ∨
    Hexagon.few (Interface.trace fs (P.onBit j)) → P.allFixed j fs ∨ P.switched j fs

theorem Panel.binary_of_ring (mini : Surgery.minimum (cut G v) x fs)
    (fill : TriangleSpan (cut G v).edge) (m : P.ringBC Q R fs) : P.binaryBC Q R fs := by
  refine ⟨m,?_⟩
  intro j o b
  apply or_iff_not_imp_left.mpr
  intro n
  unfold allFixed at n
  obtain ⟨U,w⟩ := not_forall.mp n
  have h : P.moves j fs U := Classical.not_imp.mp w
  exact h.switched mini fill m.1.1.1.1.1.1.1.2.1 o b

theorem Trio.three_binary (h : Trio P Q R) (bad : ¬DoubleUse G v)
    (surf : Surface (cut G v).edge x fs) (fill : TriangleSpan (cut G v).edge) :
    ∃ ts, Surgery.minimum (cut G v) x ts ∧
      (P.binaryBC Q R ts ∨ Q.binaryBC R P ts ∨ R.binaryBC P Q ts) := by
  obtain ⟨ts,mini,e⟩ := h.three_ring bad surf fill
  refine ⟨ts,mini,?_⟩
  exact e.imp (Panel.binary_of_ring mini fill)
    (Or.imp (Panel.binary_of_ring mini fill) (Panel.binary_of_ring mini fill))

end Xinghan.Joint
