import ThirteenInterfaceExchange

/-! 交换整片区域的两侧，只保留等价关系。固定边界时的第三个接点。 -/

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

theorem Panel.reverse_bank (P : Panel G v x l f c)
    (free : ∀ b, P.exterior j a b → tag (cut G v).edge (lanePin x l) c b ≠ none)
    (m : P.bank j (P.reverseAD τ) (!k') a b) : P.bank j τ k' a b := by
  refine Fixed.stay_inside m fun i w => ⟨w.ends.1,?_⟩
  have g : P.exterior j a i := Fixed.stay_inside w fun _ q => q.ends.1
  have e := w.ends.2
  rw [P.reversed_pair (free i g),P.reversed_pair (free a (.start (Reduction.reverse_walk m).ends.1))] at e
  simpa only [Bool.not_not] using congrArg Bool.not e

theorem Panel.jump.pinned (h : P.jump j σ τ k k' a b)
    (fill : TriangleSpan (cut G v).edge) (t : P.tightRows) (out : P.outBC j)
    (n : ¬P.allFreeNear j) (diff : P.start σ a ≠ P.start τ a) : ¬P.narrowGates j σ := by
  have free := fun d => h.1.outer_free (b := d) fill t n diff
  have m : P.jump j σ (P.reverseAD τ) k (!k') a b :=
    ⟨h.1,h.2.1,h.2.2.1,fun r => h.2.2.2 (P.reverse_bank free r)⟩
  have e := P.reversed τ (h.1.ad out) (free a (.start h.1.1))
  have eq := P.ad_alt (h.1.ad out) (Ne.symm diff) e
  exact (m.keep fill eq).wide t out (P.copy_agrees _ _ _)

theorem Panel.jump.unrestricted (h : P.jump j σ τ k k' a b)
    (fill : TriangleSpan (cut G v).edge) (t : P.tightRows) (out : P.outBC j) :
    ¬P.narrowGates j σ := by
  by_cases eq : P.start σ a = P.start τ a
  · exact (h.keep fill eq).wide t out (P.copy_agrees _ _ _)
  by_cases n : P.allFreeNear j
  · exact h.free fill t out n eq
  exact h.pinned fill t out n eq
end Xinghan.Joint
