import ThirteenSplitInvariant

/-! 保留一条外部连接，同时对齐它与任意给定行的相对颜色。 -/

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


theorem Panel.bank.reversed (g : P.bank j σ k a b)
    (free : ∀ b, P.exterior j a b → tag (cut G v).edge (lanePin x l) c b ≠ none) :
    P.bank j (P.reverseAD σ) (!k) a b := by
  refine Fixed.stay_inside g fun i w => ⟨w.ends.1,?_⟩
  have p : P.exterior j a i := Fixed.stay_inside w fun _ q => q.ends.1
  rw [P.reversed_pair (free i p),P.reversed_pair (free a (.start (Reduction.reverse_walk g).ends.1)),
    w.ends.2]

theorem Panel.sameClasses.symm (h : P.sameClasses j σ τ) : P.sameClasses j τ σ :=
  fun a b p q => (h a b p q).symm

theorem Panel.bank.align (g : P.bank j σ k a b)
    (fill : TriangleSpan (cut G v).edge) (t : P.tightRows) (o : P.outBC j)
    (h : P.nearJ j a) (τ : Bits G v x l c) :
    ∃ ρ k₀, P.bank j ρ k₀ a b ∧ P.sameClasses j ρ τ := by
  by_cases e : P.start τ a = P.start σ a
  · exact ⟨_,k,(P.copy_bank fill h e).mpr g,
      (P.same_of_agree (P.copy_agrees j τ σ)).symm⟩
  by_cases n : P.allFreeNear j
  · have l := P.ad_alt (h.ad o) (P.reversed τ (h.ad o) (n _ h)) e
    exact ⟨_,k,(P.copy_bank fill h l).mpr g,(P.reverse_classes o n τ σ).symm⟩
  have free := fun d => h.outer_free (b := d) fill t n e
  have m := g.reversed free
  have y := P.reversed σ (h.ad o) (free a (.start h.1))
  have l := P.ad_alt (h.ad o) (Ne.symm e) y
  exact ⟨_,!k,(P.copy_bank fill h l).mpr m,
    (P.same_of_agree (P.copy_agrees j τ _)).symm⟩

end Xinghan.Joint
