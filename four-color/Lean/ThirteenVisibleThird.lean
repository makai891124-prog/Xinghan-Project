import ThirteenVisibleTable

/-! 保持旧行与端点，用一份中间实现同时对齐所有外邻点的相对颜色。 -/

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


theorem Panel.same_of_agree (P : Panel G v x l f c) (h : P.agreeNear j σ τ) :
    P.sameClasses j σ τ := by
  intro a b m n
  rw [m.agree h,n.agree h]

theorem Panel.jump.normalize (h : P.jump j σ τ k k' a b)
    (fill : TriangleSpan (cut G v).edge) (t : P.tightRows) (out : P.outBC j) :
    ∃ ρ k₀, P.jump j σ ρ k k₀ a b ∧ P.sameClasses j σ ρ := by
  by_cases eq : P.start σ a = P.start τ a
  · exact ⟨_,_,h.keep fill eq,P.same_of_agree (P.copy_agrees _ _ _)⟩
  by_cases n : P.allFreeNear j
  · have e := P.ad_alt (h.1.ad out) (P.reversed σ (h.1.ad out) (n a h.1)) eq
    exact ⟨_,k',⟨h.1,h.2.1,h.2.2.1,fun g => h.2.2.2 ((P.copy_bank fill h.1 e).mp g)⟩,
      P.reverse_classes out n σ τ⟩
  have free := fun d => h.1.outer_free (b := d) fill t n eq
  have m : P.jump j σ (P.reverseAD τ) k (!k') a b :=
    ⟨h.1,h.2.1,h.2.2.1,fun r => h.2.2.2 (P.reverse_bank free r)⟩
  have e := P.reversed τ (h.1.ad out) (free a (.start h.1.1))
  have r := P.ad_alt (h.1.ad out) (Ne.symm eq) e
  exact ⟨_,_,m.keep fill r,P.same_of_agree (P.copy_agrees _ _ _)⟩

theorem Panel.jump.traced (h : P.jump j σ τ k k' a b)
    (mini : Surgery.minimum (cut G v) x fs) (fill : TriangleSpan (cut G v).edge)
    (t : P.tightRows) (out : P.outBC j) (m : Seen fs a) (n : Seen fs b) :
    ∃ z, z ≠ a ∧ z ≠ b ∧ P.tableGate j fs z ∧ P.liveGate j fs z ∧
      P.start σ a = P.start σ b ∧ P.start σ a = P.start σ z := by
  obtain ⟨ρ,k₀,r,q⟩ := h.normalize fill t out
  obtain ⟨z,e,f,g,u⟩ := (r.visible mini t out q m n).on_table mini t out
  have y := g.active mini t out
  have w := (q _ _ h.1 (y.gate mini out).1).mpr ((h.1.outer out ρ k₀).trans u.symm)
  exact ⟨z,e,f,g,y,(h.1.outer out σ k).trans
    (Panel.bank.end_color h.2.2.1 h.2.1 out).symm,w⟩

end Xinghan.Joint
