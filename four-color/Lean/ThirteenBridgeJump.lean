import ThirteenBridgeThree

/-! 保留路径支撑与真正端点。不存在第三个同色接点时，两端的归属不能改变。 -/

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

open Xinghan.Joint.Shore Pulse Surgery Core Bridge

variable {k k' r₀ : Bool} {U W Z T : Face V} {M : V → Prop}

def Panel.jump (P : Panel G v x l f c) (j : K G v x l c)
    (σ τ : Bits G v x l c) (k k' : Bool) (a b : V) :=
  P.nearJ j a ∧ P.nearJ j b ∧ P.bank j σ k a b ∧ ¬P.bank j τ k' a b

theorem Panel.jump.gates (h : P.jump j σ τ k k' a b) (t : P.tightRows) (out : P.outBC j) :
    a ≠ b ∧ P.gateJ j a ∧ P.gateJ j b := by
  have n : a ≠ b := by
    intro e
    subst b
    exact h.2.2.2 (region.self _ _ h.1.1)
  exact ⟨n,h.1.to_gate t out n h.2.2.1,h.2.1.to_gate t out n.symm (region.symm h.2.2.1)⟩

theorem Panel.jump.every (h : P.jump j σ τ k k' a b) (t : P.tightRows) (out : P.outBC j)
    (agree : P.agreeNear j σ τ) :
    let i := P.axis σ k a
    P.start σ a = f (outerInk i) ∧ P.start σ b = f (outerInk i) ∧
    P.follows τ k' i (fun _ => True) a b ∧
    ∀ R, P.follows τ k' i R a b → P.splice j τ k' i R a b := by
  have p := h.1.outer out σ k
  have q := Panel.bank.end_color h.2.2.1 h.2.1 out
  have r := (h.1.agree agree).symm.trans p
  have s := (h.2.1.agree agree).symm.trans q
  exact ⟨p,q,P.paths_exist t h.1 h.2.1 r s k',
    fun _ => P.bank_splice t out agree p r h.2.2.1 h.2.2.2⟩

theorem Panel.jump.third (h : P.jump j σ τ k k' a b) (t : P.tightRows) (out : P.outBC j)
    (agree : P.agreeNear j σ τ) :
    ∃ z, z ≠ a ∧ z ≠ b ∧ P.gateJ j z ∧
      P.start σ a = P.start σ b ∧ P.start σ a = P.start σ z := by
  obtain ⟨p,q,g,r⟩ := h.every t out agree
  obtain ⟨z,l,n,_,m,k⟩ := (r _ g).gate out
  exact ⟨z,l,n,m,p.trans q.symm,p.trans ((m.1.agree agree).trans k).symm⟩
end Xinghan.Joint
