import ThirteenInterfaceCurrent

/-! 非零边任一端的另一个邻接点也是真实交接点，且颜色相反。 -/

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

theorem Panel.current.other (mini : Surgery.minimum (cut G v) x fs) (out : P.outBC j)
    (h : P.current j fs a b ≠ 0) :
    ∃ z, z ≠ b ∧ P.gateJ j z ∧ (cut G v).edge a z ∧ P.current j fs a z ≠ 0 := by
  obtain ⟨z,n,p⟩ := another_edge mini.1 (P.control_off j) h
  by_cases k : 0 < P.current j fs a z
  · obtain ⟨e,_,r⟩ := Panel.current.gates mini out k
    exact ⟨z,n,r,e,p⟩
  have e := flow_skew (Interface.trace fs (P.onBit j)) z a
  unfold current at k
  obtain ⟨f,r,_⟩ := Panel.current.gates (a := z) (b := a) mini out
    (by unfold current; omega)
  exact ⟨z,n,r,(cut G v).symm f,p⟩

theorem Panel.current.two_off (mini : Surgery.minimum (cut G v) x fs) (out : P.outBC j)
    (p : 0 < P.current j fs a b) (σ : Bits G v x l c) (m : P.nearJ j z) :
    ∃ d e, P.gateJ j d ∧ P.gateJ j e ∧ d ≠ e ∧ P.start σ d ≠ P.start σ z ∧
      P.start σ e ≠ P.start σ z := by
  obtain ⟨ab,left,r⟩ := Panel.current.gates mini out p
  have good := (valid (pin := lanePin x l) P.proper σ).1
  have f : P.start σ a ≠ P.start σ b := good _ _ ab
  by_cases h : P.start σ a = P.start σ z
  · obtain ⟨e,n,t,ae,_⟩ := Panel.current.other mini out (Int.ne_of_gt p)
    have u : P.start σ a ≠ P.start σ e := good _ _ ae
    exact ⟨e,b,t,r,n,by grind only,by grind only⟩
  have k : P.start σ b = P.start σ z := by
    have := P.ad_two (left.1.ad out) σ
    have := P.ad_two (r.1.ad out) σ
    have := P.ad_two (m.ad out) σ
    grind only
  have g : P.current j fs b a ≠ 0 := by
    unfold current at *
    have := flow_skew (Interface.trace fs (P.onBit j)) b a
    omega
  obtain ⟨e,n,t,be,_⟩ := Panel.current.other mini out g
  have v : P.start σ b ≠ P.start σ e := good _ _ be
  exact ⟨e,a,t,left,n,by grind only,h⟩
end Xinghan.Joint
