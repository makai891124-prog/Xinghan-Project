import ThirteenBridgeMeet

/-! 只调整控制位一次。分量上所有 BC 点同时对准所需的颜色，分量外的读数不动。 -/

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

theorem Panel.choose_control (P : Panel G v x l f c) (out : P.outBC j)
    (σ τ : Bits G v x l c) (k k' i : Bool) :
    ∃ ρ, (∀ z, ¬P.onBit j z → P.start ρ z = P.start σ z) ∧
      ∀ z, P.start τ z = f (innerInk k' i) → P.onBit j z → P.start ρ z = f (innerInk k i) := by
  let ξ := if k = k' then τ j else !(τ j)
  let ρ := ReturnOrder.set j ξ σ
  have eq : ρ j = ξ := ReturnOrder.set_at _ _ _
  refine ⟨ρ,?_,?_⟩
  · intro z h
    cases a : tag (cut G v).edge (lanePin x l) c z with
    | none => simp [start,realize,a,BitFiber.read]
    | some w =>
      have n : w ≠ j := fun e => h (e ▸ a)
      exact (P.at_tag a ρ σ).mpr (ReturnOrder.set_off _ _ n)
  intro z col on
  by_cases same : k = k'
  · have r := (P.at_tag on ρ τ).mpr (by rw [eq]; simp [ξ,same])
    rw [r,col,same]
  have diff : P.start ρ z ≠ P.start τ z :=
    mt (P.at_tag on ρ τ).mp (by rw [eq]; simp [ξ,same])
  have g := P.bc_two (P.frame_bc.mp (out _ on).1) ρ
  cases k <;> cases k' <;> cases i <;> simp only [innerInk] at col ⊢ <;> grind only

def Panel.agreeNear (P : Panel G v x l f c) (j : K G v x l c)
    (σ τ : Bits G v x l c) :=
  ∀ a, ¬P.onBit j a → (∃ z, P.onBit j z ∧ (cut G v).edge a z) → P.start σ a = P.start τ a

theorem Panel.agreeNear.symm (h : P.agreeNear j σ τ) : P.agreeNear j τ σ :=
  fun _ m n => (h _ m n).symm

theorem Panel.on_real (P : Panel G v x l f c) (on : P.onBit j u)
    (e : (joinedGraph G v x).edge a u) : (cut G v).edge a u := by
  rcases e with g|⟨_,⟨_,rfl⟩|⟨_,rfl⟩⟩
  · exact g
  · exact (P.control_off j s on).elim
  exact (P.control_off j p on).elim
end Xinghan.Joint
