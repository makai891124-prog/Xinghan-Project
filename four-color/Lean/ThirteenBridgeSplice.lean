import ThirteenBridgeLayer

/-! 投影分裂后每一份路径支撑里都有第三个物理接点。 -/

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

def Panel.splice (P : Panel G v x l f c) (j : K G v x l c)
    (τ : Bits G v x l c) (k i : Bool) (M : V → Prop) (a b : V) :=
  ∃ z, z ≠ a ∧ z ≠ b ∧ meeting (joinedGraph G v x) M (P.onBit j)
    (P.start τ) (f (innerInk k i)) (f (outerInk i)) z

def Panel.follows (P : Panel G v x l f c)
    (τ : Bits G v x l c) (k i : Bool) (M : V → Prop) (a b : V) :=
  Walk (joinedGraph G v x).edge (Bridge.band M (P.start τ) (f (innerInk k i)) (f (outerInk i))) a b

theorem Panel.bank_splice (P : Panel G v x l f c) (t : P.tightRows)
    (out : P.outBC j) (agree : P.agreeNear j σ τ)
    (p : P.start σ a = f (outerInk r₀)) (r : P.start τ a = f (outerInk r₀))
    (g : P.bank j σ k a b) (n : ¬P.bank j τ k' a b)
    (path : P.follows τ k' r₀ M a b) : P.splice j τ k' r₀ M a b := by
  have u₀ := (Reduction.reverse_walk g).ends.1
  have ab : a ≠ b := fun e => n (e ▸ (region.self _ _ u₀))
  obtain ⟨ρ,off,inside⟩ := P.choose_control out σ τ k k' r₀
  have h := (P.joined_forest t τ).2.2.1
  have y := (P.joined_forest t ρ).2.2.2.2
  have shift := P.layer_shift k' r₀
  have ne : f (innerInk k' r₀) ≠ f (outerInk r₀) :=
    fun z => shift (congrArg Prod.fst z)
  apply meet_third ab h ne path (fun v => n (P.bank_of_two r v)) (fun _ => P.off_outer out)
  apply no_inner ab y h (P.layer_shift k r₀).symm ((off _ u₀).trans p) r _ inside
  · rintro i e ⟨z,on,iz⟩
    have m := P.off_outer out e
    rw [off _ m,agree _ m ⟨z,on,P.on_real on iz⟩,e]
  exact Fixed.stay_inside (g.two p) fun i w =>
    ⟨w.ends.1,by unfold Two; rw [off _ w.ends.1]; exact w.ends.2⟩
end Xinghan.Joint
