import ThirteenInnerSignal

/-! 一个中间自由 BC 位，精确对应大块里方向相反的两半。 -/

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


variable {k : K G v x l c} {y : Joined V} {ts : List (Joined V)}

variable {m : K G v x l c'} {β γ : Bool}


variable (run : AdRun P Q j p₀ q₀)


def AdRun.anti (k : K G v x l c) (m : K G v x l c') (β γ : Bool) : Prop :=
  ∀ η, (η m = β ↔ run.ι η k = γ) ∧ (η m ≠ β ↔ run.κ η k = γ)

theorem AdRun.anti_of_face (wall : P.wallBC j k) (surf : Surface (cut G v).edge x fs)
    (h : P.innerFace Q j k fs a b d) (tagged : Q.onBit m d) :
    ∃ β γ, run.anti k m β γ := by
  obtain ⟨u,z,ne,⟨s,us⟩,⟨t,zt⟩,p,q⟩ := run.signal wall surf h
  have diff : s m ≠ t m := fun e => ne (Q.chart.separate
    (us.symm.trans (((Q.at_tag tagged _ _).mpr e).trans zt)))
  have same := p _ us
  have l := h.2.1
  have left := P.bit_iff run.injections.1 run.h wall.1
    (m := m) (b := s m) (d := run.ι s k)
    (fun η e => (P.at_tag l _ _).mp ((p η (((Q.at_tag tagged _ _).mpr e).trans us)).trans same.symm))
  have right := P.bit_iff run.injections.2 run.k wall.1
    (m := m) (b := t m) (d := run.ι s k)
    (fun η e => (P.at_tag l _ _).mp ((q η (((Q.at_tag tagged _ _).mpr e).trans zt)).trans same.symm))
  refine ⟨s m,run.ι s k,fun η => ⟨left η,?_⟩⟩
  rw [←right]
  exact ⟨fun e => (Bool.eq_not_of_ne e).trans (Bool.eq_not_of_ne (Ne.symm diff)).symm,
    fun e g => diff (g.symm.trans e)⟩

theorem AdRun.flip_of_anti (h : run.anti k m β γ) (η) :
    run.κ η k = !(run.ι η k) := by
  obtain ⟨a,b⟩ := h η
  apply Bool.eq_not_of_ne
  intro e
  rw [e] at b
  exact iff_not_self (a.trans b.symm)

theorem AdRun.transfer_bit (wall : P.wallBC j k) (surf : Surface (cut G v).edge x fs) :
    ∃ m β γ, Q.outBC m ∧ run.anti k m β γ ∧
      ∃ a b d, P.innerFace Q j k fs a b d ∧ Q.onBit m d := by
  obtain ⟨a,b,d,h⟩ := run.some_inner wall surf
  have g := run.inside_gate wall surf h
  obtain ⟨m,t⟩ := Q.mobile_tag g.1
  obtain ⟨β,γ,s⟩ := run.anti_of_face wall surf h t
  exact ⟨m,β,γ,Q.out_of_one t (.inl g.1.1) g.2,s,a,b,d,h,t⟩

theorem AdRun.wall_flip (wall : P.wallBC j k) (surf : Surface (cut G v).edge x fs) :
    ∀ η, run.κ η k = !(run.ι η k) := by
  obtain ⟨_,_,_,_,h,_⟩ := run.transfer_bit wall surf
  exact run.flip_of_anti h
end Xinghan.Joint
