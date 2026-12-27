import ThirteenInnerAnti

/-! 不同面的中间位不能分别指定。两枚独立的自由位不可能读出同一个去向位。 -/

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


variable {n : K G v x l c'} {δ ε : Bool}

variable (run : AdRun P Q j p₀ q₀)


theorem AdRun.unique_middle (u : run.anti k m β γ) (w : run.anti k n δ ε) : m = n := by
  apply byContradiction
  intro ne
  let a : Bits G v x l c' := fun _ => β
  let b := toggleAt m a
  have x := (u a).1.mp (show a m = β from rfl)
  have y : run.ι b k ≠ γ := by
    intro eq
    have t := (u b).1.mpr eq
    rw [show b m = !β from ReturnOrder.set_at _ _ _] at t
    exact (Bool.not_eq_self _).mp t
  have e : b n = a n := ReturnOrder.set_off _ _ (Ne.symm ne)
  have t := (w b).1
  rw [e,(w a).1] at t
  by_cases h : γ = ε
  · exact y ((t.mp (x.trans h)).trans h.symm)
  have p := Bool.eq_not_of_ne (Ne.symm h)
  have q := Bool.eq_not_of_ne y
  exact h (x.symm.trans (t.mpr (q.trans p.symm)))

theorem AdRun.one_middle (wall : P.wallBC j k) (surf : Surface (cut G v).edge x fs) :
    ∃ m β γ, Q.outBC m ∧ run.anti k m β γ ∧
      ∀ a b d, P.innerFace Q j k fs a b d → Q.onBit m d := by
  obtain ⟨m,β,γ,out,u,_⟩ := run.transfer_bit wall surf
  refine ⟨m,β,γ,out,u,?_⟩
  intro a b d h
  obtain ⟨n,t⟩ := Q.mobile_tag (run.inside_gate wall surf h).1
  obtain ⟨_,_,y⟩ := run.anti_of_face wall surf h t
  rw [run.unique_middle u y]
  exact t

theorem AdRun.site_flip (wall : P.wallBC j k) (surf : Surface (cut G v).edge x fs)
    (on : P.onBit k a) (η : Bits G v x l c') :
    P.start (run.ι η) a ≠ P.start (run.κ η) a := by
  rw [Ne,P.at_tag on,run.wall_flip wall surf η]
  exact Ne.symm (Bool.not_eq_self _).mp
end Xinghan.Joint
