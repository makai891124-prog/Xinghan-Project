import ThirteenPathReturn

/-! 控制位回到原向以后，中间行的分量也逐行翻向。 -/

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

variable {run : AdRun P Q j p₀ q₀} (line : AdLine run k m)
variable {η ρ : Bits G v x l c'}

theorem AdRun.further (run : AdRun P Q j p₀ q₀)
    (eq : p₀ = q₀) (η : Bits G v x l c') :
    ∃ ρ, run.ι ρ = run.κ η ∧ P.half (run.κ η) = Q.start ρ := by
  obtain ⟨ρ,h⟩ := (run.h (run.κ η)).mp ((P.row_eq run.k η).trans eq.symm)
  exact ⟨ρ,h,h ▸ run.go.1 ρ⟩

include line

theorem AdLine.next_flip (eq : p₀ = q₀) : Q.allFlip m := by
  intro η
  obtain ⟨ρ,h,s⟩ := run.further eq η
  have n : ρ m ≠ η m := by
    intro t
    have g := (line.agree ρ η).mpr t
    rw [h,line.change] at g
    exact (Bool.not_eq_self _).mp g
  refine ⟨ρ,?_,Bool.eq_not_of_ne n⟩
  rw [show Q.half η = P.start (run.κ η) from run.go.2.1 η]
  exact s

theorem AdLine.enter (eq : p₀ = q₀) (h : Q.mStep m a b) (bc : (P.frame a).bc) :
    (P.frame b).anchoredAD := by
  have no (on : P.onBit j b) : False := by
    have mob := P.next_mobile line.wall on bc h.2.2.1
    have t := (run.relation _ on).2.mp eq
    rcases line.mobile_inside h mob with u|u
    · exact u.2 t
    exact P.anchor_off u.1 on
  rcases line.neighbor_ad h bc with (u|u)|(u|u)
  · exact (no u.1).elim
  · exact u.1
  · exact (no u.1).elim
  exact u.1

end Xinghan.Joint
