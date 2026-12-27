import ThirteenPathLine

/-! 分量上的一条边遇到大块的 BC 点时，检查同一份记录的两个方向。 -/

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

def Panel.mStep (Q : Panel G v x l f c') (m : K G v x l c') (a b : V) : Prop :=
  Q.onBit m a ∧ Q.onBit m b ∧ (cut G v).edge a b ∧
    ∃ d, (cut G v).edge b d ∧ (cut G v).edge d a

theorem Panel.m_step_symm (Q : Panel G v x l f c') (h : Q.mStep m a b) : Q.mStep m b a := by
  obtain ⟨s,t,e,d,u,w⟩ := h
  exact ⟨t,s,(cut G v).symm e,d,(cut G v).symm w,(cut G v).symm u⟩

theorem Panel.snap_eq (P : Panel G v x l f c) (e : P.start σ a = P.start τ a) :
    P.snap σ a = P.snap τ a := by
  simp only [snap,lastPart,part,e]

include line

theorem AdLine.force_D (h : Q.mStep m a b) (can : (P.frame a).b)
    (η : Bits G v x l c') : (P.snap (run.ι η) b).d := by
  obtain ⟨s,t,e,d,u,w⟩ := h
  obtain ⟨ρ,h⟩ := (Q.out_gate line.out s).1.1
  obtain ⟨τ,g⟩ := can
  obtain ⟨ξ,r,z,eq⟩ := line.recover run.h line.agree s (.inl ⟨τ,g⟩) ρ η τ b
  have m := run.crossing line.out s t (.inl ⟨τ,g⟩) e u w ξ
  have no : ¬ ((P.snap (run.ι ξ) b).a ∨ (P.snap (run.ι ξ) b).bc) := by
    intro p
    obtain ⟨p,q⟩ := m.from_B ((Q.snap_read _ _).2.1.mpr (r.trans h)) p
    have k₀ := (P.snap_read _ _).2.2.1.mp p
    have off : ¬P.onBit k a := fun on => line.switches on ξ
      (k₀.trans ((P.snap_read _ _).2.2.1.mp q).symm)
    exact (P.snap_single (run.ι ξ) a).2.2
      ⟨(P.snap_read _ _).2.1.mpr ((eq off).trans g),p⟩
  have ad := m.y.1.mpr (fun y => no (.inr y))
  rw [←P.snap_eq (z ((P.snap_ad _ _).mp ad))]
  exact ad.resolve_left (fun u => no (.inl u))

theorem AdLine.force_prev (h : Q.mStep m a b) (can : (P.frame a).c)
    (η : Bits G v x l c') : (P.snap (run.κ η) b).prevC := by
  obtain ⟨s,t,e,d,u,w⟩ := h
  obtain ⟨ρ,h⟩ := (Q.out_gate line.out s).1.2
  obtain ⟨τ,g⟩ := can
  obtain ⟨ξ,r,z,eq⟩ := line.recover run.k line.last_agree s (.inr ⟨τ,g⟩) ρ η τ b
  have m := run.crossing line.out s t (.inr ⟨τ,g⟩) e u w ξ
  have no : ¬ ((P.snap (run.κ ξ) b).prevA ∨ (P.snap (run.κ ξ) b).bc) := by
    intro p
    obtain ⟨p,q⟩ := m.from_C ((Q.snap_read _ _).2.2.1.mpr (r.trans h)) p
    have r₀ := (P.snap_read _ _).2.1.mp p
    have off : ¬P.onBit k a := fun on => line.switches on ξ
      (r₀.trans ((P.snap_read _ _).2.1.mp q).symm)
    exact (P.snap_single (run.κ ξ) a).2.2
      ⟨q,(P.snap_read _ _).2.2.1.mpr ((eq off).trans g)⟩
  have ad := m.s.1.mpr (fun y => no (.inr y))
  rw [←P.snap_eq (z ((P.snap_ad _ _).mp ad))]
  clear m
  simp only [Frame.prevA,Frame.prevC,Frame.ad] at no ad ⊢
  grind only
end Xinghan.Joint
