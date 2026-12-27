import ThirteenAdCommon

/-! 同一自由 BC 分量两侧的两个单位。选取反读后在外侧的一行，统一有向符号。 -/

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

def Panel.focus (P : Panel G v x l f c) (j : K G v x l c) (d : V) :=
  (P.onBit j d ∧ P.rSide d) ∨ ((P.frame d).anchoredAD ∧ ¬P.rSide d)

def Panel.track (P : Panel G v x l f c) (j k : K G v x l c) (e : Face V) :=
  P.onBit k e.1 ∧ P.onBit k e.2.1 ∧ P.focus j e.2.2

noncomputable def Panel.pulse (Q : Panel G v x l f c') (a b : V) : Int :=
  (Q.frame a).gradient (Q.frame b)

noncomputable def Panel.flagWeight (P : Panel G v x l f c) (j k : K G v x l c)
    (W : V → V → Int) (e : Face V) : Int :=
  if P.track j k e then W e.1 e.2.1 else 0

noncomputable def Panel.joinWeight (P : Panel G v x l f c) (j k : K G v x l c)
    (W : V → V → Int) (y : Joined V) : Int :=
  P.flagWeight j k W (y.src,y.dst,y.left) + P.flagWeight j k W (y.dst,y.src,y.right)

theorem Panel.pulse_skew (Q : Panel G v x l f c') (a b : V) :
    Q.pulse a b = -Q.pulse b a := by
  unfold pulse Frame.gradient
  omega

theorem Panel.local_mix (P : Panel G v x l f c)
    (ab : (cut G v).edge a b) (bd : (cut G v).edge b d) (da : (cut G v).edge d a)
    (m : P.loosePair a b) : (P.frame d).ad ∧ (P.rSide a ↔ P.rSide d) := by
  have ad := ((P.frame_mixed ab bd da).1.resolve_left
    (Frame.mobile_not_ad m.1 (P.frame_good a))).resolve_left
    (Frame.mobile_not_ad m.2 (P.frame_good b))
  exact ⟨ad,(P.frame_link ((cut G v).symm da)).2.2 (.inr m.1) (.inl ad)⟩

variable (run : AdRun P Q j p₀ q₀)


theorem AdRun.adjusted
    (ab : (cut G v).edge a b) (bd : (cut G v).edge b d) (da : (cut G v).edge d a)
    (m : P.loosePair a b) (left : P.onBit k a) (right : P.onBit k b) :
    P.flagWeight j k Q.pulse (a,b,d) =
    run.signedOpposite (a,b,d) - (if P.rSide a then 0 else run.jump a b) := by
  obtain ⟨ad,side⟩ := P.local_mix ab bd da m
  have turn := run.gradient ab m
  simp only [Panel.flagWeight,Panel.track,left,right,true_and,Panel.pulse,signedOpposite,
    Panel.focus,←side]
  by_cases h : P.rSide a
  · simp [h] at turn ⊢
    rw [turn]
  simp [h] at turn ⊢
  by_cases pin : (P.frame d).anchoredAD
  · simp [pin,P.anchor_off (j := j) pin,turn]
  by_cases hit : P.onBit j d
  · simp [pin,hit]
  have free : (P.frame d).a ∧ (P.frame d).d :=
    byContradiction fun no => pin ⟨ad,no⟩
  simp [pin,hit,run.free_zero ab bd da m hit free]

end Xinghan.Joint
