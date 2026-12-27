import ThirteenInnerHalf

/-! 让 K 内的 A 到 D 读数也通过两条侧边传递。 -/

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



noncomputable def Panel.onlyA (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (δ : Int) (a : V) :=
  (Q.frame a).testA (P.markB a) δ

noncomputable def Panel.countAD (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (δ : Int) (a b : V) :=
  (Q.frame a).testAD (Q.frame b) (P.markB a) (P.markB b) δ

noncomputable def Panel.insideCharge (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (δ : Int)
    (j k : K G v x l c) (t : Face V) :=
  if P.onBit k t.1 ∧ P.onBit k t.2.1 ∧ P.inward j t.2.2 then P.countAD Q δ t.2.1 t.1 else 0

noncomputable def Panel.carry (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (δ : Int)
    (j k : K G v x l c) (a b : V) :=
  (if P.onBit k a ∧ P.onBit k b then P.countAD Q δ a b else 0) +
  (if P.onBit k a ∧ ¬P.onBit k b ∧ ¬P.inward j b then P.onlyA Q δ a else 0) -
  (if P.onBit k b ∧ ¬P.onBit k a ∧ ¬P.inward j a then P.onlyA Q δ b else 0)

theorem Panel.carry_skew (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (δ : Int)
    (j k : K G v x l c) (a b : V) :
    P.carry Q δ j k a b = -P.carry Q δ j k b a := by
  have t : P.countAD Q δ a b = -P.countAD Q δ b a := Frame.test_skew _ _ _ _ _
  unfold carry
  grind only

noncomputable def Panel.surplus (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (δ : Int)
    (j k : K G v x l c) (u : Face V) :=
  P.flagWeight j k (P.sideStep Q δ) u - P.insideCharge Q δ j k u

variable (run : AdRun P Q j p₀ q₀)


include run in
theorem AdRun.free_AD_zero (δ : Int) (ab : (cut G v).edge a b) (bd : (cut G v).edge b d)
    (da : (cut G v).edge d a) (m : P.loosePair a b)
    (off : ¬P.onBit j d) (h : (P.frame d).freeAD) :
    P.countAD Q δ a b + (P.onlyA Q δ b - P.onlyA Q δ a) = 0 := by
  have u := P.loose_off run.relation m.1
  have z := P.loose_off run.relation m.2
  have t := run.triangle (θ := false) u z off ab bd da
  rw [run.view_off u,run.view_off z,run.view_off off] at t
  exact Frame.free_shift (ViewPair.free_third t m.1 m.2 h)
    (ViewPair.free_third (ViewPair.symm t) m.2 m.1 h) _ _ _

end Xinghan.Joint
