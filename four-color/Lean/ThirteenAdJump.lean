import ThirteenAdSwitch

/-! 边的两种读数之差，符号按原侧减去翻读侧。 -/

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


def Panel.loosePair (P : Panel G v x l f c) (a b : V) :=
  (P.frame a).mobileBC ∧ (P.frame b).mobileBC

theorem Panel.loose_opposite (P : Panel G v x l f c) (e : (cut G v).edge a b)
    (m : (P.frame a).mobileBC) (r : (P.frame b).bc) : (P.frame b).mobileBC := by
  have s : (P.frame a).bc := .inl m.1
  have t := (P.frame_link e).2.1 s r
  exact ⟨t.2.mp m.2,t.1.mp m.1⟩

theorem Panel.loose_side (P : Panel G v x l f c) (e : (cut G v).edge a b)
    (m : P.loosePair a b) : (P.frame a).side ↔ (P.frame b).side :=
  (P.frame_link e).2.2 (.inr m.1) (.inr m.2)

theorem Panel.loose_off (P : Panel G v x l f c) (rel : P.adSign j p₀ q₀)
    (a₁ : (P.frame a).mobileBC) : ¬P.onBit j a :=
  fun m => Frame.mobile_not_ad a₁ (P.frame_good a) (rel a m).1

variable (run : AdRun P Q j p₀ q₀)


noncomputable def AdRun.jump (a b : V) : Int :=
  if P.loosePair a b then run.edge false a b - run.edge true a b else 0

theorem AdRun.jump_skew (a b : V) : run.jump a b = -run.jump b a := by
  have h := run.skew false a b
  have k := run.skew true a b
  unfold jump Panel.loosePair
  rw [and_comm]
  split <;> omega

theorem AdRun.view_both (m : ¬ P.onBit j a) (θ : Bool) :
    run.view θ a = (P.see Q a).relabel θ := by
  unfold view
  rw [P.row_off run.h m]
  rfl

theorem AdRun.jump_on_bc (ab : (cut G v).edge a b) (ha : (P.frame a).bc)
    (hb : (P.frame b).bc) : run.jump a b = run.edge false a b - run.edge true a b := by
  unfold jump
  split
  · rfl
  next no =>
    have fa : ¬ (P.frame a).mobileBC := fun m => no ⟨m,P.loose_opposite ab m hb⟩
    have fb : ¬ (P.frame b).mobileBC := fun n => no ⟨P.loose_opposite ((cut G v).symm ab) n ha,n⟩
    have sa : ¬P.onBit j a := fun on => (P.frame_good a).mp (run.relation _ on).1 ha
    have sb : ¬P.onBit j b := fun on => (P.frame_good b).mp (run.relation _ on).1 hb
    have u := ViewPair.still_cross (x := P.see Q a) (y := P.see Q b)
      (P.frame_good a) (P.frame_good b) ha hb fa (P.frame_link ab)
    have v := ViewPair.still_cross (x := P.see Q b) (y := P.see Q a)
      (P.frame_good b) (P.frame_good a) hb ha fb (P.frame_link ((cut G v).symm ab))
    simp only [edge,run.view_off sa,run.view_off sb,run.view_both sa,run.view_both sb,
      ViewPair.index,u,v]
    omega

end Xinghan.Joint
