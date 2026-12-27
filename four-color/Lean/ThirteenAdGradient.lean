import ThirteenAdMark

/-! 在同一个中间块上读有向差额，未固定初值的 BC 边是唯一可能的载体。 -/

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

variable (run : AdRun P Q j p₀ q₀)


theorem AdRun.gradient (e : (cut G v).edge a b) (m : P.loosePair a b) :
    run.jump a b =
      if P.rSide a then (Q.frame a).gradient (Q.frame b) else
      -(Q.frame a).gradient (Q.frame b) := by
  have sa := P.loose_off run.relation m.1
  have sb := P.loose_off run.relation m.2
  have same := P.loose_side e m
  have s (t) := ViewPair.switch_cross (x := P.see Q a) (y := P.see Q b)
    m.1 m.2 (P.frame_good a) (P.frame_good b) (Q.frame_good a) (Q.frame_good b)
    (Q.frame_link e) same t
  have r (t) := ViewPair.switch_cross (x := P.see Q b) (y := P.see Q a)
    m.2 m.1 (P.frame_good b) (P.frame_good a) (Q.frame_good b) (Q.frame_good a)
    (Q.frame_link ((cut G v).symm e)) same.symm t
  simp only [jump,ite_eq_left m,edge,run.view_both sa,run.view_both sb,ViewPair.index,s,r]
  have h : (P.frame a).side ↔ P.rSide a := Iff.rfl
  simp only [Panel.see,Frame.relabel,Frame.gradient,Bool.false_eq_true,ite_false,ite_true,
    ←same,h]
  by_cases k : P.rSide a <;> simp [k] <;> omega

theorem AdRun.jump_bound (e : (cut G v).edge a b) :
    -1 ≤ run.jump a b ∧ run.jump a b ≤ 1 := by
  by_cases m : P.loosePair a b
  · rw [run.gradient e m]
    have := Frame.gradient_bound (Q.frame_good a) (Q.frame_good b)
    split <;> omega
  simp [jump,m]

def Frame.current (x y : Frame) := x.cutAC y ∨ y.cutD x

theorem AdRun.positive (ab : (cut G v).edge a b) (bd : (cut G v).edge b d)
    (da : (cut G v).edge d a) (m : P.loosePair a b) (hd : P.readable j θ d) :
    run.jump a b = 1 ↔ if P.rSide a then (Q.frame a).current (Q.frame b)
      else (Q.frame b).current (Q.frame a) := by
  have ha : P.readable j θ a := by
    cases θ
    · exact P.loose_off run.relation m.1
    exact .inr (.inl (.inl m.1.1))
  have hb : P.readable j θ b := by
    cases θ
    · exact P.loose_off run.relation m.2
    exact .inr (.inl (.inl m.2.1))
  have x : (run.view θ a).now.mobileBC := by
    rw [run.view_both (P.loose_off run.relation m.1)]
    exact m.1
  have y : (run.view θ b).now.mobileBC := by
    rw [run.view_both (P.loose_off run.relation m.2)]
    exact m.2
  have t := run.triangle ha hb hd ab bd da
  have ac := ViewPair.gradient_cut t x y
  have ca := ViewPair.gradient_cut (ViewPair.symm t) y x
  have rev : -(Q.frame a).gradient (Q.frame b) = (Q.frame b).gradient (Q.frame a) := by
    unfold Frame.gradient
    omega
  rw [run.gradient ab m,rev]
  split
  · exact (congrArg (· = 1) ac).to_iff.trans (Frame.cut_nonzero (Q.frame_good a) (Q.frame_good b))
  exact (congrArg (· = 1) ca).to_iff.trans (Frame.cut_nonzero (Q.frame_good b) (Q.frame_good a))

end Xinghan.Joint
