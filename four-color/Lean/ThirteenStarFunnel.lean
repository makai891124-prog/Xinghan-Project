import ThirteenStarSwap

/-! 固定一个两端共有的 A 邻点。两行中的所有接根路径都须经过当行的 C 点。 -/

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


def Panel.funnel (P : Panel G v x l f c) (σ : Bits G v x l c) (k a z : V) :=
  P.acWay σ k a ∧ ∀ U : V → Prop,
    Walk (cut G v).edge (fun y => U y ∧ Two (P.start σ) (f A) (f C) y) k a → U z

theorem Panel.funnel_rule (P : Panel G v x l f c) (k : P.onlyEdge σ τ u z) {y : V}
    (way : P.acWay σ y a) (off : ¬ P.acWay τ y a) :
    P.funnel σ y a z := by
  refine ⟨way,?_⟩
  intro U path
  apply byContradiction
  intro no
  apply off
  exact Fixed.stay_inside path fun d h =>
    P.gain_at k h.ends.2 (fun eq => no (eq ▸ h.ends.1))

def Panel.rootSwitch (P : Panel G v x l f c) (σ τ : Bits G v x l c) (u z a : V) :=
  (P.funnel σ (x p) a z ∧ P.funnel τ (x s) a u ∧
    P.history σ a 1 = A ∧ P.history τ a 1 = D) ∨
  (P.funnel σ (x s) a z ∧ P.funnel τ (x p) a u ∧
    P.history σ a 1 = D ∧ P.history τ a 1 = A)

theorem Panel.miss_one (P : Panel G v x l f c) (live : P.live σ)
    (a₀ : P.start σ a = f A) (way : P.acWay σ (x s) a) :
    P.history σ a 1 = D := by
  have c := valid (pin := lanePin x l) P.proper σ
  have ch := Twin.chart_of_same P.chart c.2.1
  have st := Fixed.role5_step P.wheel c.1 ch live.1 a 0 (by decide)
  change Roles.Step (P.history σ a 0) (P.history σ a 1) (P.acWay σ (x p) a) at st
  have read : f (P.history σ a 0) = P.start σ a := P.history_ink live 0 (by decide) a
  have no : ¬ P.acWay σ (x p) a := fun path => P.roots_apart live path way
  simpa [Roles.Step,P.chart.separate (read.trans a₀),no,Shadow.rev] using st

theorem Panel.rootSwitch_rule (P : Panel G v x l f c) (k : P.onlyEdge σ τ u z)
    (h : P.live σ) (g : P.live τ) (cut : P.pivot σ u)
    (left : P.constant_neighbor u a A) (right : P.constant_neighbor z a A) :
    P.rootSwitch σ τ u z a := by
  rcases P.ac_swap_roots k h g cut left right with ⟨l,r⟩|⟨l,r⟩
  · exact .inl ⟨P.funnel_rule k l (fun a => P.roots_apart g a r),
      P.funnel_rule (P.only_reverse k) r (P.roots_apart h l),
      (P.ac_one h (left.2 σ)).mp l,P.miss_one g (left.2 τ) r⟩
  exact .inr ⟨P.funnel_rule k l (P.roots_apart g r),
    P.funnel_rule (P.only_reverse k) r (fun a => P.roots_apart h a l),
    P.miss_one h (left.2 σ) l,(P.ac_one g (left.2 τ)).mp r⟩

end Xinghan.Joint
