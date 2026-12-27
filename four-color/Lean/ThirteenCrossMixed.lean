import ThirteenCrossBalance

/-! 对两个独立自由位做混合差分。两分量间的每条边按端色分入四格，主对角和等于副对角和。 -/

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


open Crossing
variable {S : List (V → Color)}

noncomputable def Panel.contactsBetween (P : Panel G v x l f c) (σ : Bits G v x l c)
    (j i : K G v x l c) (k t : Ink) :=
  Crossing.edges (cut G v) l l (P.tint j σ k) (P.tint i σ t)

theorem Panel.keep_tint (P : Panel G v x l f c) (g : P.groupBC j) (ad : P.groupAD i)
    (σ : Bits G v x l c) (k : Ink) :
    P.tint j (toggleAt i σ) k = P.tint j σ k := by
  funext a
  by_cases m : P.onBit j a
  · have eq : P.start σ a = P.start (toggleAt i σ) a := by
      apply Classical.byContradiction
      intro e
      have n := (P.flip_at_tag _ _ _).mp e
      exact P.frame_ad.mp (ad a n) (P.frame_bc.mp (g a m))
    unfold tint
    rw [eq]
  simp only [tint,m,false_and]

theorem Panel.gone_A (P : Panel G v x l f c) (σ : Bits G v x l c) (i : K G v x l c) :
    (fun z => shade (P.start σ) (f A) z ∧ ¬ shade (P.start (toggleAt i σ)) (f A) z) =
    P.tint i σ A := by
  funext z
  have t : P.start σ z ≠ P.start (toggleAt i σ) z ↔ P.onBit i z := P.flip_at_tag _ _ _
  unfold tint shade
  exact propext (by grind only)

theorem Panel.became_A (P : Panel G v x l f c) (ad : P.groupAD i) (σ : Bits G v x l c) :
    (fun z => shade (P.start (toggleAt i σ)) (f A) z ∧ ¬ shade (P.start σ) (f A) z) =
    P.tint i σ D := by
  funext z
  have t : P.start σ z ≠ P.start (toggleAt i σ) z ↔ P.onBit i z := P.flip_at_tag _ _ _
  have pair (τ : Bits G v x l c) (m : P.onBit i z) :=
    P.ad_two (P.frame_ad.mp (ad z m)) τ
  have ag := pair σ
  have ag' := pair (toggleAt i σ)
  have e : f A ≠ f D := fun h => nomatch P.chart.separate h
  unfold tint shade
  exact propext (by grind only)

theorem Panel.mixed_zero (P : Panel G v x l f c) (t : P.tightRows)
    (g : P.groupBC j) (ad : P.groupAD i) (σ : Bits G v x l c) :
    P.contactsBetween σ j i B A + P.contactsBetween σ j i C D =
    P.contactsBetween σ j i C A + P.contactsBetween σ j i B D := by
  have p := P.bit_balance t g σ A (.inl rfl)
  have q := P.bit_balance t g (toggleAt i σ) A (.inl rfl)
  rw [P.keep_tint g ad,P.keep_tint g ad] at q
  have a := Crossing.balance.mixed p q
  rw [P.gone_A σ i,P.became_A ad σ] at a
  exact a

theorem Panel.even_contacts (P : Panel G v x l f c) (t : P.tightRows)
    (g : P.groupBC j) (ad : P.groupAD i) (σ : Bits G v x l c) :
    ∃ n, P.contactsBetween σ j i B A + P.contactsBetween σ j i B D +
      P.contactsBetween σ j i C A + P.contactsBetween σ j i C D = 2*n := by
  have e := P.mixed_zero t g ad σ
  exact ⟨P.contactsBetween σ j i B A + P.contactsBetween σ j i C D,by omega⟩

end Xinghan.Joint
