import ThirteenCrossTrade

/-! 任意自由 BC 分量两侧，在 A、D 两种外色上分别具有相同的边数减点数。 -/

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

def Panel.tint (P : Panel G v x l f c) (j : K G v x l c) (σ : Bits G v x l c)
    (L : Ink) (a : V) := P.onBit j a ∧ P.start σ a = f L

def Panel.groupBC (P : Panel G v x l f c) (j : K G v x l c) :=
  ∀ a, P.onBit j a → (P.frame a).bc

def Panel.groupAD (P : Panel G v x l f c) (j : K G v x l c) :=
  ∀ a, P.onBit j a → (P.frame a).ad

theorem Panel.layers (P : Panel G v x l f c) (t : P.tightRows)
    (σ : Bits G v x l c) : equal_layers (cut G v) l f (P.start σ) := by
  have ok := valid (pin := lanePin x l) P.proper σ
  have ch := Twin.chart_of_same P.chart ok.2.1
  exact layer_equalities P.wheel P.finite ok.1 ch P.pair (t.2 σ).1 (t.2 σ).2.1

theorem Panel.bit_two (P : Panel G v x l f c) (g : P.groupBC j)
    (σ : Bits G v x l c) (a : V) (m : P.onBit j a) :
    P.start σ a = f B ∨ P.start σ a = f C :=
  Fixed.two_in_one_bit _ _ _ (fun e => nomatch P.chart.separate e) P.pair (P.frame_bc.mp (g _ m))

theorem Panel.bit_balance (P : Panel G v x l f c) (t : P.tightRows) (g : P.groupBC j)
    (σ : Bits G v x l c) (L : Ink) (ad : L = A ∨ L = D) :
    Crossing.balance (cut G v) l (P.tint j σ B) (P.tint j σ C) (shade (P.start σ) (f L)) := by
  have e (τ : Bits G v x l c) : fits (cut G v) l (P.start τ) (f B) (f L) 1 := by
    rcases ad with rfl|rfl
    · exact flip_fits (P.layers t τ).ab
    exact (P.layers t τ).bd
  have ba : f B ≠ f L := by
    intro h
    have q := P.chart.separate h
    grind only
  have ca : f C ≠ f L := by
    intro h
    have q := P.chart.separate h
    grind only
  exact balance_of_rows (e σ) (e (toggleAt j σ))
    (valid (pin := lanePin x l) P.proper σ).1 (valid (pin := lanePin x l) P.proper _).1
    ba (P.flip_at_tag σ j) (P.bit_two g σ) (P.bit_two g _) ca

end Xinghan.Joint
