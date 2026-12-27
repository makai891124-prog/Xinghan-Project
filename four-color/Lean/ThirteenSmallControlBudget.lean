import ThirteenSmallControlFour

/-! 接触面数等于两张对边表的出现次数之和。 -/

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


open Crossing Ordered Xinghan.Joint.Stream
variable {S : List (V → Color)}

variable {i₀ : Bool} {L₀ R₀ : List V}

variable {δ : Bits G v x l c} {η : Bits G v x l c'} {ξ : Bits G v x l c''}
variable {run : StarRun P Q R j p₀ q₀}

open Xinghan.Joint.Shore Pulse Surgery Core Bridge Interface Support Linkage Visible Hexagon Split SmallControl

variable {k k' r₀ : Bool} {U W Z T : Face V} {M : V → Prop}


noncomputable def Panel.inBrow (P : Panel G v x l f c) (σ : Bits G v x l c) (a : V) :=
  decide (P.start σ a = f B)

theorem Panel.divide (P : Panel G v x l f c) (o : P.outBC j) (σ : Bits G v x l c) :
    splitAt (cut G v) (P.onBit j) (P.inBrow σ) := by
  have k : P.groupBC j := fun _ m => (o _ m).1
  intro i y e h g
  have u : P.start σ i ≠ P.start σ y := (valid (pin := lanePin x l) P.proper σ).1 _ _ e
  have := P.bit_two k σ _ h
  have := P.bit_two k σ _ g
  unfold inBrow
  intro eq
  have r : P.start σ i = f B ↔ P.start σ y = f B :=
    ⟨fun r => of_decide_eq_true (eq.symm.trans (decide_eq_true r)),
     fun r => of_decide_eq_true (eq.trans (decide_eq_true r))⟩
  grind only

theorem Panel.star_sum (P : Panel G v x l f c) (o : P.outBC j)
    (surf : Surface (cut G v).edge x fs) :
    (P.star j fs).length = (Interface.trace fs (P.onBit j)).length +
      (Interface.trace fs (fun i => ¬P.onBit j i)).length := by
  have q := P.divide o (fun _ => false)
  have h := surf.1
  clear surf
  unfold Interface.trace star
  induction fs with
  | nil => rfl
  | cons t l ih =>
    have s := arc_both _ _ (q.no_triangle (h _ List.mem_cons_self))
    have k := ih (fun i g => h i (List.mem_cons_of_mem _ g))
    rw [belt_cons,belt_cons,List.length_append,List.length_append,List.filter_cons]
    split
    · next g =>
        have d := of_decide_eq_true g
        unfold touches at d
        rw [ite_eq_left d] at s
        rw [List.length_cons]
        omega
    next g =>
      have d : ¬P.touches j t := fun n => g (decide_eq_true n)
      unfold touches at d
      rw [ite_eq_right d] at s
      omega

theorem Panel.star_four_extra (P : Panel G v x l f c) (o : P.outBC j)
    (mini : Surgery.minimum (cut G v) x fs) (m : covered3 (fun i => Seen fs i ∧ P.onBit j i)) :
    (P.star j fs).length ≤ (Interface.trace fs (P.onBit j)).length + 4 := by
  rw [P.star_sum o mini.1]
  exact Nat.add_le_add_left ((P.divide o (fun _ => false)).four m mini.1
    (sides_once P.wheel mini)) _

end Xinghan.Joint
