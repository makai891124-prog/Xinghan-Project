import ThirteenRegularSlot

/-! 原始读数严格为正的方向上，修正不能把它改成零或负值。 -/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color Walk Link Two)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin runHit)
open Xinghan.Twin (K)
open Xinghan.Flux (Surface Integrates)
open Xinghan.Ten (stamp Time Edge)
open Xinghan.ReturnOrder (Frozen)
open Xinghan.Shadow.Seat

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V} {f : Ink → Color}
variable {c : V → Color} {a b d e : V} {P : Setup G v x l f c} {σ τ : Bits G v x l c}
variable {i j : K G v x l c} {fs : List (Ten.Face V)} {u z w y g h : V} {ρ : Bits G v x l c}


theorem Setup.slot_swap (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (ab : P.collar i a b) (c' : Bool) (y : V) :
    P.slotRead σ τ c' y b a = -P.slotRead σ τ c' y a b := by
  have swap (ξ : Bits G v x l c) (h : P.live ξ) :
      P.oppPass ξ b a y = -P.oppPass ξ a b y := by
    unfold Setup.oppPass
    rw [P.align_iff h ab]
    split <;> omega
  unfold Setup.slotRead
  rw [swap σ hs,swap τ ht]
  split <;> omega

theorem Setup.read_sign (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ)
    (ab : P.collar i a b) (my : P.owner y = some i)
    (ya : (cut G v).edge y a) (by' : (cut G v).edge b y)
    (a0 : stamp (P.history σ a) 0) (dir : Bool) :
    0 < orient dir (P.slotRead σ τ false y a b) →
    0 < orient dir (P.slotRead σ τ true y a b) := by
  by_cases on' : P.sharedAD σ τ a
  · simp [P.slot_common hs ht _ ab on' y,orient]
  have b0 := (P.collar_pair hs ab).1 0 a0
  have a0' : stamp (P.history τ a) 0 := by
    rw [P.initial_d ht,← P.frozen_ad same same' ab.1,← P.initial_d hs]
    exact a0
  have dc := P.opp_allow hs go ab my ya by' a0
  have ec := P.opp_allow ht go' ab my ya by' a0'
  have match' := P.same_dim hs ht (P.finite.2 _ _ ya).2
  have na : ¬ P.port σ a := fun h => h.1 a0
  have pa : P.sharedPot σ τ a = unitOf (dimAt (stamp (P.history σ a))) :=
    ite_eq_right (not_or.mpr ⟨on',not_not.mpr a0⟩)
  have pb : P.sharedPot σ τ b = 0 := ite_eq_left (Or.inr b0)
  have ma : P.mark σ τ a y = 0 := ite_eq_right na
  have mb : (P.mark σ τ b y).natAbs ≤ 1 := by
    unfold Setup.mark markSign
    split
    · split <;> decide
    · decide
  unfold allowedPass at dc ec
  simp only [Setup.slotRead,pa,pb,ma,ite_true,Bool.false_eq_true,ite_false,Int.sub_zero]
  unfold unitOf orient
  split <;> split <;> grind only

theorem Setup.same_sign (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ)
    (ab : P.collar i a b) (my : P.owner y = some i)
    (ya : (cut G v).edge y a) (by' : (cut G v).edge b y) (dir : Bool) :
    0 < orient dir (P.slotRead σ τ false y a b) →
    0 < orient dir (P.slotRead σ τ true y a b) := by
  rcases Ten.zero_edge (P.collar_pair hs ab) (P.collar_avoid hs ab)
      (P.collar_avoid hs (P.collar_symm ab)) with a0|b0
  · exact P.read_sign hs ht go go' same same' ab my ya by' a0 dir
  have k := P.read_sign hs ht go go' same same' (P.collar_symm ab) my
    ((cut G v).symm by') ((cut G v).symm ya) b0 (!dir)
  rw [P.slot_swap hs ht ab,P.slot_swap hs ht ab] at k
  cases dir <;> simp [orient] at k ⊢ <;> exact k

end Xinghan.Joint
