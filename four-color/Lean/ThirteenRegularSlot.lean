import ThirteenFlatSlot

/-! 额外的平坦势只用于证明计数下界。失败位置仍按原读数定义。 -/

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


def Setup.flatHere (P : Setup G v x l f c) (σ τ : Bits G v x l c) (i : K G v x l c) :=
  ∃ y, P.owner y = some i ∧ flatTimes (P.history σ y) (P.history τ y)

noncomputable def Setup.flatPot (P : Setup G v x l f c) (σ τ : Bits G v x l c)
    (i : K G v x l c) (a : V) : Int :=
  if P.flatHere σ τ i ∧ ¬ P.alignedAt σ a ∧ ¬ P.alignedAt τ a ∧
    ¬ stamp (P.history σ a) 0 then 4 else 0

theorem Setup.slot_regular (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (ab : P.collar i a b) (my : P.owner y = some i)
    (ya : (cut G v).edge y a) (by' : (cut G v).edge b y)
    (a0 : stamp (P.history σ a) 0)
    (off : ¬ P.sharedAD σ τ a)
    (h : ¬ (P.flatHere σ τ i ∧ ¬ P.alignedAt σ a ∧ ¬ P.alignedAt τ a)) :
    (P.slotRead σ τ false y a b).natAbs ≤ 4 ∧ (P.slotRead σ τ true y a b).natAbs ≤ 2 := by
  have b0 := (P.collar_pair hs ab).1 0 a0
  have a0' : stamp (P.history τ a) 0 := by
    rw [P.initial_d ht,← P.frozen_ad same same' ab.1,← P.initial_d hs]
    exact a0
  obtain ⟨ym,am⟩ := P.finite.2 _ _ ya
  have dc := P.opp_allow hs go ab my ya by' a0
  have ec := P.opp_allow ht go' ab my ya by' a0'
  have pair :
      (P.oppPass σ a b y + P.oppPass τ a b y -
        unitOf (dimAt (stamp (P.history σ a)))).natAbs ≤ 1 := by
    by_cases flat : flatTimes (P.history σ y) (P.history τ y)
    · have al : P.alignedAt σ a ∨ P.alignedAt τ a := by
        apply byContradiction
        intro no
        exact h ⟨⟨y,my,flat⟩,not_or.mp no⟩
      have same := P.same_dim hs ht am
      unfold allowedPass at dc ec
      have opt : P.oppPass σ a b y = 0 ∨ P.oppPass τ a b y = 0 :=
        al.imp (fun z => ite_eq_left z) (fun z => ite_eq_left z)
      unfold unitOf
      split <;> grind only
    have neq : P.start σ y ≠ P.start τ y := mt (P.bit_eq (P.owner_tag my).2).mp diff
    have ne : P.history σ y 0 ≠ P.history τ y 0 := by
      intro e
      exact neq ((P.history_ink hs 0 (by decide) y).symm.trans
        ((congrArg f e).trans (P.history_ink ht 0 (by decide) y)))
    have f₁ := P.seam_ends hs my go ym
    have f₂ := P.seam_ends ht my go' ym
    have flip : P.history σ y 0 = B ↔ P.history τ y 0 ≠ B := by grind only
    exact pair_allow dc ec (P.same_dim hs ht am) (P.same_dim hs ht ym)
      (seam_bit (P.open_time hs ym) f₁) (seam_bit (P.open_time ht ym) f₂) flip flat
  have na : ¬ P.port σ a := fun h => h.1 a0
  have hi := unit_bounds (dimAt (stamp (P.history σ a)))
  have pa : P.sharedPot σ τ a = unitOf (dimAt (stamp (P.history σ a))) :=
    ite_eq_right (not_or.mpr ⟨off,not_not.mpr a0⟩)
  have pb : P.sharedPot σ τ b = 0 := ite_eq_left (Or.inr b0)
  have ma : P.mark σ τ a y = 0 := ite_eq_right na
  simp only [Setup.slotRead,pa,pb,ma,ite_true,Bool.false_eq_true,ite_false]
  by_cases hit : P.port σ b
  · have := P.pay_port hs ht go go' same same' diff ab my ya by' a0 hit
    omega
  rw [show P.mark σ τ b y = 0 from ite_eq_right hit]
  omega

end Xinghan.Joint
