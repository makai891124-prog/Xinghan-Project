import ThirteenOldUnit

/-!
# 旧项、半额修正和入口损失

每个余位上的旧项恰为一个带符号单位。半额修正的读数绝对值，
在端点中有本行入口时恰为一，否则恰为二。两种读数逐项同号。
-/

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


theorem Setup.old_common (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (ab : P.collar i a b) (on' : P.sharedAD σ τ a) (y : V) :
    P.oldSlot σ τ y a b = 0 := by
  have hb := (P.shared_iff hs ht ab).mp on'
  simp [Setup.oldSlot,Setup.oppPass,Setup.sharedPot,on',hb,on'.1,on'.2]

theorem Setup.half_slot (P : Setup G v x l f c)
    (σ τ : Bits G v x l c) (y a b : V) :
    P.slotRead σ τ true y a b =
      2 * P.oldSlot σ τ y a b - (P.mark σ τ b y - P.mark σ τ a y) := by
  simp only [Setup.slotRead,Setup.oldSlot,ite_true]
  omega

theorem Setup.mark_of_port (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (ab : P.collar i a b) (my : P.owner y = some i)
    (ya : (cut G v).edge y a) (by' : (cut G v).edge b y)
    (port : P.port σ b) :
    P.mark σ τ b y = P.oldSlot σ τ y a b := by
  have a0 := (Ten.zero_edge (P.collar_pair hs ab) (P.collar_avoid hs ab)
    (P.collar_avoid hs (P.collar_symm ab))).resolve_right port.1
  have off := mt (P.shared_iff hs ht ab).mp (fun e => port.1 (e.1.mpr port.2.2))
  have u := P.old_unit hs ht go go' same same' diff ab my ya by' off
  have h := P.port_unit hs ht go go' same same' diff ab my ya by' port
  have no : ¬ P.port σ a := fun e => e.1 a0
  rw [P.half_slot,show P.mark σ τ a y = 0 from ite_eq_right no] at h
  have lim : (P.mark σ τ b y).natAbs ≤ 1 := by
    unfold Setup.mark markSign
    split <;> first | omega | (split <;> omega)
  omega

theorem Setup.slot_exact (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (ab : P.collar i a b) (my : P.owner y = some i)
    (ya : (cut G v).edge y a) (by' : (cut G v).edge b y) :
    P.slotRead σ τ true y a b =
      if P.port σ a ∨ P.port σ b then P.oldSlot σ τ y a b else 2 * P.oldSlot σ τ y a b := by
  rw [P.half_slot]
  have alt := Ten.zero_edge (P.collar_pair hs ab) (P.collar_avoid hs ab)
    (P.collar_avoid hs (P.collar_symm ab))
  by_cases h : P.port σ b
  · have n : ¬ P.port σ a := fun k => k.1 (alt.resolve_right h.1)
    rw [P.mark_of_port hs ht go go' same same' diff ab my ya by' h,
      show P.mark σ τ a y = 0 from ite_eq_right n,ite_eq_left (Or.inr h)]
    omega
  rw [show P.mark σ τ b y = 0 from ite_eq_right h]
  by_cases k : P.port σ a
  · rw [P.mark_of_port hs ht go go' same same' diff (P.collar_symm ab)
      my ((cut G v).symm by') ((cut G v).symm ya) k,P.old_swap hs ht ab,ite_eq_left (Or.inl k)]
    omega
  rw [show P.mark σ τ a y = 0 from ite_eq_right k,ite_eq_right (not_or.mpr ⟨k,h⟩)]
  omega

theorem Setup.slot_sign_exact (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (ab : P.collar i a b) (my : P.owner y = some i)
    (ya : (cut G v).edge y a) (by' : (cut G v).edge b y)
    (off : ¬ P.sharedAD σ τ a) (dir : Bool) :
    (orient dir (P.slotRead σ τ true y a b) ≤ 0 ↔ orient dir (P.oldSlot σ τ y a b) = -1) ∧
    ((P.slotRead σ τ true y a b).natAbs < 2 ↔ P.port σ a ∨ P.port σ b) ∧
    P.slotRead σ τ true y a b ≠ 0 := by
  have u := P.old_unit hs ht go go' same same' diff ab my ya by' off
  rw [P.slot_exact hs ht go go' same same' diff ab my ya by']
  split <;> unfold orient <;> split <;> grind only

end Xinghan.Joint
