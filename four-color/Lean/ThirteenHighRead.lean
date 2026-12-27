import ThirteenCrossTotal

/-! 绝对值四的每个余位，恰有一行给出两个同号单位。 -/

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


open Xinghan.Ten (Face)

theorem Setup.high_front (P : Setup G v x l f c)
    (hs : P.live σ) (go : P.out σ i ≠ σ i)
    (ab : P.collar i a b) (my : P.owner y = some i)
    (ya : (cut G v).edge y a) (by' : (cut G v).edge b y)
    (a0 : stamp (P.history σ a) 0) :
    (P.highPart σ y a b = 0 ∨ P.highPart σ y a b = 2) ∧
    ((P.port σ a ∨ P.port σ b) → P.highPart σ y a b = 0) := by
  have na : ¬ P.port σ a := fun k => k.1 a0
  unfold Setup.highPart
  split
  next h =>
    have z : P.oppPass σ a b y = 0 ∨ P.oppPass σ a b y = 2 :=
      (P.opp_allow hs go ab my ya by' a0).imp_right fun m =>
        (m.resolve_right (fun k => k.1 h.1)).2.1
    refine ⟨z,fun k => ?_⟩
    have p := k.resolve_left na
    exact ((P.mark_profile hs go ab my ya by' a0 p.2.2).1 p.2.1).1
  simp

theorem Setup.high_sum_forward (P : Setup G v x l f c)
    (hs : P.live σ) (ht : P.live τ)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (ab : P.collar i a b) (my : P.owner y = some i)
    (ya : (cut G v).edge y a) (by' : (cut G v).edge b y)
    (a0 : stamp (P.history σ a) 0) :
    P.highPart σ y a b + P.highPart τ y a b = 2 * P.rawTick σ τ 4 true y a b ∧
    P.rawTick σ τ 4 false y a b = 0 := by
  have b0 := (P.collar_pair hs ab).1 0 a0
  have t0 := (P.frozen_zero hs ht same same' ab).mp a0
  refine ⟨?_,by simp [Setup.rawTick,unitOf,b0]⟩
  by_cases on' : P.sharedAD σ τ a
  · simp [Setup.rawTick,on',Setup.highPart,Setup.oppPass,on'.1,on'.2,unitOf]
  have sameA := P.same_dim hs ht (P.finite.2 _ _ ya).2
  have sameB := P.same_dim hs ht (P.finite.2 _ _ by').1
  by_cases hi : dimAt (stamp (P.history σ a))
  · by_cases top : dimAt (stamp (P.history σ b))
    · have s := (P.high_front hs go ab my ya by' a0).1
      have t := (P.high_front ht go' ab my ya by' t0).1
      have r := P.old_front hs ht go go' same same' diff ab my ya by' a0 on'
      have k : P.oldSlot σ τ y a b =
          P.highPart σ y a b + P.highPart τ y a b - 1 := by
        simp [Setup.oldSlot,Setup.sharedPot,Setup.highPart,on',a0,b0,hi,top,
          sameA.mp hi,sameB.mp top,unitOf]
      have h : P.slotRead σ τ false y a b =
          2 * (P.highPart σ y a b + P.highPart τ y a b) := by
        simp [Setup.slotRead,Setup.highPart,hi,top,sameA.mp hi,sameB.mp top]
      simp only [Setup.rawTick,on',a0,not_false_eq_true,ite_true,true_and,and_true,unitOf]
      split <;> omega
    have off := mt (P.shared_iff hs ht ab).mpr on'
    have z := (P.faintA_front hs ht go go' same same' ab my ya by' ⟨⟨off,top⟩,b0⟩).1
    simp [Setup.highPart,top,mt sameB.mpr top,Setup.rawTick,z,unitOf]
  obtain ⟨eq,z⟩ := P.faintD_front hs ht go go' same same' diff ab my ya by' ⟨⟨on',hi⟩,a0⟩
  have q : (P.slotRead σ τ false y a b).natAbs ≠ 4 := by
    have := unit_bounds (stamp (P.history σ a) 5)
    omega
  simp [Setup.highPart,hi,mt sameA.mpr hi,Setup.rawTick,q,unitOf]

theorem Setup.tick_swap (P : Setup G v x l f c)
    (hs : P.live σ) (ht : P.live τ) (ab : P.collar i a b) (n : Nat) (q : Bool) (y : V) :
    P.rawTick σ τ n q y b a = P.rawTick σ τ n (!q) y a b := by
  cases q <;> simp [Setup.rawTick,P.slot_swap hs ht ab,P.shared_iff hs ht ab]

end Xinghan.Joint
