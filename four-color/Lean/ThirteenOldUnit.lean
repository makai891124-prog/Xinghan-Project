import ThirteenNeverFlat

/-!
# 第十二次推演的异侧项在每个余位恰为一个带符号单位

记住旧式中已有的 sharedPot，保留任意能与这条边构成面角的第三点。
不要求内项非零，也不要求任何第三份起点受阻。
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


noncomputable def Setup.oldSlot (P : Setup G v x l f c) (σ τ : Bits G v x l c)
    (y a b : V) : Int :=
  P.oppPass σ a b y + P.oppPass τ a b y - (P.sharedPot σ τ a - P.sharedPot σ τ b)

theorem Setup.old_swap (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (ab : P.collar i a b) (y : V) : P.oldSlot σ τ y b a = - P.oldSlot σ τ y a b := by
  have h := P.slot_swap hs ht ab false y
  simp only [Setup.slotRead,Bool.false_eq_true,ite_false] at h
  unfold Setup.oldSlot
  omega

theorem Setup.low_sum (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i) (diff : σ i ≠ τ i)
    (ab : P.collar i a b) (my : P.owner y = some i)
    (ya : (cut G v).edge y a) (by' : (cut G v).edge b y)
    (a0 : stamp (P.history σ a) 0) (t0 : stamp (P.history τ a) 0)
    (off : ¬ P.sharedAD σ τ a) (lo : ¬ dimAt (stamp (P.history σ a))) :
    P.oppPass σ a b y + P.oppPass τ a b y = 1 - 2 * unitOf (stamp (P.history σ a) 5) := by
  have fy := P.low_five_same hs ht ab a0 t0 lo
  obtain ⟨m,n⟩ := P.finite.2 _ _ ya
  have lt := mt (P.same_dim hs ht n).mpr lo
  by_cases s : P.alignedAt σ a
  · have t : ¬ P.alignedAt τ a := fun k => off ⟨s,k⟩
    have e := (P.read_mixed hs ht go go' diff ab my ya by' s t a0 t0).2 lo
    have no : ¬ stamp (P.history σ a) 5 := fun h => ((P.collar_clock hs ab).sparse 5 h).2 (s.mp a0)
    simp [e,show P.oppPass σ a b y = 0 from ite_eq_left s,unitOf,no]
  by_cases t : P.alignedAt τ a
  · have e := (P.read_mixed ht hs go' go (Ne.symm diff) ab my ya by' t s t0 a0).2 lt
    have no : ¬ stamp (P.history σ a) 5 :=
      fun h => ((P.collar_clock ht ab).sparse 5 (fy.mp h)).2 (t.mp t0)
    simp [e,show P.oppPass τ a b y = 0 from ite_eq_left t,unitOf,no]
  rw [P.pole_pass hs go ab my ya by' s a0 lo,P.pole_pass ht go' ab my ya by' t t0 lt]
  have eq := P.paired_eight hs ht go go' diff my m
  have dim := P.same_dim hs ht m
  unfold unitOf
  grind only

theorem Setup.old_front (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (ab : P.collar i a b) (my : P.owner y = some i)
    (ya : (cut G v).edge y a) (by' : (cut G v).edge b y)
    (a0 : stamp (P.history σ a) 0) (off : ¬ P.sharedAD σ τ a) :
    P.oldSlot σ τ y a b = 1 ∨ P.oldSlot σ τ y a b = -1 := by
  have t0 : stamp (P.history τ a) 0 := by
    rw [P.initial_d ht,← P.frozen_ad same same' ab.1,← P.initial_d hs]
    exact a0
  have b0 := (P.collar_pair hs ab).1 0 a0
  have pa : P.sharedPot σ τ a = unitOf (dimAt (stamp (P.history σ a))) :=
    ite_eq_right (not_or.mpr ⟨off,not_not.mpr a0⟩)
  have pb : P.sharedPot σ τ b = 0 := ite_eq_left (Or.inr b0)
  rw [Setup.oldSlot,pa,pb]
  by_cases lo : dimAt (stamp (P.history σ a))
  · have hi := (P.same_dim hs ht (P.finite.2 _ _ ya).2).mp lo
    have d := P.opp_allow hs go ab my ya by' a0
    have e := P.opp_allow ht go' ab my ya by' t0
    have h := (P.slot_regular hs ht go go' same same' diff ab my ya by' a0 off
      (fun k => P.never_flat hs ht i k.1)).1
    simp only [Setup.slotRead,Bool.false_eq_true,ite_false] at h
    have s : P.oppPass σ a b y = 0 ∨ P.oppPass σ a b y = 2 :=
      d.imp_right (fun k => (k.resolve_right (fun j => j.1 lo)).2.1)
    have t : P.oppPass τ a b y = 0 ∨ P.oppPass τ a b y = 2 :=
      e.imp_right (fun k => (k.resolve_right (fun j => j.1 hi)).2.1)
    rw [show unitOf (dimAt (stamp (P.history σ a))) = 1 from ite_eq_left lo]
    omega
  rw [P.low_sum hs ht go go' diff ab my ya by' a0 t0 off lo]
  simp only [unitOf,lo,ite_false]
  split <;> omega

theorem Setup.old_unit (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (ab : P.collar i a b) (my : P.owner y = some i)
    (ya : (cut G v).edge y a) (by' : (cut G v).edge b y)
    (off : ¬ P.sharedAD σ τ a) :
    P.oldSlot σ τ y a b = 1 ∨ P.oldSlot σ τ y a b = -1 := by
  rcases Ten.zero_edge (P.collar_pair hs ab) (P.collar_avoid hs ab)
    (P.collar_avoid hs (P.collar_symm ab)) with a0|b0
  · exact P.old_front hs ht go go' same same' diff ab my ya by' a0 off
  have h := P.old_front hs ht go go' same same' diff (P.collar_symm ab) my
    ((cut G v).symm by') ((cut G v).symm ya) b0 (mt (P.shared_iff hs ht ab).mpr off)
  rw [P.old_swap hs ht ab] at h
  omega

end Xinghan.Joint
