import ThirteenHighTotal

/-!
# 一行的入口读出另一行的高位份额

取 σ 的入口，在所触及的三角面上只读 τ。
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


open Xinghan.Ten (Face)

noncomputable def Setup.shareAt (P : Setup G v x l f c)
    (σ τ : Bits G v x l c) (inside : Bool) (y a b : V) : Int :=
  if (inside = true ↔ P.port σ a ∨ P.port σ b) then P.highPart τ y a b else 0

noncomputable def Setup.plusMark (P : Setup G v x l f c)
    (σ τ : Bits G v x l c) (u y : V) : Int :=
  P.mark σ τ u y + unitOf (P.port σ u)

theorem Setup.share_add (P : Setup G v x l f c)
    (σ τ : Bits G v x l c) (y a b : V) :
    P.shareAt σ τ true y a b + P.shareAt σ τ false y a b = P.highPart τ y a b := by
  by_cases k : P.port σ a ∨ P.port σ b <;> simp [Setup.shareAt,k]

theorem Setup.share_skew (P : Setup G v x l f c) (ht : P.live τ)
    (ab : P.collar i a b) (σ : Bits G v x l c) (inside : Bool) (y : V) :
    P.shareAt σ τ inside y b a = -P.shareAt σ τ inside y a b := by
  simp only [Setup.shareAt,P.high_skew ht ab,or_comm]
  split <;> omega

theorem Setup.out_of_port (P : Setup G v x l f c) (hs : P.live σ)
    (ab : P.collar i a b) (a0 : stamp (P.history σ a) 0)
    (no : ¬ P.port σ b) : P.drift σ a b = 0 := by
  by_cases s : P.alignedAt σ a
  · exact ite_eq_left s
  have b0 := (P.collar_pair hs ab).1 0 a0
  have b7 := (Ten.seven_edge (P.collar_pair hs ab) (P.collar_avoid hs ab)
    (P.collar_avoid hs (P.collar_symm ab))).resolve_left (fun h => s (iff_of_true a0 h))
  have b1 := byContradiction (p := stamp (P.history σ b) 1) fun n => no ⟨b0,n,b7⟩
  have m : ¬ P.moveEvent σ a b :=
    fun t => ((P.collar_clock hs (P.collar_symm ab)).sparse 1 b1).2 t.2.2.2
  have k : ¬ P.moveEvent σ b a := fun t => b0 t.1
  simp [Setup.drift,Setup.flow,m,k,unitOf]

theorem Setup.cross_front (P : Setup G v x l f c)
    (hs : P.live σ) (ht : P.live τ)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (ab : P.collar i a b) (my : P.owner y = some i)
    (ya : (cut G v).edge y a) (by' : (cut G v).edge b y)
    (a0 : stamp (P.history σ a) 0) :
    P.shareAt σ τ true y a b =
      2 * P.drift σ a b + (P.plusMark σ τ b y - P.plusMark σ τ a y) := by
  have na : ¬ P.port σ a := fun h => h.1 a0
  by_cases port : P.port σ b
  case neg =>
    simp [Setup.shareAt,Setup.plusMark,Setup.mark,na,port,P.out_of_port hs ab a0 port,unitOf]
  have mark := P.mark_of_port hs ht go go' same same' diff ab my ya by' port
  have off := mt (P.shared_iff hs ht ab).mp (fun k => port.1 (k.1.mpr port.2.2))
  have t0 := (P.frozen_zero hs ht same same' ab).mp a0
  have ma : P.plusMark σ τ a y = 0 := by simp [Setup.plusMark,Setup.mark,na,unitOf]
  have mb : P.plusMark σ τ b y = P.oldSlot σ τ y a b + 1 := by
    simp [Setup.plusMark,mark,port,unitOf]
  rw [ma,mb,show P.shareAt σ τ true y a b = P.highPart τ y a b by simp [Setup.shareAt,port]]
  have sameA := P.same_dim hs ht (P.finite.2 _ _ ya).2
  by_cases hi : dimAt (stamp (P.history σ a))
  · have dr := (P.high_bit hs ab a0 ((P.mid_bit hs ab).mp hi)).1
    have z := ((P.mark_profile hs go ab my ya by' a0 port.2.2).1 port.2.1).1
    have eq : P.highPart τ y a b = P.oppPass τ a b y := by
      have tk := sameA.mp hi
      by_cases n : dimAt (stamp (P.history τ b))
      · exact ite_eq_left ⟨tk,n⟩
      simp [Setup.highPart,n,P.dim_gap ht go' ab my ya by' t0 tk n]
    simp [eq,Setup.oldSlot,z,Setup.sharedPot,dr,off,a0,port.1,hi,unitOf]
  have n7 := (P.collar_pair hs (P.collar_symm ab)).1 7 port.2.2
  have pole : P.pole σ a := ⟨a0,n7,mt (P.mid_bit hs ab).mpr hi⟩
  have h := P.low_bit hs go ab pole
  have b3 := not_not.mp (mt h.1.mpr port.2.1)
  have a6 := ((P.pole_neighbor hs go ab pole).2.mpr b3).2.1
  have a5 : ¬ stamp (P.history σ a) 5 := fun k => ((P.collar_clock hs ab).sparse 5 k).1 a6
  have w := (P.faintD_front hs ht go go' same same' diff ab my ya by' ⟨⟨off,hi⟩,a0⟩).1
  simp [Setup.highPart,mt sameA.mpr hi,h.2,b3,w,a5,unitOf]

theorem Setup.cross_face (P : Setup G v x l f c)
    (hs : P.live σ) (ht : P.live τ)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (ab : P.collar i a b) (my : P.owner y = some i)
    (ya : (cut G v).edge y a) (by' : (cut G v).edge b y) :
    P.shareAt σ τ true y a b =
      2 * P.drift σ a b + (P.plusMark σ τ b y - P.plusMark σ τ a y) := by
  rcases Ten.zero_edge (P.collar_pair hs ab) (P.collar_avoid hs ab)
    (P.collar_avoid hs (P.collar_symm ab)) with h|h
  · exact P.cross_front hs ht go go' same same' diff ab my ya by' h
  have k := P.cross_front hs ht go go' same same' diff (P.collar_symm ab)
    my ((cut G v).symm by') ((cut G v).symm ya) h
  rw [P.share_skew ht ab,P.drift_swap hs ab] at k
  omega

end Xinghan.Joint
