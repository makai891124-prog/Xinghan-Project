import ThirteenSlotRead

/-!
# 兼顾内项为零时的平坦读数

在这种情形，两行都异侧的 D→A 出现会同时读出两个峰值。
六单位的带符号读数可以用四单位顶点势平衡，不会改变它的符号。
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


theorem Setup.flat_endpoint (P : Setup G v x l f c)
    (hs : P.live σ)
    (ab : P.collar i a b)
    (ya : (cut G v).edge y a) (by' : (cut G v).edge b y)
    (a0 : stamp (P.history σ a) 0) (b7 : stamp (P.history σ b) 7)
    (n2 : ¬ stamp (P.history σ y) 2) (n3 : ¬ stamp (P.history σ y) 3)
    (n4 : ¬ stamp (P.history σ y) 4) (n5 : ¬ stamp (P.history σ y) 5) :
    dimAt (stamp (P.history σ a)) ∧ dimAt (stamp (P.history σ b)) := by
  obtain ⟨mb,ly⟩ := P.finite.2 _ _ by'
  have ma := (P.finite.2 _ _ ya).2
  have high : dimAt (stamp (P.history σ a)) := by
    apply byContradiction
    intro n
    have low := mt (P.fifth_bc hs ma).mp n
    have h := (P.pole_mark hs ab.1 a0 low ((cut G v).symm ya)).mpr n2
    exact (not_or.mpr ⟨n3,n4⟩) ((P.fifth_bc hs ly).mp h)
  have ob := P.open_time hs mb
  have w := open_cover ob (P.open_time hs ly) (P.time_ne hs by') 3 (by decide)
  have b5 : ¬ stamp (P.history σ b) 5 := fun h => (ob.gap 5 (by decide) h).2 b7
  change (stamp (P.history σ b) 3 ∨ stamp (P.history σ b) 4 ∨ stamp (P.history σ b) 5) ∨
    stamp (P.history σ y) 3 ∨ stamp (P.history σ y) 4 ∨ stamp (P.history σ y) 5 at w
  refine ⟨high,?_⟩
  unfold dimAt
  grind only

theorem Setup.flat_double (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (ab : P.collar i a b) (my : P.owner y = some i)
    (ya : (cut G v).edge y a) (by' : (cut G v).edge b y)
    (a0 : stamp (P.history σ a) 0)
    (off : ¬ P.alignedAt σ a) (off' : ¬ P.alignedAt τ a)
    (flat : flatTimes (P.history σ y) (P.history τ y)) :
    P.slotRead σ τ false y a b = 8 ∧ P.slotRead σ τ true y a b = 6 := by
  have a0' : stamp (P.history τ a) 0 := by
    rw [P.initial_d ht,← P.frozen_ad same same' ab.1,← P.initial_d hs]
    exact a0
  have ba := P.collar_symm ab
  have b7 := (Ten.seven_edge (P.collar_pair hs ab) (P.collar_avoid hs ab)
    (P.collar_avoid hs ba)).resolve_left (fun t => off (iff_of_true a0 t))
  have b7' := (Ten.seven_edge (P.collar_pair ht ab) (P.collar_avoid ht ab)
    (P.collar_avoid ht ba)).resolve_left (fun t => off' (iff_of_true a0' t))
  obtain ⟨ly,ma⟩ := P.finite.2 _ _ ya
  have mb := (P.finite.2 _ _ by').1
  have da := P.same_dim hs ht ma
  have db := P.same_dim hs ht mb
  have f₁ := seam_bit (P.open_time hs ly) (P.seam_ends hs my go ly)
  have f₂ := seam_bit (P.open_time ht ly) (P.seam_ends ht my go' ly)
  have flip := mt (P.bit_eq (P.owner_tag my).2).mp diff
  have ne : P.history σ y 0 ≠ P.history τ y 0 := by
    intro h
    exact flip ((P.history_ink hs 0 (by decide) _).symm.trans
      ((congrArg f h).trans (P.history_ink ht 0 (by decide) _)))
  have hi : dimAt (stamp (P.history σ a)) ∧ dimAt (stamp (P.history σ b)) := by
    rcases flat with ⟨_,n2,n3,n4,n5,_⟩|⟨_,n2,n3,n4,n5,_⟩
    · exact P.flat_endpoint hs ab ya by' a0 b7 n2 n3 n4 n5
    have h := P.flat_endpoint ht ab ya by' a0' b7' n2 n3 n4 n5
    exact ⟨da.mpr h.1,db.mpr h.2⟩
  have peak : peakAt (stamp (P.history σ y)) ∧ peakAt (stamp (P.history τ y)) := by
    unfold flatTimes at flat
    unfold peakAt
    grind only
  have p := P.mark_profile hs go ab my ya by' a0 b7
  have q := P.mark_profile ht go' ab my ya by' a0' b7'
  have v := (p.2 hi.1).mpr ⟨hi.2,peak.1⟩
  have w := (q.2 (da.mp hi.1)).mpr ⟨db.mp hi.2,peak.2⟩
  have na : ¬ P.port σ a := fun e => e.1 a0
  have nb : ¬ P.port σ b := fun e => by have := (p.1 e.2.1).1; omega
  have sa : ¬ P.sharedAD σ τ a := fun h => off h.1
  have b0 := (P.collar_pair hs ab).1 0 a0
  simp [Setup.slotRead,Setup.sharedPot,Setup.mark,v,w,na,nb,sa,a0,b0,hi.1,unitOf]

end Xinghan.Joint
