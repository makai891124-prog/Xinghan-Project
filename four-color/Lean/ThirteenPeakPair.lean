import ThirteenPeakLock

/-! 相遇时两个单位由另一行唯一承担。 -/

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

theorem Setup.peak_pair (P : Setup G v x l f c)
    (hs : P.live σ) (ht : P.live τ)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (ab : P.collar i a b) (my : P.owner y = some i)
    (ya : (cut G v).edge y a) (by' : (cut G v).edge b y)
    (a0 : stamp (P.history σ a) 0) (both : P.doubleOff σ τ a)
    (hi : dimAt (stamp (P.history σ a))) (b3 : stamp (P.history σ b) 3) :
    P.oppPass σ a b y = 0 ∧ P.oppPass τ a b y = 2 ∧
      P.slotRead σ τ false y a b = 4 ∧ stamp (P.history τ b) 1 := by
  have t0 := (P.frozen_zero hs ht same same' ab).mp a0
  have b0 := (P.collar_pair hs ab).1 0 a0
  have b1 : ¬ stamp (P.history σ b) 1 :=
    fun k => ((P.collar_clock hs (P.collar_symm ab)).sparse 1 k).2 b3
  have b7 := (Ten.seven_edge (P.collar_pair hs ab) (P.collar_avoid hs ab)
    (P.collar_avoid hs (P.collar_symm ab))).resolve_left (fun k => both.1 (iff_of_true a0 k))
  have z7 := (Ten.seven_edge (P.collar_pair ht ab) (P.collar_avoid ht ab)
    (P.collar_avoid ht (P.collar_symm ab))).resolve_left (fun k => both.2 (iff_of_true t0 k))
  have bc : dimAt (stamp (P.history σ b)) := Or.inl b3
  have a4 := ((P.high_bit hs ab a0 ((P.mid_bit hs ab).mp hi)).2
    ((P.mid_bit hs (P.collar_symm ab)).mp bc)).mpr b3
  have eq := P.peak_lock hs go ab my ya by' a0 b7 a4 b3
  have tag : P.port σ b := ⟨b0,b1,b7⟩
  have h := P.mark_of_port hs ht go go' same same' diff ab my ya by' tag
  have z := ((P.mark_profile hs go ab my ya by' a0 b7).1 b1).1
  have ns : ¬ P.sharedAD σ τ a := fun r => both.1 r.1
  have nt : P.oppPass τ a b y = 2 := by
    simp [Setup.mark,tag,markSign,bc,z7,eq,Setup.oldSlot,Setup.sharedPot,ns,a0,b0,hi,unitOf,z] at h
    omega
  have one : stamp (P.history τ b) 1 := by
    apply byContradiction
    intro n
    have := ((P.mark_profile ht go' ab my ya by' t0 z7).1 n).1
    omega
  exact ⟨z,nt,by simp [Setup.slotRead,z,nt],one⟩

end Xinghan.Joint
