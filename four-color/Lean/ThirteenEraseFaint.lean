import ThirteenFaint

/-!
# 两类端点的自由消去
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

theorem Setup.faintD_front (P : Setup G v x l f c)
    (hs : P.live σ) (ht : P.live τ)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (ab : P.collar i a b) (my : P.owner y = some i)
    (ya : (cut G v).edge y a) (by' : (cut G v).edge b y)
    (da : P.faintD σ τ a) :
    P.oldSlot σ τ y a b = 1 - 2 * unitOf (stamp (P.history σ a) 5) ∧
    P.slotRead σ τ false y a b = 2 * P.oldSlot σ τ y a b := by
  have b0 := (P.collar_pair hs ab).1 0 da.2
  have h := P.low_sum hs ht go go' diff ab my ya by' da.2
    ((P.frozen_zero hs ht same same' ab).mp da.2) da.1.1 da.1.2
  simp [Setup.oldSlot,Setup.sharedPot,Setup.slotRead,b0,da.2,da.1.1,da.1.2,h,unitOf]

noncomputable def Setup.faintRead (P : Setup G v x l f c)
    (σ : Bits G v x l c) (u _ : V) : Int :=
  if stamp (P.history σ u) 0 then 2 * unitOf (stamp (P.history σ u) 5) - 1 else -1

theorem Setup.erase_faint (P : Setup G v x l f c)
    (hs : P.live σ) (ht : P.live τ)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i) :
    P.Erasable σ τ i (P.faint σ τ) (P.faintRead σ) where
  single ab h := ⟨P.faint_single hs ht go go' same same' ab h,h.1⟩
  read := by
    intro a b y ab my ya by' h
    unfold Setup.faintRead
    split
    next b0 =>
      have e := (P.faintD_front hs ht go go' same same' diff (P.collar_symm ab)
        my ((cut G v).symm by') ((cut G v).symm ya) ⟨h,b0⟩).1
      rw [P.old_swap hs ht ab] at e
      omega
    next n => exact (P.faintA_front hs ht go go' same same' ab my ya by' ⟨h,n⟩).2.symm
  stay _ _ _ _ _ _ _ := rfl

theorem Setup.faint_budget (P : Setup G v x l f c)
    (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i) :
    4 * (P.innerSum fs σ i true).natAbs + 2 * P.appearances fs i (P.faint σ τ) ≤
      P.rest fs σ τ i :=
  P.erase_budget hs ht surface go go' same same' diff (P.erase_faint hs ht go go' same same' diff)

end Xinghan.Joint
