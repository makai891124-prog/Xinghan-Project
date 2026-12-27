import ThirteenRawBook

/-! 只用三个实际顶点及两行时间记录验证局部恒等式。 -/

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

theorem Setup.raw_front (P : Setup G v x l f c)
    (hs : P.live σ) (ht : P.live τ)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (ab : P.collar i a b) (my : P.owner y = some i)
    (ya : (cut G v).edge y a) (by' : (cut G v).edge b y)
    (a0 : stamp (P.history σ a) 0) : P.book σ τ y a b := by
  have b0 := (P.collar_pair hs ab).1 0 a0
  have tr := P.shared_iff hs ht ab
  by_cases on' : P.sharedAD σ τ a
  · simp [Setup.book,RawSheet,Setup.rawPot,Setup.sharedPot,Setup.kept,Setup.faintA,
      Setup.faintD,Setup.faint,Setup.rawTick,on',tr.mp on',P.old_common hs ht ab on',unitOf]
  have off := mt tr.mpr on'
  by_cases hi : dimAt (stamp (P.history σ a))
  · by_cases top : dimAt (stamp (P.history σ b))
    · have read : P.slotRead σ τ false y a b = 2 * P.oldSlot σ τ y a b + 2 := by
        simp only [Setup.slotRead,Setup.oldSlot,Setup.sharedPot,on',off,a0,b0,hi,
          unitOf,Bool.false_eq_true,not_true_eq_false,not_false_eq_true,or_self,or_true,
          ite_true,ite_false]
        omega
      rcases P.old_front hs ht go go' same same' diff ab my ya by' a0 on' with eq|eq <;>
        simp [Setup.book,RawSheet,Setup.rawPot,Setup.sharedPot,Setup.kept,Setup.faintA,
          Setup.faintD,Setup.faint,Setup.rawTick,on',off,hi,top,a0,b0,read,eq,unitOf]
    obtain ⟨zero,_⟩ := P.faintA_front hs ht go go' same same' ab my ya by' ⟨⟨off,top⟩,b0⟩
    simp [Setup.book,RawSheet,Setup.rawPot,Setup.sharedPot,Setup.kept,Setup.faintA,
      Setup.faintD,Setup.faint,Setup.rawTick,on',off,hi,top,a0,b0,zero,unitOf]
  have top := P.faint_near hs ht go go' same same' ab a0 ⟨on',hi⟩
  obtain ⟨e,h⟩ := P.faintD_front hs ht go go' same same' diff ab my ya by' ⟨⟨on',hi⟩,a0⟩
  have q : (P.slotRead σ τ false y a b).natAbs = 2 := by
    have := unit_bounds (stamp (P.history σ a) 5)
    omega
  simp [Setup.book,RawSheet,Setup.rawPot,Setup.sharedPot,Setup.kept,Setup.faintA,
    Setup.faintD,Setup.faint,Setup.rawTick,on',off,hi,top,a0,b0,q,unitOf]

theorem Setup.raw_book (P : Setup G v x l f c)
    (hs : P.live σ) (ht : P.live τ)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (ab : P.collar i a b) (my : P.owner y = some i)
    (ya : (cut G v).edge y a) (by' : (cut G v).edge b y) :
    P.book σ τ y a b := by
  rcases Ten.zero_edge (P.collar_pair hs ab) (P.collar_avoid hs ab)
    (P.collar_avoid hs (P.collar_symm ab)) with h|h
  · exact P.raw_front hs ht go go' same same' diff ab my ya by' h
  exact P.reverse_book hs ht ab (P.raw_front hs ht go go' same same' diff (P.collar_symm ab)
    my ((cut G v).symm by') ((cut G v).symm ya) h)

end Xinghan.Joint
