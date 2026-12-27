import ThirteenSlotSign

/-! 给定方向后，在真实出现位置上标记不为正的读数。 -/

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

def Setup.nonpositiveSlot (P : Setup G v x l f c) (σ τ : Bits G v x l c)
    (dir : Bool) (t : Face V) :=
  ¬ P.sharedAD σ τ t.2.1 ∧ orient dir (P.slotRead σ τ true t.1 t.2.1 t.2.2) ≤ 0

noncomputable def Setup.losses (P : Setup G v x l f c) (fs : List (Face V))
    (σ τ : Bits G v x l c) (i : K G v x l c) (dir : Bool) :=
  (fs.flatMap (P.tips i)).filter (fun t => decide (P.nonpositiveSlot σ τ dir t))

theorem Setup.loss_front (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (ab : P.collar i a b) (my : P.owner y = some i)
    (ya : (cut G v).edge y a) (by' : (cut G v).edge b y)
    (a0 : stamp (P.history σ a) 0) (dir : Bool) :
    unitOf (¬ P.sharedAD σ τ a) ≤
      orient dir (P.slotRead σ τ true y a b - (P.flatPot σ τ i b - P.flatPot σ τ i a)) +
      3 * unitOf (P.nonpositiveSlot σ τ dir (y,a,b)) := by
  have b0 := (P.collar_pair hs ab).1 0 a0
  have za : P.flatPot σ τ i a = 0 := by simp [Setup.flatPot,a0]
  by_cases on' : P.sharedAD σ τ a
  · have nb := (P.shared_iff hs ht ab).mp on'
    have zb : P.flatPot σ τ i b = 0 := by simp [Setup.flatPot,nb.1]
    simp [P.slot_common hs ht true ab on' y,za,zb,unitOf,Setup.nonpositiveSlot,on',orient]
  have left := P.align_iff hs ab
  have right := P.align_iff ht ab
  by_cases h : P.flatHere σ τ i ∧ ¬ P.alignedAt σ a ∧ ¬ P.alignedAt τ a
  · obtain ⟨⟨z,m,flat⟩,off,off'⟩ := h
    have zb : P.flatPot σ τ i b = 4 :=
      ite_eq_left ⟨⟨z,m,flat⟩,mt left.mpr off,mt right.mpr off',b0⟩
    have k := P.flat_spread hs ht go go' diff m my flat
    obtain ⟨_,v⟩ := P.flat_double hs ht go go' same same' diff ab my ya by' a0 off off' k
    cases dir <;> simp [unitOf,on',za,zb,v,orient,Setup.nonpositiveSlot]
  have zb : P.flatPot σ τ i b = 0 :=
    ite_eq_right (fun t => h ⟨t.1,mt left.mp t.2.1,mt right.mp t.2.2.1⟩)
  have k := P.slot_regular hs ht go go' same same' diff ab my ya by' a0 on' h
  cases dir <;>
    simp only [za,zb,Setup.nonpositiveSlot,on',not_false_eq_true,true_and,unitOf,orient,
      Bool.false_eq_true,ite_true,ite_false,Int.sub_zero] <;> split <;> omega

theorem Setup.loss_edge (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (ab : P.collar i a b) (my : P.owner y = some i)
    (ya : (cut G v).edge y a) (by' : (cut G v).edge b y)
    (dir : Bool) :
    unitOf (¬ P.sharedAD σ τ a) ≤
      orient dir (P.slotRead σ τ true y a b - (P.flatPot σ τ i b - P.flatPot σ τ i a)) +
      3 * unitOf (P.nonpositiveSlot σ τ dir (y,a,b)) := by
  rcases Ten.zero_edge (P.collar_pair hs ab) (P.collar_avoid hs ab)
      (P.collar_avoid hs (P.collar_symm ab)) with a0|b0
  · exact P.loss_front hs ht go go' same same' diff ab my ya by' a0 dir
  have rev := P.loss_front hs ht go go' same same' diff (P.collar_symm ab) my
    ((cut G v).symm by') ((cut G v).symm ya) b0 (!dir)
  have ne := P.slot_swap hs ht ab true y
  have under : P.nonpositiveSlot σ τ (!dir) (y,b,a) ↔ P.nonpositiveSlot σ τ dir (y,a,b) := by
    cases dir <;> simp [Setup.nonpositiveSlot,orient,ne,P.shared_iff hs ht ab]
  rw [P.shared_iff hs ht ab]
  rw [ne,under] at rev
  cases dir <;> simp only [orient,Bool.not_true,Bool.not_false,ite_true,ite_false,
    Bool.false_eq_true] at rev ⊢ <;> omega

end Xinghan.Joint
