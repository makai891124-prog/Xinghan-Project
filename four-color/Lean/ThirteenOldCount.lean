import ThirteenSlotExact

/-! 两个方向的真实出现次数，全长适用。 -/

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

theorem Setup.old_sum (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) :
    tipSum (P.oldSlot σ τ) (fs.flatMap (P.tips i)) = -4 * P.innerSum fs σ i true := by
  let F := P.sharedPot σ τ
  have k (L : List (Face V)) : 2 * tipSum (P.oldSlot σ τ) L =
      tipSum (P.slotRead σ τ false) L + 2 * tipSum (fun _ a b => F b - F a) L := by
    induction L with
    | nil => simp [tipSum]
    | cons e t ih =>
      obtain ⟨y,a,b⟩ := e
      have add : 2 * P.oldSlot σ τ y a b = P.slotRead σ τ false y a b + 2 * (F b - F a) := by
        simp only [Setup.oldSlot,Setup.slotRead,F,Bool.false_eq_true,ite_false]
        omega
      simp only [tipSum,List.map_cons,List.sum_cons] at ih ⊢
      omega
  have h := k (fs.flatMap (P.tips i))
  rw [P.slot_total hs ht surface go go' same same' false,P.tip_forget_sum i fs
    (fun a b => F b - F a),P.collar_gradient hs surface i F] at h
  omega

theorem Setup.old_count (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (dir : Bool) :
    2 * ((P.losses fs σ τ i dir).length : Int) =
      P.rest fs σ τ i + 4 * orient dir (P.innerSum fs σ i true) := by
  let W := fun (a _ : V) => unitOf (¬ P.sharedAD σ τ a)
  let test := fun t => decide (P.nonpositiveSlot σ τ dir t)
  have one {y a b} (m : (y,a,b) ∈ fs.flatMap (P.tips i)) :
      2 * unitOf (P.nonpositiveSlot σ τ dir (y,a,b)) =
      W a b - orient dir (P.oldSlot σ τ y a b) := by
    obtain ⟨_,my,ya,by',ab⟩ := P.tip_spec surface m
    by_cases on' : P.sharedAD σ τ a
    · simp [W,P.old_common hs ht ab on',Setup.nonpositiveSlot,on',unitOf,orient]
    have u := P.old_unit hs ht go go' same same' diff ab my ya by' on'
    have h := (P.slot_sign_exact hs ht go go' same same' diff ab my ya by' on' dir).1
    simp only [W,Setup.nonpositiveSlot,on',not_false_eq_true,true_and,h,unitOf,ite_true]
    unfold orient
    split <;> split <;> omega
  have sum (L : List (Face V)) (sub : L ⊆ fs.flatMap (P.tips i)) :
      2 * ((L.filter test).length : Int) = tipSum (fun _ => W) L -
      orient dir (tipSum (P.oldSlot σ τ) L) := by
    induction L with
    | nil => simp [tipSum,orient]
    | cons t L ih =>
      obtain ⟨y,a,b⟩ := t
      have v := one (sub List.mem_cons_self)
      have r := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
      have e : ((((y,a,b) :: L).filter test).length : Int) =
          (L.filter test).length + unitOf (P.nonpositiveSlot σ τ dir (y,a,b)) := by
        simp only [List.filter_cons,test,decide_eq_true_eq,unitOf]
        split <;> simp
      rw [e]
      simp only [tipSum,List.map_cons,List.sum_cons] at r ⊢
      cases dir <;> simp only [orient,ite_true,Bool.false_eq_true,ite_false] at v r ⊢ <;> omega
  have t := sum _ (fun _ m => m)
  rw [P.tip_forget_sum i fs W,P.old_sum hs ht surface go go' same same'] at t
  unfold Setup.losses Setup.rest
  unfold W test at t
  cases dir <;> simp only [orient,ite_true,Bool.false_eq_true,ite_false] at t ⊢ <;> omega

theorem Setup.exact_four (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (small : (fs.flatMap (P.collarAt i)).length < 16) (four : P.rest fs σ τ i = 4) :
    P.net fs σ i = 0 ∧ P.net fs τ i = 0 ∧
    (∀ dir, (P.losses fs σ τ i dir).length = 2) ∧
    ∀ y a b, (y,a,b) ∈ fs.flatMap (P.tips i) → ¬ P.sharedAD σ τ a →
      (P.oldSlot σ τ y a b).natAbs = 1 ∧ P.slotRead σ τ true y a b ≠ 0 ∧
      ((P.slotRead σ τ true y a b).natAbs < 2 ↔ P.port σ a ∨ P.port σ b) := by
  obtain ⟨z,_,_,_,n,m⟩ := P.four_both_zero hs ht surface same same' diff go go' small (by omega)
  refine ⟨n,m,fun dir => ?_,?_⟩
  · have h := P.old_count hs ht surface go go' same same' diff dir
    rw [z,four] at h
    unfold orient at h
    split at h <;> omega
  intro y a b mem off
  obtain ⟨_,my,ya,by',ab⟩ := P.tip_spec surface mem
  have u := P.old_unit hs ht go go' same same' diff ab my ya by' off
  have k := P.slot_sign_exact hs ht go go' same same' diff ab my ya by' off true
  exact ⟨by omega,k.2.2,k.2.1⟩

end Xinghan.Joint
