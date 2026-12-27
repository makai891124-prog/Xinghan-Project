import ThirteenLossEdge

/-!
# 任何预先指定的绕向都必须有足够多的未取等位置

计数的是实际的面出现，保留列表重数。一对顶点在另一张面上可以另有读数。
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

theorem Setup.signed_loss_budget (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (dir : Bool) :
    P.rest fs σ τ i + 8 * orient dir (P.innerSum fs σ i true) ≤
      3 * ((P.losses fs σ τ i dir).length : Int) := by
  let K := fun a b => P.flatPot σ τ i b - P.flatPot σ τ i a
  let C := fun a (_ : V) => unitOf (¬ P.sharedAD σ τ a)
  let test := fun t => decide (P.nonpositiveSlot σ τ dir t)
  have bound (L : List (Face V)) (sub : L ⊆ fs.flatMap (P.tips i)) :
      tipSum (fun _ => C) L ≤
      orient dir (tipSum (P.slotRead σ τ true) L - tipSum (fun _ => K) L) +
        3 * ((L.filter test).length : Int) := by
    induction L with
    | nil => simp [tipSum,orient]
    | cons t L ih =>
      obtain ⟨y,a,b⟩ := t
      have m := sub List.mem_cons_self
      obtain ⟨_,my,ya,by',ab⟩ := P.tip_spec surface m
      have e := P.loss_edge hs ht go go' same same' diff ab my ya by' dir
      have tail := ih (fun _ g => sub (List.mem_cons_of_mem _ g))
      have add : (((y,a,b) :: L).filter test).length =
          (L.filter test).length + (if P.nonpositiveSlot σ τ dir (y,a,b) then 1 else 0) := by
        simp only [List.filter_cons,test,decide_eq_true_eq]
        split <;> simp
      rw [add]
      simp only [Int.natCast_add,Int.mul_add,tipSum,List.map_cons,List.sum_cons,K,C] at tail ⊢
      unfold orient at tail e ⊢
      have r : ((if P.nonpositiveSlot σ τ dir (y,a,b) then 1 else 0 : Nat) : Int) =
          unitOf (P.nonpositiveSlot σ τ dir (y,a,b)) := by unfold unitOf; split <;> rfl
      rw [r]
      cases dir <;> simp only [Bool.false_eq_true,ite_false,ite_true] at tail e ⊢ <;> omega
  have up := bound _ (fun _ m => m)
  rw [P.tip_forget_sum i fs C,P.tip_forget_sum i fs K,
    P.slot_total hs ht surface go go' same same' true] at up
  unfold K at up
  rw [P.collar_gradient hs surface i (P.flatPot σ τ i)] at up
  unfold Setup.losses Setup.rest
  unfold C test at up
  unfold orient at up ⊢
  cases dir <;> simp only [Bool.false_eq_true,ite_false,ite_true] at up ⊢ <;> omega

theorem Setup.loss_reading (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ)
    {dir : Bool} (m : (y,a,b) ∈ P.losses fs σ τ i dir) :
    CyclicFace fs y a b ∧ P.owner y = some i ∧ (a,b) ∈ fs.flatMap (P.collarAt i) ∧
    ¬ P.sharedAD σ τ a ∧ orient dir (P.slotRead σ τ true y a b) ≤ 0 ∧
    orient dir (P.slotRead σ τ false y a b) ≤ 0 := by
  obtain ⟨t,k⟩ := List.mem_filter.mp m
  obtain ⟨face,my,ya,by',pair⟩ := P.tip_spec surface t
  have ab : (a,b) ∈ (fs.flatMap (P.tips i)).map Prod.snd :=
    List.mem_map.mpr ⟨(y,a,b),t,rfl⟩
  rw [P.forget_tip i fs] at ab
  have h := of_decide_eq_true k
  refine ⟨face,my,ab,h.1,h.2,?_⟩
  exact Int.not_lt.mp (mt (P.same_sign hs ht go go' same same' pair my ya by' dir)
    (Int.not_lt.mpr h.2))

theorem Setup.two_of_four (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (small : (fs.flatMap (P.collarAt i)).length < 16) (four : P.rest fs σ τ i = 4) :
    P.net fs σ i = 0 ∧ P.net fs τ i = 0 ∧
      ∀ dir, 2 ≤ (P.losses fs σ τ i dir).length := by
  obtain ⟨inner,_,_,_,zero,zero'⟩ :=
    P.four_both_zero hs ht surface same same' diff go go' small (by omega)
  refine ⟨zero,zero',?_⟩
  intro dir
  have k := P.signed_loss_budget hs ht surface go go' same same' diff dir
  cases dir <;> simp [inner,four,orient] at k <;> omega

end Xinghan.Joint
