import ThirteenTwoOfFour

/-! 把同号方向上的结论同绝对值结论分开。 -/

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

theorem Setup.port_unit (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (ab : P.collar i a b) (my : P.owner y = some i)
    (ya : (cut G v).edge y a) (by' : (cut G v).edge b y)
    (hit : P.port σ b) : (P.slotRead σ τ true y a b).natAbs < 2 := by
  have a0 := (Ten.zero_edge (P.collar_pair hs ab) (P.collar_avoid hs ab)
    (P.collar_avoid hs (P.collar_symm ab))).resolve_right hit.1
  have na : ¬ P.port σ a := fun k => k.1 a0
  have no := mt (P.shared_iff hs ht ab).mp (fun k => hit.1 (k.1.mpr hit.2.2))
  have pa : P.sharedPot σ τ a = unitOf (dimAt (stamp (P.history σ a))) :=
    ite_eq_right (not_or.mpr ⟨no,not_not.mpr a0⟩)
  have pb : P.sharedPot σ τ b = 0 := ite_eq_left (Or.inr hit.1)
  have k := P.pay_port hs ht go go' same same' diff ab my ya by' a0 hit
  simp only [Setup.slotRead,pa,pb,ite_true,show P.mark σ τ a y = 0 from ite_eq_right na]
  omega

theorem Setup.port_losses (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (gate : P.gateAt fs i a b) (hit : P.port σ a) : P.lossSite fs σ τ i := by
  obtain ⟨u,mem⟩ := P.flag_site (P.port σ) hs surface gate hit
  have pair := P.mem_collar surface mem
  refine ⟨a,u,mem,fun h => hit.1 (h.1.mpr hit.2.2),hit,pair,?_⟩
  intro y my ya uy
  have t := P.port_unit hs ht go go' same same' diff (P.collar_symm pair) my
    ((cut G v).symm uy) ((cut G v).symm ya) hit
  rw [P.slot_swap hs ht pair] at t
  simp only [Setup.slotRead,ite_true] at t
  omega

theorem Setup.no_loss_root (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (none : ¬ P.lossSite fs σ τ i)
    (gate : P.gateAt fs i a b) (off : ¬ P.alignedAt σ a) (ca : P.start σ a = f A) :
    Link (cut G v).edge (P.start σ) (f A) (f C) (x s) a := by
  have e := P.actual_gate surface gate
  exact P.dual_root hs (P.finite.2 _ _ e.2.2.1).1 (.inl ca)
    (fun old => none (P.port_losses hs ht surface go go' same same' diff gate
      (P.a_port hs e.1 off old)))

theorem Setup.count_both_signs (P : Setup G v x l f c)
    (nozero : ∀ y a b, (y,a,b) ∈ fs.flatMap (P.tips i) →
      ¬ P.sharedAD σ τ a → P.slotRead σ τ true y a b ≠ 0) :
    (((P.losses fs σ τ i true).length + (P.losses fs σ τ i false).length : Nat) : Int) =
      P.rest fs σ τ i := by
  let E (dir : Bool) (t : Face V) := decide (P.nonpositiveSlot σ τ dir t)
  let W := fun (a _ : V) => unitOf (¬ P.sharedAD σ τ a)
  have k (L : List (Face V)) (sub : L ⊆ fs.flatMap (P.tips i)) :
      (((L.filter (E true)).length + (L.filter (E false)).length : Nat) : Int) =
        tipSum (fun _ => W) L := by
    induction L with
    | nil => simp [tipSum]
    | cons t L ih =>
      obtain ⟨y,a,b⟩ := t
      have tail := ih (fun _ g => sub (List.mem_cons_of_mem _ g))
      have ne := nozero y a b (sub List.mem_cons_self)
      simp only [tipSum,List.map_cons,List.sum_cons,W] at tail ⊢
      rw [List.filter_cons,List.filter_cons]
      have h (dir) : E dir (y,a,b) = true ↔
          ¬ P.sharedAD σ τ a ∧ orient dir (P.slotRead σ τ true y a b) ≤ 0 := decide_eq_true_iff
      simp only [h]
      by_cases z : P.sharedAD σ τ a
      · simp only [z,unitOf,not_true_eq_false,false_and,ite_false,Int.zero_add]
        exact tail
      specialize ne z
      unfold unitOf at tail
      simp only [unitOf,z,not_false_eq_true,true_and,ite_true,orient,Bool.false_eq_true,ite_false]
      split <;> split <;> first | omega | (simp only [List.length_cons]; omega)
  unfold Setup.rest
  rw [← P.tip_forget_sum i fs W]
  exact k _ (fun _ m => m)

theorem Setup.four_alternative (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (small : (fs.flatMap (P.collarAt i)).length < 16) (four : P.rest fs σ τ i = 4) :
    (∃ y a b, (y,a,b) ∈ fs.flatMap (P.tips i) ∧ ¬ P.sharedAD σ τ a ∧
      P.slotRead σ τ true y a b = 0 ∧ P.slotRead σ τ false y a b = 0) ∨
    ((P.losses fs σ τ i true).length = 2 ∧ (P.losses fs σ τ i false).length = 2 ∧
      ∀ y a b, (y,a,b) ∈ fs.flatMap (P.tips i) →
        ¬ P.sharedAD σ τ a → P.slotRead σ τ true y a b ≠ 0) := by
  apply or_iff_not_imp_left.mpr
  intro no
  have ne : ∀ y a b, (y,a,b) ∈ fs.flatMap (P.tips i) →
      ¬ P.sharedAD σ τ a → P.slotRead σ τ true y a b ≠ 0 := by
    intro y a b m off eq
    obtain ⟨_,my,ya,by',ab⟩ := P.tip_spec surface m
    have h := P.same_sign hs ht go go' same same' ab my ya by' true
    have k := P.same_sign hs ht go go' same same' ab my ya by' false
    simp [eq,orient] at h k
    exact no ⟨y,a,b,m,off,eq,by omega⟩
  have sum := P.count_both_signs ne
  have n := (P.two_of_four hs ht surface go go' same same' diff small four).2.2
  have := n true
  have := n false
  exact ⟨by omega,by omega,ne⟩

end Xinghan.Joint
