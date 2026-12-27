import ThirteenSixteenExits

/-!
# 单行的外项至少需要六个异侧位置

取早先六级势中不预留共同命中的一份。单行不要求任何其他行受阻。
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


noncomputable def Setup.freeLevel (P : Setup G v x l f c) (σ : Bits G v x l c) (u : V) :=
  if P.alignedAt σ u then 0 else sixLevel (stamp (P.history σ u)) False

theorem Setup.six_edge (P : Setup G v x l f c)
    (hs : P.live σ) (go : P.out σ i ≠ σ i) (ab : P.collar i a b)
    (p : stamp (P.history σ a) 0) (q : stamp (P.history σ b) 7) :
    (6 * P.drift σ a b + (P.freeLevel σ b - P.freeLevel σ a)).natAbs ≤ 1 := by
  have m := P.across_step hs go ab p q
  have s : ¬ P.alignedAt σ b := fun h => m.off0 (h.mpr q)
  have t := mt (P.align_iff hs ab).mp s
  have r := level_limit (p := False) (q := False) m id (fun k => k.elim)
  have b0 := m.off0
  simp only [Setup.freeLevel,Setup.drift,s,t,ite_false,Setup.flow,Setup.moveEvent,
    b0,p,false_and,true_and,show unitOf False = 0 by simp [unitOf]] at r ⊢
  omega

theorem Setup.outer_in_rest (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i)
    (τ : Bits G v x l c) : 6 * (P.outerSum fs σ i).natAbs ≤ P.rest fs σ τ i := by
  let ψ := P.freeLevel σ
  have bound (L : List (Ten.Edge V)) (sub : L ⊆ fs.flatMap (P.collarAt i)) :
      ((6 * lineSum (P.drift σ) L + lineSum (fun u w => ψ w - ψ u) L).natAbs : Int) ≤
        lineSum (fun a _ => unitOf (¬ P.sharedAD σ τ a)) L := by
    induction L with
    | nil => simp [lineSum]
    | cons e L ih =>
      obtain ⟨a,b⟩ := e
      have m : (a,b) ∈ fs.flatMap (P.collarAt i) := sub List.mem_cons_self
      have ab := P.mem_collar surface m
      have ba := P.collar_symm ab
      have tail := ih (fun _ m => sub (List.mem_cons_of_mem _ m))
      simp only [line_cons,ψ] at tail ⊢
      by_cases on' : P.alignedAt σ a
      · have al := (P.align_iff hs ab).mp on'
        have zero : P.freeLevel σ a = 0 := ite_eq_left on'
        have zero' : P.freeLevel σ b = 0 := ite_eq_left al
        have n := unit_nonneg (¬ P.sharedAD σ τ a)
        rw [zero,zero',show P.drift σ a b = 0 from ite_eq_left on']
        omega
      rw [show unitOf (¬ P.sharedAD σ τ a) = 1 from ite_eq_left (fun h => on' h.1)]
      have cp := P.collar_pair hs ab
      have av := P.collar_avoid hs ab
      have bv := P.collar_avoid hs ba
      rcases Ten.zero_edge cp av bv with a0|b0
      · have h := P.six_edge hs go ab a0 ((Ten.seven_edge cp av bv).resolve_left
          (fun t => on' (iff_of_true a0 t)))
        omega
      have n := cp.1 0
      have a7 := byContradiction (p := stamp (P.history σ a) 7)
        (fun t => on' (iff_of_false (fun k => n k b0) t))
      have h := P.six_edge hs go ba b0 a7
      rw [P.drift_swap hs ab] at h
      omega
  have h := bound _ (fun _ k => k)
  rw [P.collar_gradient hs surface i ψ] at h
  unfold Setup.outerSum Setup.rest
  omega

theorem Setup.four_both_zero (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (small : (fs.flatMap (P.collarAt i)).length < 16) (four : P.rest fs σ τ i < 6) :
    P.innerSum fs σ i true = 0 ∧ P.innerSum fs τ i true = 0 ∧
      P.outerSum fs σ i = 0 ∧ P.outerSum fs τ i = 0 ∧
      P.net fs σ i = 0 ∧ P.net fs τ i = 0 := by
  have := P.integer_balance hs surface go true
  have := P.integer_balance ht surface go' true
  have := P.inner_two_rows hs ht surface go go' same same' diff
  have := P.inner_rigid hs ht surface go go' same same'
  have := P.outer_in_rest hs surface go τ
  have t := P.outer_in_rest ht surface go' σ
  rw [P.rest_swap] at t
  omega

end Xinghan.Joint
