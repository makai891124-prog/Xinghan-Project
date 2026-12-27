import ThirteenTwoSpares
import ThirteenFourSigns

/-!
# 两份记录下的定量界

第一行或第二行已有外部直达时，在相反的本位下得到一整族五步出口。
否则每行至少要用掉两个出现，包括入口被复用的情形。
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


noncomputable def Setup.entryCost (P : Setup G v x l f c) (fs : List (Ten.Face V))
    (σ : Bits G v x l c) (i : K G v x l c) : Int :=
  unitOf (P.outerSum fs σ i ≠ 0 ∧ ¬ P.direct fs σ i)

theorem Setup.entry_total (P : Setup G v x l f c)
    (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i) (diff : σ i ≠ τ i) :
    P.entryCost fs σ i + P.entryCost fs τ i ≤ P.reserves fs σ τ i := by
  let R := P.reserve σ τ i
  have pos : 0 ≤ P.reserves fs σ τ i := ReturnWalsh.sum_nonneg (fun _ _ => unit_nonneg _)
  unfold Setup.entryCost unitOf
  split
  · rename_i h
    split
    · rename_i k
      exact P.two_spares hs ht surface links go go' diff h.1 k.1 h.2 k.2
    · exact (P.one_spare hs surface links h.1 h.2 (R := R) (fun _ => Or.inl)).1
  split
  · rename_i k
    rw [Int.zero_add]
    exact (P.one_spare ht surface links k.1 k.2 (R := R) (fun _ => Or.inr)).1
  omega

theorem Setup.direct_budget (P : Setup G v x l f c)
    (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i) :
    6 * (P.outerSum fs σ i).natAbs + 6 * (P.outerSum fs τ i).natAbs +
      2 * P.entryCost fs σ i + 2 * P.entryCost fs τ i ≤
      ((fs.flatMap (P.collarAt i)).length : Int) := by
  have := P.two_account hs ht surface go go' same same' diff
  have := P.entry_total hs ht surface links go go' diff
  have pos : 0 ≤ lineSum (fun a _ => unitOf (P.idle σ τ i a)) (fs.flatMap (P.collarAt i)) :=
    ReturnWalsh.sum_nonneg (fun _ _ => unit_nonneg _)
  omega

theorem Setup.outer_twelve (P : Setup G v x l f c)
    (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (nz : P.net fs σ i ≠ 0) (nz' : P.net fs τ i ≠ 0)
    (small : (fs.flatMap (P.collarAt i)).length < 16) :
    P.innerSum fs σ i true = 0 ∧ P.innerSum fs τ i true = 0 ∧
    (P.outerSum fs σ i).natAbs = 1 ∧ (P.outerSum fs τ i).natAbs = 1 ∧
    (P.net fs σ i).natAbs = 10 ∧ (P.net fs τ i).natAbs = 10 ∧
    12 ≤ (fs.flatMap (P.collarAt i)).length ∧ (P.direct fs σ i ∨ P.direct fs τ i) ∧
    ((fs.flatMap (P.collarAt i)).length < 14 → P.direct fs σ i ∧ P.direct fs τ i) := by
  have go : P.out σ i ≠ σ i := fun h => nz (P.net_zero fs h)
  have go' : P.out τ i ≠ τ i := fun h => nz' (P.net_zero fs h)
  have := P.inner_rigid hs ht surface go go' same same'
  have := P.integer_balance hs surface go true
  have := P.integer_balance ht surface go' true
  have := P.inner_two_rows hs ht surface go go' same same' diff
  have h := P.direct_budget hs ht surface links go go' same same' diff
  have k := P.unmarked_cost hs ht surface go go' same same' diff
  refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,?_⟩
  have s : P.outerSum fs σ i ≠ 0 := by omega
  have t : P.outerSum fs τ i ≠ 0 := by omega
  have a : 0 ≤ P.entryCost fs σ i := unit_nonneg _
  have b : 0 ≤ P.entryCost fs τ i := unit_nonneg _
  have u (d : ¬ P.direct fs σ i) : P.entryCost fs σ i = 1 := ite_eq_left ⟨s,d⟩
  have w (d : ¬ P.direct fs τ i) : P.entryCost fs τ i = 1 := ite_eq_left ⟨t,d⟩
  exact ⟨or_iff_not_imp_left.mpr fun n => byContradiction fun m => by
    have := u n
    have := w m
    omega,fun k => ⟨byContradiction fun n => by have := u n; omega,
      byContradiction fun m => by have := w m; omega⟩⟩

end Xinghan.Joint
